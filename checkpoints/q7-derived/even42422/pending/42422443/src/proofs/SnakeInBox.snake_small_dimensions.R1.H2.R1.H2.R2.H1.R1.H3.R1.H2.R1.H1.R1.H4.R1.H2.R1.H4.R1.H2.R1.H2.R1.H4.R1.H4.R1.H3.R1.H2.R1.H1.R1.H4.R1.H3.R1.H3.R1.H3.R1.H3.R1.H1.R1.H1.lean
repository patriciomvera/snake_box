import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s33359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 120958627840048) (lf 57349)) (node (lf 15637733541) (lf 981902376175353942) (lf 15637733541) (lf 15637733541)) (node (lf 64327135043605) (lf 1080983764853276756) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 7231862344203410636812) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731907717) (lf 138549405024380) (lf 891820483728162884) (lf 9731907717)) (node (lf 102816619585683) (lf 9298122867041077215256) (lf 102816619585683) (lf 102816619585683)) (node (lf 16913268957) (lf 1004393986301149204) (lf 16913268957) (lf 16913268957)) (node (lf 14020102025499227553884) (lf 9002956940865608237068) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1946329107) (lf 1080971125435793466) (lf 1946329107) (lf 1946329107)) (node (lf 1581247) (lf 1080963973643681836) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 129757338861676) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 7748515297854340235284) (lf 3285391) (lf 3285391))) (node (node (lf 10478164982626875817996) (lf 105562780467228) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 6241787979) (lf 1135002771931168814) (lf 6241787979) (lf 6241787979)) (node (lf 7584211023) (lf 8707493781512778776584) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 9002893903664964468772) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3375485) (lf 1062960569982206000) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 83568521084952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 2040023) (lf 9298239996915272777818) (lf 2040023) (lf 2040023)) (node (lf 16577781943) (lf 8560054939110678544396) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624369291) (lf 1080971123154092056) (lf 8560280149878373056580) (lf 13624369291)) (node (lf 1499191) (lf 138546786959388) (lf 1499191) (lf 1499191)) (node (lf 17248821469) (lf 1044957719029415956) (lf 17248821469) (lf 17248821469)) (node (lf 16980484317) (lf 8707601874500905631764) (lf 16980484317) (lf 16980484317))) (node (node (lf 5838675991) (lf 1135014321366990912) (lf 5838675991) (lf 5838675991)) (node (lf 1614019) (lf 1008919572671741996) (lf 1614019) (lf 1614019)) (node (lf 1621361843598311524) (lf 945864779774967878) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473693) (lf 1062930883168305172) (lf 3473693) (lf 3473693))) (node (node (lf 1564833) (lf 119856431841324) (lf 1564833) (lf 1564833)) (node (lf 6241689613) (lf 8265069186607118663734) (lf 6241689613) (lf 6241689613)) (node (lf 70926084186217) (lf 738665111048454152) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342663) (lf 9003056033251550101540) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 13087408156) (lf 9002893911361545863218) (lf 9463472261)) (node (lf 26941055082509) (lf 6715398552731947221016) (lf 26941055082509) (lf 26941055082509)) (node (lf 138003407855819) (lf 738665112055087112) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130745) (lf 9002812825677532119052) (lf 16712130745) (lf 16712130745))) (node (node (lf 11745239183) (lf 100059182366755) (lf 1098989367538090058) (lf 11745239183)) (node (lf 106115288719513) (lf 1080969471201902620) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990891) (lf 1062939679261450276) (lf 1990891) (lf 1990891)) (node (lf 2105535) (lf 9002776801278559600660) (lf 2105535) (lf 2105535))) (node (node (lf 10330320810210796666888) (lf 981902379597906006) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12027736550504384708614) (lf 1135026961187029036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 1044957722653294666) (lf 8255283307) (lf 8255283307)) (node (lf 3162411) (lf 828755800930730020) (lf 3162411) (lf 3162411))) (node (node (lf 6510092321) (lf 864791193677463606) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998018190) (lf 963875879145603136) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507124990184) (lf 1098979473275912200) (lf 132507124990184) (lf 132507124990184)) (node (lf 3162451) (lf 9002956955159259398182) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208302727) (lf 10939924564) (lf 990899682509815876) (lf 11208302727)) (node (lf 855780147877691534) (lf 8265006119719660945432) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510321749) (lf 891789698409218060) (lf 6510321749) (lf 6510321749)) (node (lf 8255135803) (lf 891789697402585100) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 927848737299611694) (lf 1099008059235991632) (lf 1204243)) (node (lf 16845856947) (lf 1135030259721961500) (lf 16845856947) (lf 16845856947)) (node (lf 6778560549) (lf 107758515421232) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 8117369114535909539860) (lf 8657969249) (lf 8657969249))) (node (node (lf 12416393353) (lf 83572547616792) (lf 12416393353) (lf 12416393353)) (node (lf 127556637982856) (lf 864786791604420654) (lf 127556637982856) (lf 127556637982856)) (node (lf 8389533805) (lf 1044957723861254236) (lf 8389533805) (lf 8389533805)) (node (lf 3424565) (lf 7231925407792333471780) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 981890281547448384) (lf 1351717) (lf 1351717)) (node (lf 120410953375891) (lf 963883575726997582) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 6124985642184786214924) (lf 16309182643) (lf 16309182643)) (node (lf 3408225) (lf 882798990822244394) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155655) (lf 3506545) (lf 891820483057057840) (lf 155655)) (node (lf 12416491657) (lf 1008926172962881626) (lf 12416491657) (lf 12416491657)) (node (lf 12618104422856248672278) (lf 1135030259721961556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 138555110105316) (lf 8707601870102859120652) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1187977) (lf 864780748853870616) (lf 8117477227315245695044) (lf 1187977)) (node (lf 1089971177395601554) (lf 9298239960631389061144) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778327) (lf 882786897200971796) (lf 778327) (lf 778327)) (node (lf 139105067180253) (lf 8707908114877520871436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5704458261) (lf 107215269298240) (lf 5704458261) (lf 5704458261)) (node (lf 1581121) (lf 102260219002924) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 1004413780731969604) (lf 16577798375) (lf 16577798375)) (node (lf 3383707) (lf 891794095449096212) (lf 3383707) (lf 3383707))) (node (node (lf 270359) (lf 119856431841308) (lf 270359) (lf 270359)) (node (lf 7315480645) (lf 9298140893534214635566) (lf 7315480645) (lf 7315480645)) (node (lf 16175194343) (lf 828743704423596040) (lf 16175194343) (lf 16175194343)) (node (lf 3522881) (lf 8117477209723059650596) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 129749620490288) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 783709901133545496) (lf 129205167055019) (lf 129205167055019)) (node (lf 16711950489) (lf 105012756471820) (lf 16711950489) (lf 16711950489)) (node (lf 70926621122665) (lf 882782497342357516) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3020136461) (lf 1135014318682636312) (lf 9003056050843736145988) (lf 3020136461)) (node (lf 11437512784544503480342) (lf 927837185984806940) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 876647) (lf 1098959680724262932) (lf 876647) (lf 876647)) (node (lf 1056879) (lf 747678907372978196) (lf 1056879) (lf 1056879))) (node (node (lf 10268893319) (lf 1008919577168183374) (lf 10268893319) (lf 10268893319)) (node (lf 1613893) (lf 117653516222508) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 1044943972181205062) (lf 16175145191) (lf 16175145191)) (node (lf 3440927) (lf 9002956945263654748180) (lf 3440927) (lf 3440927))) (node (node (lf 1564827) (lf 138548129792044) (lf 1564827) (lf 1564827)) (node (lf 12249124504285802430476) (lf 8855401025763917086774) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 62129722499121) (lf 8707610875103090622472) (lf 62129722499121) (lf 62129722499121)) (node (lf 3359055) (lf 882796790993518630) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10000375941) (lf 13087408172) (lf 9002920932959310135346) (lf 10000375941)) (node (lf 11068532859376786292772) (lf 783709903683698712) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9224371956933029609626) (lf 891787499385962504) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114409) (lf 990893082487259148) (lf 16712114409) (lf 16712114409))) (node (node (lf 11745222791) (lf 113262784528428) (lf 9003002010946742485066) (lf 11745222791)) (node (lf 12953526425) (lf 1080977167783411740) (lf 12953526425) (lf 12953526425)) (node (lf 1990819) (lf 1004410480183771174) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 891794094777827348) (lf 2023663) (lf 2023663))) (node (node (lf 1261025489527668744) (lf 1117010368419266646) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 14430036103) (lf 1117024657037197356) (lf 14430036103) (lf 14430036103)) (node (lf 16846266603) (lf 122610311200848) (lf 16846266603) (lf 16846266603)) (node (lf 3457325) (lf 8707628904894762926116) (lf 3457325) (lf 3457325))) (node (node (lf 12953329809) (lf 1008906381753581622) (lf 12953329809) (lf 12953329809)) (node (lf 62128917192783) (lf 1116998268757901376) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 9002920909869565952008) (lf 1990771) (lf 1990771)) (node (lf 3359063) (lf 801734195516145706) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 119857707352154) (lf 111063023091786) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 927825091759816728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510321693) (lf 122604942393356) (lf 6510321693) (lf 6510321693)) (node (lf 16980598971) (lf 909804095912099852) (lf 16980598971) (lf 16980598971))) (node (node (lf 10134659219) (lf 1080971124630487086) (lf 9003074085033454960744) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 927837185984806956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241445) (lf 127550328922160) (lf 15638241445) (lf 15638241445)) (node (lf 17249050865) (lf 882806691967041556) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107144219) (lf 837753103238774808) (lf 6107144219) (lf 6107144219)) (node (lf 5302214667) (lf 8855301942174068244526) (lf 5302214667) (lf 5302214667)) (node (lf 8389500973) (lf 1099000919389798492) (lf 8389500973) (lf 8389500973)) (node (lf 3408183) (lf 8707664933691781955620) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 1135012668878323776) (lf 1368103) (lf 1368103)) (node (lf 1089988771729391762) (lf 8043744299713359953998) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121131123) (lf 828743704692031500) (lf 8121131123) (lf 8121131123)) (node (lf 3514795) (lf 1044928579018293290) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 990899676335603760) (lf 1204357)) (node (lf 101166211170440) (lf 1117015862554853472) (lf 101166211170440) (lf 101166211170440)) (node (lf 14430134423) (lf 9150566962934502342742) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 747674509326467084) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033517067) (lf 89620398899224) (lf 945863679390908484) (lf 5033517067)) (node (lf 7852154917) (lf 105557411594268) (lf 7852154917) (lf 7852154917)) (node (lf 1827031) (lf 909808494965243924) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 738671705970737172) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83572884127876) (lf 1008911880586788928) (lf 83572884127876) (lf 83572884127876)) (node (lf 11806492703664705503264) (lf 105558753935404) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16577781959) (lf 1004423676336767044) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 7748542319452104507412) (lf 3326217) (lf 3326217))) (node (node (lf 221199) (lf 138548129792028) (lf 221199) (lf 221199)) (node (lf 7315480589) (lf 9150666020136072118318) (lf 7315480589) (lf 7315480589)) (node (lf 16040943791) (lf 8117233999950018412552) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 990882084149657636) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 1098993765584617520) (lf 2483101701)) (node (lf 1053944578863022218) (lf 927825091356885016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033349713947) (lf 12819300447) (lf 50033349713947) (lf 50033349713947)) (node (lf 1693419988264583272) (lf 990868890009862156) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9664831626) (lf 107215269134364) (lf 1062958370958999622) (lf 9664831626)) (node (lf 100617327796375) (lf 1080959575597105180) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 882795693293994020) (lf 1925349) (lf 1925349)) (node (lf 1007711) (lf 765693303735009300) (lf 1007711) (lf 1007711))) (node (node (lf 14429642899) (lf 1135020368882270286) (lf 14429642899) (lf 14429642899)) (node (lf 15369543813) (lf 136347495596076) (lf 15369543813) (lf 15369543813)) (node (lf 16175145189) (lf 1098987168514957382) (lf 16175145189) (lf 16175145189)) (node (lf 3195173) (lf 9003056024455457079316) (lf 3195173) (lf 3195173))) (node (node (lf 1826959) (lf 927837190414254126) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929432590) (lf 8855446063959214129210) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184976) (lf 801715503818473480) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3490127) (lf 1062950678270148646) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221666949) (lf 107214598701110) (lf 9002956961756329164850) (lf 13221666949)) (node (lf 1433647) (lf 9297942723055982067736) (lf 1433647) (lf 1433647)) (node (lf 6510321755) (lf 1062924286098661384) (lf 6510321755) (lf 6510321755)) (node (lf 141303956185273) (lf 7305793435686459179020) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 79724190736521) (lf 123156241842220) (lf 1044950569250865232) (lf 79724190736521)) (node (lf 1116998273120780440) (lf 136347495596060) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7852597349) (lf 1004423674323501094) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 1044916484390125588) (lf 2105473) (lf 2105473))) (node (node (lf 12416393367) (lf 1117012567442522202) (lf 12416393367) (lf 12416393367)) (node (lf 15637995717) (lf 819750795330633774) (lf 15637995717) (lf 15637995717)) (node (lf 16040943787) (lf 990907373118521426) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 882795691481890852) (lf 3506479) (lf 3506479))) (node (node (lf 1335331) (lf 864793392700719162) (lf 1335331) (lf 1335331)) (node (lf 50033618231379) (lf 9150548936441364922432) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 1062924286098538504) (lf 16577896691) (lf 16577896691)) (node (lf 3539287) (lf 93463857463338) (lf 3539287) (lf 3539287)))) (node (node (node (lf 145136138895364) (lf 131951059927075) (lf 127555697705040) (lf 145136138895364)) (node (lf 62126769446957) (lf 963853888913047576) (lf 62126769446957) (lf 62126769446957)) (node (lf 68725718556701) (lf 1044912086343999500) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 8707773006888699510796) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013723795) (lf 107214598209590) (lf 12013723795) (lf 12013723795)) (node (lf 16913006778) (lf 1080959575597105196) (lf 16913006778) (lf 16913006778)) (node (lf 16443547845) (lf 1004411580500721714) (lf 16443547845) (lf 16443547845)) (node (lf 17249018081) (lf 945857086750343188) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627467) (lf 1008889889079164952) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385788735498) (lf 8855364992568851546158) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 1099005867393450088) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359035) (lf 1062950678135930916) (lf 3359035) (lf 3359035))) (node (node (lf 12282355879) (lf 1117005966950203470) (lf 12282355879) (lf 12282355879)) (node (lf 64327672045651) (lf 9150593980134220103758) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121131109) (lf 7748299120674179547148) (lf 8121131109) (lf 8121131109)) (node (lf 3309923) (lf 101167015542832) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1062958370958917680) (lf 1204359)) (node (lf 127555698213000) (lf 1135043455203901560) (lf 127555698213000) (lf 127555698213000)) (node (lf 9076798001593970114710) (lf 9150666042126304673878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 6567806579146423091212) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624254603) (lf 963877532842246168) (lf 1098986069003206724) (lf 13624254603)) (node (lf 169332575715364) (lf 119852807585820) (lf 169332575715364) (lf 169332575715364)) (node (lf 12986944728738600452128) (lf 1004418175557320724) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050845) (lf 738671708118220820) (lf 17249050845) (lf 17249050845))) (node (node (lf 10201768068) (lf 1116998268757737507) (lf 10201768068) (lf 10201768068)) (node (lf 565315) (lf 1080969471201902636) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 1062972120760156228) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490073) (lf 9002920916466635718676) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614215221262) (lf 105562780467244) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315628113) (lf 864791189650931766) (lf 7315628113) (lf 7315628113)) (node (lf 8855513644349823500462) (lf 738665108900970504) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211591) (lf 8117513238520078680100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 10939924547) (lf 1099005860212703280) (lf 4630618117)) (node (lf 59926672416811) (lf 1008889885857513496) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510733439179) (lf 129755190755423) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130805) (lf 828760197366693900) (lf 16712130805) (lf 16712130805))) (node (node (lf 5301723143) (lf 119859854393372) (lf 945866977925791818) (lf 5301723143)) (node (lf 9076653869361651925142) (lf 1080963973643681820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 945846088077295652) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 7453250299084138692628) (lf 2105595) (lf 2105595))) (node (node (lf 7896026202252887867526) (lf 123158389325908) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 47834057990151) (lf 1117010363385823276) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712081641) (lf 990902975072010314) (lf 16712081641) (lf 16712081641)) (node (lf 3162407) (lf 7305658340891777351716) (lf 3162407) (lf 3162407))) (node (node (lf 4362346525) (lf 1008901983707070510) (lf 4362346525) (lf 4362346525)) (node (lf 131405532684431) (lf 8265069192104676802624) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 1062924286098276360) (lf 132507192107241) (lf 132507192107241)) (node (lf 3244369) (lf 9002893904764476096550) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1543577607) (lf 105562780491840) (lf 9003074055346641010738) (lf 1543577607)) (node (lf 96218744414351) (lf 837753099212242968) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398294557) (lf 738667311078342668) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 8117450174931155845132) (lf 2056315) (lf 2056315))) (node (node (lf 79724123619464) (lf 136350381572140) (lf 1062970465587003472) (lf 79724123619464)) (node (lf 11585104751532957909018) (lf 1117010363385823260) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693637) (lf 990885382885965866) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 7231925398996240449556) (lf 8658067521) (lf 8658067521))) (node (node (lf 10268876937) (lf 1135030264486920288) (lf 10268876937) (lf 10268876937)) (node (lf 15637995657) (lf 837765193840148526) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 1062964968028889170) (lf 1941613) (lf 1941613)) (node (lf 3309873) (lf 1044925280483147812) (lf 3309873) (lf 3309873))) (node (node (lf 1351843) (lf 1116994971833925690) (lf 1351843) (lf 1351843)) (node (lf 102158438002440724053245970) (lf 9298167925027583557696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 8707908112678497615880) (lf 16577880275) (lf 16577880275)) (node (lf 3490139) (lf 8707664936990316838954) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9731907719) (lf 136349106503715) (lf 1062970470687408220) (lf 9731907719)) (node (lf 1369155863667154988) (lf 1134990677303263256) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 138553499295962) (lf 1098955282677751820) (lf 138553499295962) (lf 138553499295962)) (node (lf 68727329366109) (lf 1044912086343876620) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161436819) (lf 878307492936286266) (lf 14161436819) (lf 14161436819)) (node (lf 532543) (lf 927841584031383596) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 1062947375842844722) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 1098979474081218580) (lf 17248821441) (lf 17248821441))) (node (node (lf 51129237020685) (lf 9664036892) (lf 51129237020685) (lf 51129237020685)) (node (lf 981897982089117834) (lf 981880382318870574) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554573168868) (lf 630578717843881992) (lf 138554573168868) (lf 138554573168868)) (node (lf 3506491) (lf 7748515306650433257508) (lf 3506491) (lf 3506491))) (node (node (lf 15503646887) (lf 123154966773844) (lf 15503646887) (lf 15503646887)) (node (lf 64327135158293) (lf 1080981565829988436) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389332) (lf 9002677717688710758412) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3260777) (lf 1062947375842476080) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 127555697705008) (lf 155653)) (node (lf 12416508041) (lf 1008923973939626070) (lf 12416508041) (lf 12416508041)) (node (lf 12544308438262509879316) (lf 1135026961187029076) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 138555110105330) (lf 738667310071709708) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1122437) (lf 138551552508028) (lf 9002902928456405270596) (lf 1122437)) (node (lf 133603213631667) (lf 8265123213309972791320) (lf 133603213631667) (lf 133603213631667)) (node (lf 1826911) (lf 122605479002132) (lf 1826911) (lf 1826911)) (node (lf 14020102025498824900700) (lf 8560280119092047478796) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1946361877) (lf 1116999922454822970) (lf 1946361877) (lf 1946361877)) (node (lf 1564859) (lf 1116992771199516716) (lf 1564859) (lf 1564859)) (node (lf 7986798663) (lf 891820484734795844) (lf 7986798663) (lf 7986798663)) (node (lf 3293443) (lf 8117450179329202356244) (lf 3293443) (lf 3293443))) (node (node (lf 10478164980977407000588) (lf 113259361976348) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7315529803) (lf 8855401021365870575662) (lf 7315529803) (lf 7315529803)) (node (lf 7584210991) (lf 9002641686692668473352) (lf 7584210991) (lf 7584210991)) (node (lf 3440961) (lf 891802891542118436) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3391869) (lf 115454224498736) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 1008889885857382424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761433) (lf 9150666047623862812768) (lf 1761433) (lf 1761433)) (node (lf 16577650871) (lf 8707628891700623392780) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624500363) (lf 1116982327987077144) (lf 8707854102468317904964) (lf 13624500363)) (node (lf 11437260579116744491030) (lf 819750793317302300) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101304993) (lf 1062930883168428052) (lf 15101304993) (lf 15101304993)) (node (lf 9445872513900345131228) (lf 9002749779680795328532) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691175943) (lf 113262784577614) (lf 3691175943) (lf 3691175943)) (node (lf 1630403) (lf 1080977167783411756) (lf 1630403) (lf 1630403)) (node (lf 1621361844068098148) (lf 1004418178912763974) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490077) (lf 1098959680724140052) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 123154966773804) (lf 1826977) (lf 1826977)) (node (lf 7315431437) (lf 8855364996966898057270) (lf 7315431437) (lf 7315431437)) (node (lf 62129722695761) (lf 8117306057544056471560) (lf 62129722695761) (lf 62129722695761)) (node (lf 3162443) (lf 9003074047650059616292) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 9664036899) (lf 891810588123512882) (lf 10000343173)) (node (lf 59926672416805) (lf 6862972505321892069400) (lf 59926672416805) (lf 59926672416805)) (node (lf 9224371956933029675210) (lf 1004393985495842824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 882806691430170636) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892722831) (lf 100060054863916) (lf 8117513259410799607882) (lf 13892722831)) (node (lf 136902151184567) (lf 1116998268757737500) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925315) (lf 1098968476817285156) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 801722100888240148) (lf 2056439) (lf 2056439))) (node (node (lf 1261025489527685140) (lf 1008923975214694486) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 14430101703) (lf 1080987063388209196) (lf 14430101703) (lf 14430101703)) (node (lf 7315742763) (lf 1062960569982378058) (lf 7315742763) (lf 7315742763)) (node (lf 3375405) (lf 7231889378995314442276) (lf 3375405) (lf 3375405))) (node (node (lf 10805780625) (lf 927841588460765238) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092016033906830) (lf 981890277923520576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541484) (lf 882780299124572168) (lf 140753663541484) (lf 140753663541484)) (node (lf 3195219) (lf 8707908129171172032550) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355786375) (lf 13087408212) (lf 1062957276547874884) (lf 13355786375)) (node (lf 1071961176664260774) (lf 8855301930079440338968) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057749) (lf 1004411577950584844) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599027) (lf 8117459182130410602508) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 107214061338670) (lf 8707854110164899299410) (lf 3422724115)) (node (lf 12550758555) (lf 1117024657037197340) (lf 12550758555) (lf 12550758555)) (node (lf 15906709733) (lf 122609103093808) (lf 15906709733) (lf 15906709733)) (node (lf 8657969217) (lf 8560090972305744085012) (lf 8657969217) (lf 8657969217))) (node (node (lf 6789122479188201341064) (lf 83572547747864) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1663051) (lf 7896071250339426730030) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1062970465587028060) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506485) (lf 7305712384087305895972) (lf 3506485) (lf 3506485))) (node (node (lf 10773348923200854310916) (lf 1008911879311720512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 133605092909203) (lf 981897974504915022) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 6272559594774731063308) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3440993) (lf 8560172049193664806954) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 909834881834975280) (lf 77978150488493595035746308)) (node (lf 15637880997) (lf 1080983767000940634) (lf 15637880997) (lf 15637880997)) (node (lf 12618104422856248573974) (lf 1117024657037197396) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023543) (lf 9002749775282748817420) (lf 2023543) (lf 2023543))) (node (node (lf 1253513) (lf 878307490654584856) (lf 8560199085085080240196) (lf 1253513)) (node (lf 1089973376418857106) (lf 95660598984732) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778319) (lf 1004410478975811604) (lf 778319) (lf 778319)) (node (lf 16980599021) (lf 9003056020057410568204) (lf 16980599021) (lf 16980599021))) (node (node (lf 1946329093) (lf 963875884313002048) (lf 1946329093) (lf 1946329093)) (node (lf 1441222253865320496) (lf 1080966172666970156) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 15638257831) (lf 122608700489796) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 7748524305053594992660) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 123154966773788) (lf 270351) (lf 270351)) (node (lf 5033730061) (lf 8855446057362144362542) (lf 5033730061) (lf 5033730061)) (node (lf 16175194319) (lf 7231790284410349322248) (lf 16175194319) (lf 16175194319)) (node (lf 3547567) (lf 8560199067492894195748) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3506557) (lf 134148203872304) (lf 1089541)) (node (lf 837765199679471754) (lf 819738698689380376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2039961) (lf 105013293342740) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259515496) (lf 891789696731316236) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 79174300680324) (lf 13086588956) (lf 9003074065242245660740) (lf 79174300680324)) (node (lf 101717107957927) (lf 95663149137948) (lf 101717107957927) (lf 101717107957927)) (node (lf 942183) (lf 1099000914557960212) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 7748380189865518874644) (lf 1056863) (lf 1056863))) (node (node (lf 12282175639) (lf 1008919579315667022) (lf 12282175639) (lf 12282175639)) (node (lf 6778691653) (lf 119852807913516) (lf 6778691653) (lf 6778691653)) (node (lf 1908967) (lf 1044957722384859206) (lf 1908967) (lf 1908967)) (node (lf 3490079) (lf 8707854076080038838292) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 819750799357165614) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 8855446061760190873654) (lf 1695823) (lf 1695823)) (node (lf 70926084153425) (lf 9002758780282980319240) (lf 70926084153425) (lf 70926084153425)) (node (lf 3408207) (lf 91264834207782) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11074117765) (lf 95668451541038) (lf 1044932977064804402) (lf 11074117765)) (node (lf 11068532859376786292748) (lf 8264925054926368129048) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9224371956382669815962) (lf 1004411577682149384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 1044936278015803404) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892706439) (lf 10939433004) (lf 9003056054142271029322) (lf 13892706439)) (node (lf 16711688377) (lf 119852807913500) (lf 16711688377) (lf 16711688377)) (node (lf 8929278100447367282850) (lf 1004411579695415334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958111) (lf 81369229557780) (lf 1958111) (lf 1958111))) (node (node (lf 101715094462613) (lf 1135024766928781398) (lf 101715094462613) (lf 101715094462613)) (node (lf 127008023109831) (lf 1135039055815114796) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 127556167467088) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 9002776810074652622884) (lf 3359023) (lf 3359023))) (node (node (lf 15100813457) (lf 1080963975791640630) (lf 15100813457) (lf 15100813457)) (node (lf 7584096337) (lf 1135012667535818816) (lf 7584096337) (lf 7584096337)) (node (lf 8255348851) (lf 945830694042075144) (lf 8255348851) (lf 8255348851)) (node (lf 3408215) (lf 101166478655530) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355901063) (lf 119859854835802) (lf 1062960575082758218) (lf 13355901063)) (node (lf 35737416622125) (lf 7896134288639582126104) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725987057693) (lf 945832893937762316) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 7748542315054057996300) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094675) (lf 1116999921649516590) (lf 10403094675) (lf 10403094675)) (node (lf 16980123835) (lf 95663149137964) (lf 16980123835) (lf 16980123835)) (node (lf 16443613413) (lf 129749620613168) (lf 16443613413) (lf 16443613413)) (node (lf 17249050849) (lf 891813891221798932) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107389979) (lf 864774701003046936) (lf 6107389979) (lf 6107389979)) (node (lf 58829979639883) (lf 9150449847353957941294) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 1062977062656868447) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424567) (lf 9002812838871671652388) (lf 3424567) (lf 3424567))) (node (node (lf 56628540203047) (lf 113259362025550) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089990970752647314) (lf 8265105228598277226574) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389566579) (lf 7231790286609372577804) (lf 8389566579) (lf 8389566579)) (node (lf 3539297) (lf 1062942977796210730) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1044942872669356080) (lf 1335429)) (node (lf 127555698213028) (lf 1135030261064368224) (lf 127555698213028) (lf 127555698213028)) (node (lf 16577650887) (lf 8855446079352376918102) (lf 16577650887) (lf 16577650887)) (node (lf 16712130803) (lf 8707610877302113878028) (lf 16712130803) (lf 16712130803))) (node (node (lf 9597722763) (lf 83568521404440) (lf 990899676335702084) (lf 9597722763)) (node (lf 7852154901) (lf 113254932512796) (lf 7852154901) (lf 7852154901)) (node (lf 1827023) (lf 1004413777510744084) (lf 1827023) (lf 1827023)) (node (lf 17249050869) (lf 828752501322055700) (lf 17249050869) (lf 17249050869))) (node (node (lf 10201768082) (lf 1008913531800387648) (lf 10201768082) (lf 10201768082)) (node (lf 12953526433) (lf 963875879145439276) (lf 12953526433) (lf 12953526433)) (node (lf 16577781927) (lf 1044942872669577284) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 8117477200926966628372) (lf 3375385) (lf 3375385))) (node (node (lf 778267) (lf 95667175669804) (lf 778267) (lf 778267)) (node (lf 6241787973) (lf 9298239972726016966702) (lf 6241787973) (lf 6241787973)) (node (lf 16040911055) (lf 8707529810309797806088) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 1044925280483409956) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 1062970465587003440) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 83568521216024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 67626072694811) (lf 107764958093380) (lf 67626072694811) (lf 67626072694811)) (node (lf 1693423836756623464) (lf 1044912086343614476) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 9463480452) (lf 113262784528412) (lf 1098987168514834502) (lf 9463480452)) (node (lf 135801968418983) (lf 1116988373152940060) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990885) (lf 891802892548751396) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 6567806583544469602324) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 117660831105108) (lf 12282159239) (lf 12282159239)) (node (lf 125357547602052) (lf 138546787287084) (lf 125357547602052) (lf 125357547602052)) (node (lf 16712016101) (lf 1099000917913403462) (lf 16712016101) (lf 16712016101)) (node (lf 3227941) (lf 9003074038853966594068) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627507527822) (lf 95667175981102) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717255) (lf 9150666026733141884986) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991999184944) (lf 101164196954120) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3539279) (lf 882796791798988838) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221798021) (lf 102265521307706) (lf 9003001997752602951730) (lf 13221798021)) (node (lf 26941189349415) (lf 7084369463003828371480) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725987057755) (lf 1098953083654496264) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018041) (lf 7453367388276404027404) (lf 17249018041) (lf 17249018041))) (node (node (lf 88520417976457) (lf 123158389325868) (lf 1062964968028782672) (lf 88520417976457)) (node (lf 1531963) (lf 138546787287068) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 1062972118746890278) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 1062930883168043028) (lf 8658067577) (lf 8658067577))) (node (node (lf 101715631349909) (lf 1135026965952036954) (lf 101715631349909) (lf 101715631349909)) (node (lf 13356277897) (lf 8264961095818015064110) (lf 13356277897) (lf 13356277897)) (node (lf 16846250187) (lf 1004423677276291154) (lf 16846250187) (lf 16846250187)) (node (lf 3178801) (lf 891802890870849572) (lf 3178801) (lf 3178801))) (node (node (lf 303139) (lf 102264245747770) (lf 303139) (lf 303139)) (node (lf 47834460741651) (lf 8855419045659984740416) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846332147) (lf 1098953083654373384) (lf 16846332147) (lf 16846332147)) (node (lf 3359067) (lf 990885382684278826) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1188963496369373188) (lf 131952335257712) (lf 129754720993360) (lf 1188963496369373188)) (node (lf 1369129474381430828) (lf 1008889885857841176) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8389369885) (lf 1044957718492545036) (lf 8389369885) (lf 8389369885)) (node (lf 16846119099) (lf 9002920912068589207564) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161207443) (lf 1008913531129298998) (lf 14161207443) (lf 14161207443)) (node (lf 16913006778) (lf 1116988373152940076) (lf 16913006778) (lf 16913006778)) (node (lf 16443547813) (lf 909824987639660594) (lf 16443547813) (lf 16443547813)) (node (lf 17249018049) (lf 990893083024130068) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111115) (lf 1080947483117223960) (lf 14698111115) (lf 14698111115)) (node (lf 129207314800843) (lf 9150512897748741242926) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957302051044) (lf 1099008059235991647) (lf 131957302051044) (lf 131957302051044)) (node (lf 3391803) (lf 1098979475154960420) (lf 3391803) (lf 3391803))) (node (node (lf 11745419399) (lf 1135020365459718222) (lf 11745419399) (lf 11745419399)) (node (lf 51132995624981) (lf 9150666037728258162766) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131093) (lf 8117234002149041668108) (lf 8121131093) (lf 8121131093)) (node (lf 3342691) (lf 882803388063301680) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1098987168514752560) (lf 1335431)) (node (lf 127555698196616) (lf 83565836730392) (lf 127555698196616) (lf 127555698196616)) (node (lf 1843415) (lf 9298276023513268551766) (lf 1843415) (lf 1843415)) (node (lf 16577880279) (lf 828755799320117260) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476787339) (lf 981891931351760920) (lf 8117513256112264724548) (lf 11476787339)) (node (lf 169332575715348) (lf 123151745122332) (lf 169332575715348) (lf 169332575715348)) (node (lf 12987084341976450695200) (lf 990873288258060308) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664527069) (lf 7748371182666264117268) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237015) (lf 1116998271643877440) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 1116998268757737516) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 1098986069003329604) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375389) (lf 945837291111841812) (lf 3375389) (lf 3375389))) (node (node (lf 1319067) (lf 113259361976364) (lf 1319067) (lf 1319067)) (node (lf 6241787917) (lf 8265006136212335362102) (lf 6241787917) (lf 6241787917)) (node (lf 1974385) (lf 6567779555349635563528) (lf 1974385) (lf 1974385)) (node (lf 3227975) (lf 9002956954059747770404) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 89620399390744) (lf 1099008059235991600) (lf 2483200005)) (node (lf 24741897609229) (lf 1080947480969183256) (lf 24741897609229) (lf 24741897609229)) (node (lf 138003542139083) (lf 860268901815189512) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554745) (lf 801717704855011340) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301985295) (lf 131954482479132) (lf 990902974870585418) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 927847081589604380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 990882084351082532) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 765693305882492948) (lf 2105591) (lf 2105591))) (node (node (lf 1253401) (lf 131954482479188) (lf 1253401) (lf 1253401)) (node (lf 12027736550504854511682) (lf 1008926169741606956) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1974505) (lf 1004423676739420234) (lf 1974505) (lf 1974505)) (node (lf 3227943) (lf 747687703466000420) (lf 3227943) (lf 3227943))) (node (node (lf 6509830173) (lf 1080959577745129518) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998051014) (lf 8855365002464456196160) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303419347177) (lf 1098953083654111240) (lf 141303419347177) (lf 141303419347177)) (node (lf 3260753) (lf 1044926379995037734) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2617319431) (lf 107215269789760) (lf 909834889216999492) (lf 2617319431)) (node (lf 131403384971431) (lf 8855274908481676066840) (lf 131403384971431) (lf 131403384971431)) (node (lf 8389369947) (lf 1004393985764278284) (lf 8389369947) (lf 8389369947)) (node (lf 8389615707) (lf 8560172032700990390284) (lf 8389615707) (lf 8389615707))) (node (node (lf 87970662170764) (lf 136352529055788) (lf 1098999263142838352) (lf 87970662170764)) (node (lf 11585104751532957843482) (lf 1008926169741606940) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693605) (lf 1004423674591936554) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 7305712375291212873748) (lf 8658034801) (lf 8658034801))) (node (node (lf 12416393365) (lf 1117024662070427760) (lf 12416393365) (lf 12416393365)) (node (lf 1908933) (lf 8264979110216524578862) (lf 1908933) (lf 1908933)) (node (lf 7584194667) (lf 1062972121699680338) (lf 7584194667) (lf 7584194667)) (node (lf 3326257) (lf 1062939679261065252) (lf 3326257) (lf 3326257))) (node (node (lf 1368227) (lf 927847086018904128) (lf 1368227) (lf 1368227)) (node (lf 102158438020455122562727954) (lf 9150666030031676768320) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 9003056017858387312648) (lf 16577880243) (lf 16577880243)) (node (lf 3277149) (lf 101166478917674) (lf 3277149) (lf 3277149)))) (node (node (node (lf 9731907719) (lf 136350381768824) (lf 1062977067757174888) (lf 9731907719)) (node (lf 1466419) (lf 8043744270026546003992) (lf 1466419) (lf 1466419)) (node (lf 15034196186) (lf 1099000914021089292) (lf 15034196186) (lf 15034196186)) (node (lf 114852675792889672658419804) (lf 1062926485121794060) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7748434236364146507923) (lf 927848738104918074) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 100061195714604) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 1098983324385181746) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 7305793440084505690132) (lf 3162371) (lf 3162371))) (node (node (lf 10477894764999764770828) (lf 95667175669788) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1053955576127045770) (lf 1008901980485746734) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 630578719991365640) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 8117450188125295378468) (lf 3522875) (lf 3522875))) (node (node (lf 8486322024707295297670) (lf 131951059927124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045637) (lf 1117010363385823316) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028083) (lf 6272631652368769122316) (lf 139104933028083) (lf 139104933028083)) (node (lf 3309929) (lf 1098976173398310960) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 129754720993328) (lf 548869)) (node (lf 15637880999) (lf 1080981567977685078) (lf 15637880999) (lf 15637880999)) (node (lf 12544308438262509764628) (lf 1080987063388209236) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136355885498596) (lf 8117306059743079727116) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10268844169) (lf 89620398571544) (lf 909834882237677636) (lf 10268844169)) (node (lf 837769598262853778) (lf 8855446045267516456984) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794719) (lf 1004400583371014164) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 8707854071681992327180) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46731190542357) (lf 1135014320964337722) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564855) (lf 1135007169977434156) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1004411581708681284) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 8707745989688981749780) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875768844) (lf 9664364572) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5436432397) (lf 8855419035764380090414) (lf 5436432397) (lf 5436432397)) (node (lf 7449731119) (lf 6051198663690790535176) (lf 7449731119) (lf 7449731119)) (node (lf 3473729) (lf 8707755005684329529380) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 3416479) (lf 120952453726256) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 1080947480969052184) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 2040033) (lf 9298240000213807661152) (lf 2040033) (lf 2040033)) (node (lf 9150697582724241866934) (lf 9002776796880513089548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7453250302387237781643) (lf 1116999920173121560) (lf 9003002007648207601732) (lf 7453250302387237781643)) (node (lf 11437512784544503578662) (lf 837765192095219740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1153045214564941984) (lf 1062972117538930708) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056891) (lf 747678905225494548) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 963883583041880142) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 1117005965339246636) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 990900776048754758) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522845) (lf 8117513229723985657876) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 131951059927084) (lf 1269911) (lf 1269911)) (node (lf 7315628045) (lf 1008906378532257846) (lf 7315628045) (lf 7315628045)) (node (lf 62129722695729) (lf 8707601867903835865096) (lf 62129722695729) (lf 62129722695729)) (node (lf 3195211) (lf 801731996492890150) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 10939924524) (lf 8707755013380910923826) (lf 11074084997)) (node (lf 59926672416781) (lf 7084333434206809341976) (lf 59926672416781) (lf 59926672416781)) (node (lf 8191345281055680184474) (lf 101164197339144) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018101) (lf 909828289194442764) (lf 17249018101) (lf 17249018101))) (node (node (lf 11745222795) (lf 107215269134380) (lf 9002956974950468698186) (lf 11745222795)) (node (lf 12416639129) (lf 963883575726948380) (lf 12416639129) (lf 12416639129)) (node (lf 1925283) (lf 1004400584578973734) (lf 1925283) (lf 1925283)) (node (lf 2056431) (lf 101165002260500) (lf 2056431) (lf 2056431))) (node (node (lf 1261021641035644936) (lf 1008923977362178134) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 15503843527) (lf 1117015860944044076) (lf 15503843527) (lf 15503843527)) (node (lf 7181262891) (lf 1062972121162809418) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 7453250307880231714852) (lf 3391789) (lf 3391789))) (node (node (lf 12953329817) (lf 100065222492214) (lf 12953329817) (lf 12953329817)) (node (lf 6510223439) (lf 1008911876090396736) (lf 6510223439) (lf 6510223439)) (node (lf 140753663541480) (lf 9002893888271801679880) (lf 140753663541480) (lf 140753663541480)) (node (lf 3277139) (lf 9003056034351061729318) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 117658684096598) (lf 1098986073566904388) (lf 11208351879)) (node (lf 1071961176664260750) (lf 9150449835259330035736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555767837) (lf 909804096918732812) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599019) (lf 8707754992490189996044) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 963877534318641198) (lf 9003002015344788996178) (lf 5570207763)) (node (lf 16845856939) (lf 1135039055815114780) (lf 16845856939) (lf 16845856939)) (node (lf 16443580645) (lf 120952655151152) (lf 16443580645) (lf 16443580645)) (node (lf 8657838145) (lf 8707664924895688933396) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269787) (lf 783709907710230552) (lf 1269787) (lf 1269787)) (node (lf 6107553867) (lf 8043645202929371578414) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 1062972122370768988) (lf 7584194605) (lf 7584194605)) (node (lf 3522869) (lf 801730898994544676) (lf 3522869) (lf 3522869))) (node (node (lf 15369281669) (lf 1080969473349779520) (lf 15369281669) (lf 15369281669)) (node (lf 1089990970954113218) (lf 1008919572671791182) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 666609713886167052) (lf 2007157) (lf 2007157)) (node (lf 3473761) (lf 9002893906963499352106) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 107757508788272) (lf 1106053)) (node (lf 15637717129) (lf 1135026962529484890) (lf 15637717129) (lf 15637717129)) (node (lf 14430134471) (lf 1135039055815114836) (lf 14430134471) (lf 14430134471)) (node (lf 8121147479) (lf 828753600296828940) (lf 8121147479) (lf 8121147479))) (node (node (lf 1138699) (lf 927848735823216664) (lf 8707773037675025088580) (lf 1138699)) (node (lf 8929061901273685835922) (lf 100059182366748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843423) (lf 891794096455729172) (lf 1843423) (lf 1843423)) (node (lf 16980599005) (lf 9003074034455920082956) (lf 16980599005) (lf 16980599005))) (node (node (lf 5704491029) (lf 963877535526600768) (lf 5704491029) (lf 5704491029)) (node (lf 1441222253865320480) (lf 1116994970222805036) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911047) (lf 945863680263340100) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 8707754996888236507156) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 131951059927068) (lf 778273) (lf 778273)) (node (lf 7315628107) (lf 9150593962542034059310) (lf 7315628107) (lf 7315628107)) (node (lf 16175194287) (lf 7453151213295266594824) (lf 16175194287) (lf 16175194287)) (node (lf 3178821) (lf 8707773020082839044132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3539325) (lf 990907372917112880) (lf 872488965)) (node (lf 1053944579064422562) (lf 837753097467297816) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 136354475983000) (lf 105014367084580) (lf 136354475983000) (lf 136354475983000)) (node (lf 13872528070710259515496) (lf 909804095509233676) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 79174300680324) (lf 107214597963804) (lf 945864778902536262) (lf 79174300680324)) (node (lf 135802102669491) (lf 981880382318559260) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 1004393987374891044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007735) (lf 8707610881700160389140) (lf 1007735) (lf 1007735))) (node (node (lf 14429659287) (lf 1080977173353726030) (lf 14429659287) (lf 14429659287)) (node (lf 5704818693) (lf 123151745450028) (lf 5704818693) (lf 5704818693)) (node (lf 136905372803301) (lf 1062958370959122502) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522847) (lf 9003001981259928535060) (lf 3522847) (lf 3522847))) (node (node (lf 1237135) (lf 837765197866680366) (lf 1237135) (lf 1237135)) (node (lf 44535523139655) (lf 9150666024534118629430) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084153393) (lf 765686706665242632) (lf 70926084153393) (lf 70926084153393)) (node (lf 3440975) (lf 1062940778772693030) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13221601413) (lf 107214061830190) (lf 1062947375842721842) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 8855220865286147522584) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1810525) (lf 1004423672310235144) (lf 1810525) (lf 1810525)) (node (lf 16712114361) (lf 1062950676525318156) (lf 16712114361) (lf 16712114361))) (node (node (lf 13892968591) (lf 13086916652) (lf 9003074068540780544074) (lf 13892968591)) (node (lf 136902151184537) (lf 123151745450012) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876069) (lf 1004413778718703654) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 945837291111579668) (lf 1958079) (lf 1958079))) (node (node (lf 10268893333) (lf 1008926176385433690) (lf 10268893333) (lf 10268893333)) (node (lf 8486466157489704943750) (lf 1135043453861691436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 127558314950736) (lf 15906726059) (lf 15906726059)) (node (lf 3408175) (lf 801730896981262372) (lf 3408175) (lf 3408175))) (node (node (lf 15101075617) (lf 1116992772810670134) (lf 15101075617) (lf 15101075617)) (node (lf 1513271053890756686) (lf 8043744292016778559552) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852679251) (lf 990866690986868744) (lf 7852679251) (lf 7852679251)) (node (lf 3424599) (lf 882798990016774186) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 123156242235488) (lf 115461069619280) (lf 13356032135)) (node (lf 62125695688749) (lf 8265069170114444247064) (lf 62125695688749) (lf 62125695688749)) (node (lf 8389369941) (lf 990868890211549196) (lf 8389369941) (lf 8389369941)) (node (lf 16846315707) (lf 8117477196528920117260) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 878307492667850806) (lf 12013707411) (lf 12013707411)) (node (lf 1573050) (lf 963865983540641836) (lf 1573050) (lf 1573050)) (node (lf 15906676933) (lf 129757338239024) (lf 15906676933) (lf 15906676933)) (node (lf 17249050817) (lf 909828289731313684) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 927825095786348568) (lf 12550627475) (lf 12550627475)) (node (lf 50033081278475) (lf 9298023799943902789678) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 1062977070374420584) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506487) (lf 891813892295540772) (lf 3506487) (lf 3506487))) (node (node (lf 10847144907794593103878) (lf 1008919575893114958) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8929206034056095482002) (lf 9150548944137946316878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 7453151215494289850380) (lf 68727597867093) (lf 68727597867093)) (node (lf 3162467) (lf 8707908131370195288106) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1062957271447273520) (lf 1597573)) (node (lf 127554490237064) (lf 1117024658647875696) (lf 127554490237064) (lf 127554490237064)) (node (lf 14430036119) (lf 9150593984532266614870) (lf 14430036119) (lf 14430036119)) (node (lf 16712130791) (lf 9002758782482003574796) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403029131) (lf 107212584943640) (lf 1044942872669454404) (lf 10403029131)) (node (lf 7852040213) (lf 5637505052) (lf 7852040213) (lf 7852040213)) (node (lf 1843297) (lf 122605479264276) (lf 1843297) (lf 1843297)) (node (lf 141304224653533) (lf 7231862348601457147924) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83572884127876) (lf 1080969474624847936) (lf 83572884127876) (lf 83572884127876)) (node (lf 17248559289) (lf 981890277923356716) (lf 17248559289) (lf 17248559289)) (node (lf 15503777959) (lf 1044957722250641476) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 8560199058696801173524) (lf 3408153) (lf 3408153))) (node (node (lf 188431) (lf 100065222246444) (lf 188431) (lf 188431)) (node (lf 7315529797) (lf 9298276001523035996206) (lf 7315529797) (lf 7315529797)) (node (lf 16040911023) (lf 9002677715489687502856) (lf 16040911023) (lf 16040911023)) (node (lf 3342661) (lf 1062939679261327396) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1098999263142838320) (lf 1409392645)) (node (lf 26941055131685) (lf 963853888912719896) (lf 26941055131685) (lf 26941055131685)) (node (lf 104576584825608357357961242) (lf 122608834625599) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693423836756607080) (lf 1062926485121531916) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 9664831620) (lf 13086916636) (lf 8707908146763358076998) (lf 9664831620)) (node (lf 7010591510958326464662) (lf 864791188308672540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 1004411579561197604) (lf 1876163) (lf 1876163)) (node (lf 974943) (lf 828755799856988180) (lf 974943) (lf 974943))) (node (node (lf 14429642887) (lf 119859854393428) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 1008923970718318636) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 122609103142986) (lf 1908965) (lf 1908965)) (node (lf 3309861) (lf 747687701318516772) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 963865987433283630) (lf 1318945) (lf 1318945)) (node (lf 113813078204559) (lf 927847081992372288) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991998988336) (lf 882780298319101960) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3178833) (lf 7748515307749944885286) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 105562780467235) (lf 8707908135768241799218) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 819738700702728216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332555816989) (lf 666609717040283660) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712016057) (lf 882782498147827724) (lf 16712016057) (lf 16712016057))) (node (node (lf 720655664502898824) (lf 131952334995500) (lf 1098993765584617552) (lf 720655664502898824)) (node (lf 32439015923739) (lf 981902372551442460) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258149) (lf 1099000915765919782) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 1098959680723877908) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805780629) (lf 1080987068958376032) (lf 10805780629) (lf 10805780629)) (node (lf 1908935) (lf 8855256906177794457646) (lf 1908935) (lf 1908935)) (node (lf 16846250155) (lf 1044950569250971730) (lf 16846250155) (lf 16846250155)) (node (lf 3211569) (lf 90165322580004) (lf 3211569) (lf 3211569))) (node (node (lf 319523) (lf 1008908580776837178) (lf 319523) (lf 319523)) (node (lf 102158438020456222141603906) (lf 8855446067257749012544) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 8707854069482969071624) (lf 16443662547) (lf 16443662547)) (node (lf 3391835) (lf 1062942977795948586) (lf 3391835) (lf 3391835)))) (node (node (node (lf 145137145552902) (lf 131951059927107) (lf 134152767570000) (lf 145137145552902)) (node (lf 11216124835161333678124) (lf 1080947480969510936) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 105181121531399715726983196) (lf 1062926485121916940) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2072701) (lf 945832893065330700) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 1080971125167358006) (lf 12013756563) (lf 12013756563)) (node (lf 2064570) (lf 1135002771930857516) (lf 2064570) (lf 2064570)) (node (lf 15369543845) (lf 1004423675128807474) (lf 15369543845) (lf 15369543845)) (node (lf 17248952545) (lf 1044936278552674324) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698373275) (lf 1116976280136253464) (lf 14698373275) (lf 14698373275)) (node (lf 120410416439435) (lf 9298086850338686091310) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168874) (lf 5460866824533992112136) (lf 138554573168874) (lf 138554573168874)) (node (lf 3440955) (lf 7453367401470543560740) (lf 3440955) (lf 3440955))) (node (node (lf 15503581351) (lf 117657408553044) (lf 15503581351) (lf 15503581351)) (node (lf 64327135158341) (lf 981902372551442516) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566549) (lf 8559955859918876213260) (lf 8389566549) (lf 8389566549)) (node (lf 3178857) (lf 97861903990832) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 111056043720752) (lf 1597575)) (node (lf 1400875) (lf 783709901133414424) (lf 1400875) (lf 1400875)) (node (lf 16711950551) (lf 9150593986731289870426) (lf 16711950551) (lf 16711950551)) (node (lf 16577880247) (lf 7231889365801174908940) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624270987) (lf 1008895936929988632) (lf 8707809066472044118084) (lf 13624270987)) (node (lf 1387172460260261908) (lf 131948911886364) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 106390194929471084095471648) (lf 1004423673115541524) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16980549869) (lf 8117306064141126238228) (lf 16980549869) (lf 16980549869))) (node (node (lf 1677910023) (lf 1116998268757762112) (lf 1677910023) (lf 1677910023)) (node (lf 614467) (lf 1135012667535654956) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 909835982755938374) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 990873288056635412) (lf 3391773) (lf 3391773))) (node (node (lf 1319063) (lf 9664364588) (lf 1319063) (lf 1319063)) (node (lf 7315529741) (lf 8855301946572114755638) (lf 7315529741) (lf 7315529741)) (node (lf 62129856913457) (lf 7231862342004387381256) (lf 62129856913457) (lf 62129856913457)) (node (lf 3260743) (lf 8707854084876131860516) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 107212585435160) (lf 1062950679075455026) (lf 4630683653)) (node (lf 59926403964965) (lf 1116976278525018136) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510733373595) (lf 666607518017028104) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130793) (lf 8560090967907697573900) (lf 16712130793) (lf 16712130793))) (node (node (lf 9731956875) (lf 136352529055772) (lf 1044946171204337738) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 105558753935388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 1004423674189283364) (lf 1892547) (lf 1892547)) (node (lf 2105583) (lf 8117333085738890510356) (lf 2105583) (lf 2105583))) (node (node (lf 13745439023113) (lf 136352529055828) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027664488512300269574) (lf 1080983764853276716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2040041) (lf 1044946177043005514) (lf 2040041) (lf 2040041)) (node (lf 3309863) (lf 765702099828031524) (lf 3309863) (lf 3309863))) (node (node (lf 4362346521) (lf 1116988374764159022) (lf 4362346521) (lf 4362346521)) (node (lf 999912930287337614) (lf 9150512907644345892928) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153054011731837160) (lf 801715505831755784) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3293521) (lf 1062940778772955174) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4764803079) (lf 113260637585486) (lf 107764488208452) (lf 4764803079)) (node (lf 131403384971407) (lf 7600923333064909127704) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241869853) (lf 801717705861644300) (lf 6241869853) (lf 6241869853)) (node (lf 8389615675) (lf 8707745985290935238668) (lf 8389615675) (lf 8389615675))) (node (node (lf 87970662170760) (lf 878301994572759086) (lf 1062977062656868432) (lf 87970662170760)) (node (lf 12550824107) (lf 1135026961187029020) (lf 12550824107) (lf 12550824107)) (node (lf 7852564549) (lf 1062942977796333610) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 801722102901522452) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805780617) (lf 1135039060579942512) (lf 10805780617) (lf 10805780617)) (node (lf 1613961) (lf 9150422825756193669166) (lf 1613961) (lf 1613961)) (node (lf 68726792478765) (lf 1098993765584724050) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375413) (lf 1098968476816900132) (lf 3375413) (lf 3375413))) (node (node (lf 1400995) (lf 105562780631104) (lf 1400995) (lf 1400995)) (node (lf 102158438020456222074355730) (lf 9298239982621621616704) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 9003074032256896827400) (lf 16846315731) (lf 16846315731)) (node (lf 3318163) (lf 1062950678538584106) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 136349106503747) (lf 1099005864776204392) (lf 1122439)) (node (lf 3959873587) (lf 8265105198911463276568) (lf 3959873587) (lf 3959873587)) (node (lf 138553499295962) (lf 738671709124853780) (lf 138553499295962) (lf 138553499295962)) (node (lf 14020102025499227619436) (lf 1098955282677628940) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1220629) (lf 107214866645050) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 963870381587218476) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 122608835559494) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 7453367392674450538516) (lf 3187075) (lf 3187075))) (node (node (lf 85837127537679366701088780) (lf 100065222246428) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1053962173196812426) (lf 1080959575597416494) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211051) (lf 8117197971152999383048) (lf 7584211051) (lf 7584211051)) (node (lf 3350935) (lf 8560172045895129923620) (lf 3350935) (lf 3350935))) (node (node (lf 12416508069) (lf 136349106503764) (lf 12416508069) (lf 12416508069)) (node (lf 51132995510293) (lf 1135024762163740756) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028069) (lf 738667307924226060) (lf 139104933028069) (lf 139104933028069)) (node (lf 3342697) (lf 107764488110128) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 134152767569968) (lf 90119)) (node (lf 15637733513) (lf 1117010364996714582) (lf 15637733513) (lf 15637733513)) (node (lf 1761367) (lf 1117015860944044116) (lf 1761367) (lf 1761367)) (node (lf 138554908754148) (lf 8560027917512914272268) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10268844169) (lf 107212584615960) (lf 7748542345840383574084) (lf 10268844169)) (node (lf 1089973376620322978) (lf 9150666008041444212760) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778331) (lf 101165002645524) (lf 778331) (lf 778331)) (node (lf 16980599029) (lf 9003001976861882023948) (lf 16980599029) (lf 16980599029))) (node (node (lf 1677893637) (lf 927848738507571264) (lf 1677893637) (lf 1677893637)) (node (lf 1564847) (lf 864793387331960876) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 909834883244310596) (lf 16040927463) (lf 16040927463)) (node (lf 3449251) (lf 9002893894868871446548) (lf 3449251) (lf 3449251))) (node (node (lf 270363) (lf 117657408552988) (lf 270363) (lf 270363)) (node (lf 6241738821) (lf 9150566940944269787182) (lf 6241738821) (lf 6241738821)) (node (lf 16175194347) (lf 6567707497755597504520) (lf 16175194347) (lf 16175194347)) (node (lf 3506497) (lf 9002902910864219226148) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3441021) (lf 127550328799280) (lf 1597587)) (node (lf 102816082649227) (lf 1116976278524887064) (lf 102816082649227) (lf 102816082649227)) (node (lf 1843353) (lf 9298276037806919712880) (lf 1843353) (lf 1843353)) (node (lf 2039929) (lf 101164465389580) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 1134996726496591896) (lf 8707908145663846449220) (lf 1155085)) (node (lf 11437512784544503578646) (lf 864786790262095900) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 843877) (lf 1098983322371915796) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 7231871355800711905300) (lf 1056887) (lf 1056887))) (node (node (lf 10268893331) (lf 981897981551394894) (lf 10268893331) (lf 10268893331)) (node (lf 1728707) (lf 1135020364117164076) (lf 1728707) (lf 1728707)) (node (lf 16175145191) (lf 1004423676470984774) (lf 16175145191) (lf 16175145191)) (node (lf 3408159) (lf 8560235087493820203028) (lf 3408159) (lf 3408159))) (node (node (lf 1269903) (lf 136349106503724) (lf 1269903) (lf 1269903)) (node (lf 12249124504285802479628) (lf 1080963973643927606) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 70926084186161) (lf 9002749773083725561864) (lf 70926084186161) (lf 70926084186161)) (node (lf 3391821) (lf 101166210220070) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 9664225324) (lf 9002902918560800620594) (lf 13221568645)) (node (lf 59926403915789) (lf 7600842268271616311320) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956933029675162) (lf 882780300131205128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 101164465651724) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892706443) (lf 113260637044780) (lf 8707854105766852788298) (lf 13892706443)) (node (lf 16711622839) (lf 1008919572671741980) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 122607895887910) (lf 1990851) (lf 1990851)) (node (lf 2056415) (lf 882786895388868628) (lf 2056415) (lf 2056415))) (node (node (lf 1261025489527685128) (lf 1080981571400237142) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 13893165191) (lf 1135030259721961516) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 1098989367538212938) (lf 16040960235) (lf 16040960235)) (node (lf 3440941) (lf 765702101975515172) (lf 3440941) (lf 3440941))) (node (node (lf 15100813465) (lf 963870385479794742) (lf 15100813465) (lf 15100813465)) (node (lf 7583965263) (lf 1080969471202066496) (lf 7583965263) (lf 7583965263)) (node (lf 140753663525096) (lf 9002902895471056437256) (lf 140753663525096) (lf 140753663525096)) (node (lf 3391829) (lf 9003074048749571244070) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355835527) (lf 117660831580246) (lf 1062958376059502662) (lf 13355835527)) (node (lf 1071961176664227982) (lf 9298023787849274884120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8389402717) (lf 1004413776973873164) (lf 8389402717) (lf 8389402717)) (node (lf 16980599003) (lf 9002902897670079692812) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570453523) (lf 1008913530592428078) (lf 9003074078436385194076) (lf 5570453523)) (node (lf 138001260109995) (lf 819750793317302316) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241477) (lf 122610311200816) (lf 15638241477) (lf 15638241477)) (node (lf 17249050873) (lf 9002812830075578630164) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959660571) (lf 819738704729260056) (lf 3959660571) (lf 3959660571)) (node (lf 7181295691) (lf 8265006131814288850990) (lf 7181295691) (lf 7181295691)) (node (lf 68726792429613) (lf 1098999263142862940) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359031) (lf 8560090981101837107236) (lf 3359031) (lf 3359031))) (node (node (lf 125355399856260) (lf 1116998270368809024) (lf 125355399856260) (lf 125355399856260)) (node (lf 981902380672499858) (lf 1080977167783460942) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306159701) (lf 6567707499954620760076) (lf 66528306159701) (lf 66528306159701)) (node (lf 3490145) (lf 8117477213021594533930) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 945863679390810160) (lf 1138821)) (node (lf 15637880969) (lf 1080987065535823968) (lf 15637880969) (lf 15637880969)) (node (lf 16577650899) (lf 8265123247394833252438) (lf 16577650899) (lf 16577650899)) (node (lf 8121147447) (lf 7231871351402665394188) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885787659) (lf 83568521142296) (lf 9002920942854914785348) (lf 2885787659)) (node (lf 3422855189) (lf 102258474057756) (lf 3422855189) (lf 3422855189)) (node (lf 1827035) (lf 1004411578487455764) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 6272631656766815633428) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83572884127876) (lf 981891934036115520) (lf 83572884127876) (lf 83572884127876)) (node (lf 11806492703664705503264) (lf 927847081589604396) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040911015) (lf 990899676537126980) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 9002902902068126203924) (lf 3293449) (lf 3293449))) (node (node (lf 221207) (lf 136349106503708) (lf 221207) (lf 221207)) (node (lf 6241738765) (lf 9298167915131978907694) (lf 6241738765) (lf 6241738765)) (node (lf 16040943823) (lf 666607517010395144) (lf 16040943823) (lf 16040943823)) (node (lf 3195205) (lf 945846087204864036) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1062964968028782640) (lf 1409359877)) (node (lf 1053937981793255562) (lf 864774695634173976) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133398278219) (lf 122606687084582) (lf 51133398278219) (lf 51133398278219)) (node (lf 1693423836756623476) (lf 76971183046668) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 79174300680324) (lf 107214866432028) (lf 1044943972181082182) (lf 79174300680324)) (node (lf 135802102669479) (lf 1008901980485435420) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892581) (lf 90166329212964) (lf 1892581) (lf 1892581)) (node (lf 1007727) (lf 9002758786880050085908) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 1117005970372755534) (lf 12282159251) (lf 12282159251)) (node (lf 11953940565910645915652) (lf 131948912214060) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145189) (lf 1062972120894373958) (lf 16175145189) (lf 16175145189)) (node (lf 3178789) (lf 8707908119275567382548) (lf 3178789) (lf 3178789))) (node (node (lf 1564815) (lf 864786795630952494) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465358) (lf 1080966172667183162) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454063665) (lf 8707628889501600137224) (lf 62129454063665) (lf 62129454063665)) (node (lf 3457359) (lf 1098969576328527910) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074183301) (lf 100066498052150) (lf 1098976173398556722) (lf 11074183301)) (node (lf 11068532859376786243596) (lf 9150368770466037219352) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53332555817045) (lf 1044909887320743944) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018089) (lf 1098979473544347660) (lf 17249018089) (lf 17249018089))) (node (node (lf 7600842263877932630150) (lf 119859854393388) (lf 990907372917112912) (lf 7600842263877932630150)) (node (lf 16711622809) (lf 131948912214044) (lf 16711622809) (lf 16711622809)) (node (lf 7315726437) (lf 1004418176765280294) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 990873288056373268) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893321) (lf 1080983770423492698) (lf 10268893321) (lf 10268893321)) (node (lf 1630405) (lf 7084369475098456277038) (lf 1630405) (lf 1630405)) (node (lf 16040943819) (lf 129757338239056) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 101166076002340) (lf 3457327) (lf 3457327))) (node (node (lf 1008911880453030032) (lf 1135007171320184886) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1728595) (lf 8855401031261475225664) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 1044909887320621064) (lf 7852679219) (lf 7852679219)) (node (lf 3490135) (lf 891806189405732906) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 123158389719136) (lf 120958627840080) (lf 1122313)) (node (lf 62126769446959) (lf 8855364980474223640600) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820701) (lf 1004423672578670604) (lf 6241820701) (lf 6241820701)) (node (lf 16846250203) (lf 8560199054298754662412) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161191059) (lf 927848737836482614) (lf 14161191059) (lf 14161191059)) (node (lf 16913006778) (lf 1008901980485435436) (lf 16913006778) (lf 16913006778)) (node (lf 15906676901) (lf 882803389875388466) (lf 15906676901) (lf 15906676901)) (node (lf 17249018097) (lf 101165002522644) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 83572548075544) (lf 14698111123) (lf 14698111123)) (node (lf 58829979607051) (lf 927837186387722286) (lf 58829979607051) (lf 58829979607051)) (node (lf 1135039063399416036) (lf 1099005860212703327) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522871) (lf 101166076264484) (lf 3522871) (lf 3522871))) (node (node (lf 10847144912192639614982) (lf 1080977169931173966) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132995625029) (lf 9298122896727891165262) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 666609716033650700) (lf 8389599349) (lf 8389599349)) (node (lf 3195235) (lf 9003074050948594499626) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1098986069003108400) (lf 1138823)) (node (lf 1044936279761125512) (lf 1135039057157390448) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 135804116164807) (lf 9298167937122211463254) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 765688905688498188) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476770955) (lf 963859940656201752) (lf 1062957271447371844) (lf 11476770955)) (node (lf 169328146415636) (lf 117653515894812) (lf 169328146415636) (lf 169328146415636)) (node (lf 12987084341976450695248) (lf 945837291984273428) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050861) (lf 7305649324896429572116) (lf 17249050861) (lf 17249050861))) (node (node (lf 10000416900) (lf 1080971125838446656) (lf 10000416900) (lf 10000416900)) (node (lf 1153027620231119008) (lf 1008911876090232876) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 1062957271447494724) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 8707773011286746021908) (lf 3424537) (lf 3424537))) (node (node (lf 778263) (lf 102264245534764) (lf 778263) (lf 778263)) (node (lf 5436383245) (lf 7600923349557583544374) (lf 5436383245) (lf 5436383245)) (node (lf 16040714415) (lf 6272631650169745866760) (lf 16040714415) (lf 16040714415)) (node (lf 3162439) (lf 1098968476817162276) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 1062977062656868400) (lf 2483134469)) (node (lf 26941055131661) (lf 981868287690637336) (lf 26941055131661) (lf 26941055131661)) (node (lf 104576584825608357357895706) (lf 120959097626716) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554793) (lf 1098955282677366796) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301723147) (lf 117660831105052) (lf 9003074066341757288518) (lf 5301723147)) (node (lf 9076653869361651925158) (lf 100061195714588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876131) (lf 909817291058266148) (lf 1876131) (lf 1876131)) (node (lf 115457138689183988937637950) (lf 7231889370199221420052) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429905047) (lf 123156241842260) (lf 14429905047) (lf 14429905047)) (node (lf 56630687948871) (lf 1080981565829988396) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081641) (lf 945866978798223434) (lf 16712081641) (lf 16712081641)) (node (lf 3326245) (lf 6567788577942053109796) (lf 3326245) (lf 3326245))) (node (node (lf 2214830105) (lf 981880385942798382) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717199) (lf 7896134310629814681664) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991730552880) (lf 74772159791112) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3211601) (lf 8707745999584586399782) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1006706695) (lf 105564056191040) (lf 9003056040948131495986) (lf 1006706695)) (node (lf 91277957943849737030778894) (lf 8855256894083166552088) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241869909) (lf 1004384090159480844) (lf 6241869909) (lf 6241869909)) (node (lf 9445854497302812360888) (lf 7748515293456293724172) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 720655664502898824) (lf 131954482479148) (lf 1044956066809086032) (lf 720655664502898824)) (node (lf 11584834533905444192282) (lf 1008923970718318620) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7852630117) (lf 882798991828877354) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 828760197903564820) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715094446217) (lf 1117015865977405536) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630345) (lf 9150404811357684154414) (lf 1630345) (lf 1630345)) (node (lf 15772246187) (lf 1044957723190165586) (lf 15772246187) (lf 15772246187)) (node (lf 3244337) (lf 990882084149395492) (lf 3244337) (lf 3244337))) (node (node (lf 352291) (lf 1080966174814896186) (lf 352291) (lf 352291)) (node (lf 102157552558725185994768402) (lf 9150593972437638709312) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662515) (lf 9003001974662858768392) (lf 16443662515) (lf 16443662515)) (node (lf 3473755) (lf 1098971775351783466) (lf 3473755) (lf 3473755)))) (node (node (node (lf 145137145552900) (lf 131954482741360) (lf 1098993770148298834) (lf 145137145552900)) (node (lf 1369155862660497452) (lf 1116976278525345816) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 139103322218715) (lf 1062972117002059788) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019293) (lf 990868890010124300) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161240211) (lf 1135014320695902262) (lf 14161240211) (lf 14161240211)) (node (lf 2064576) (lf 864791188308672556) (lf 2064576) (lf 2064576)) (node (lf 9003074085041038983332) (lf 1044957721042681906) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17248952513) (lf 1062950677062189076) (lf 17248952513) (lf 17248952513))) (node (node (lf 981886983751221386) (lf 1134990678645768216) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1053962173398212802) (lf 963865983540953134) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554371817700) (lf 6051162634893771505672) (lf 138554371817700) (lf 138554371817700)) (node (lf 3473723) (lf 882795692287361060) (lf 3473723) (lf 3473723))) (node (node (lf 12282290311) (lf 119856431841364) (lf 12282290311) (lf 12282290311)) (node (lf 46734814781461) (lf 1008923970718318676) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564565) (lf 8707529812508821061644) (lf 7852564565) (lf 7852564565)) (node (lf 3211625) (lf 1044932977064558640) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 990902974870536240) (lf 1204363)) (node (lf 32438747504683) (lf 864774695634042904) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101255833) (lf 9150666044325327929434) (lf 15101255833) (lf 15101255833)) (node (lf 16577781975) (lf 765688907835981836) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476885643) (lf 1008913529116033048) (lf 9002956971651933814852) (lf 11476885643)) (node (lf 169332575600660) (lf 136347495268380) (lf 169332575600660) (lf 169332575600660)) (node (lf 12987084341976450596896) (lf 1044916484390510612) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16980549853) (lf 8560027921910960783380) (lf 16980549853) (lf 16980549853))) (node (node (lf 3691192343) (lf 1116999922857476160) (lf 3691192343) (lf 3691192343)) (node (lf 680003) (lf 113255335444524) (lf 680003) (lf 680003)) (node (lf 1621357445551800420) (lf 1004413780866187334) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440925) (lf 1044916484390387732) (lf 3440925) (lf 3440925))) (node (node (lf 1319055) (lf 117657408553004) (lf 1319055) (lf 1319055)) (node (lf 7315628101) (lf 9150449851752004452406) (lf 7315628101) (lf 7315628101)) (node (lf 62129856716849) (lf 7453223270889304653832) (lf 62129856716849) (lf 62129856716849)) (node (lf 3293511) (lf 8707908128071660404772) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 10939924508) (lf 882803388868755506) (lf 4630814725)) (node (lf 59926403964941) (lf 1134990677302935576) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003542139035) (lf 1004384089891045384) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775456441) (lf 8707664920497642422284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956871) (lf 138551552344092) (lf 1062960569982255178) (lf 9731956871)) (node (lf 12953526455) (lf 1008911876090232860) (lf 12953526455) (lf 12953526455)) (node (lf 1892515) (lf 1044925280483532836) (lf 1892515) (lf 1892515)) (node (lf 2105567) (lf 8707628896098669903892) (lf 2105567) (lf 2105567))) (node (node (lf 18143619751945) (lf 138551552344148) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027736546106338197510) (lf 1117012562409111596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 1044946171204460618) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 6567806592340562624548) (lf 3326247) (lf 3326247))) (node (node (lf 6509830169) (lf 1135002773273673774) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998050958) (lf 9298086860234290741312) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011731837160) (lf 9002812823478508863496) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3342673) (lf 1098969576328790054) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4765048839) (lf 113262785069134) (lf 945863686236028996) (lf 4765048839)) (node (lf 131403384938639) (lf 864774696976515096) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718605853) (lf 882782499154460684) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255266875) (lf 9002893890470824935436) (lf 8255266875) (lf 8255266875))) (node (node (lf 87970662154376) (lf 878307492130979886) (lf 1099005860212703312) (lf 87970662154376)) (node (lf 12550824091) (lf 1080987063388209180) (lf 12550824091) (lf 12550824091)) (node (lf 7852564517) (lf 14966784048) (lf 7852564517) (lf 7852564517)) (node (lf 8658034753) (lf 7748434233061047418900) (lf 8658034753) (lf 8658034753))) (node (node (lf 12416458905) (lf 1135043458626453624) (lf 12416458905) (lf 12416458905)) (node (lf 1908873) (lf 7600923345159537033262) (lf 1908873) (lf 1908873)) (node (lf 7315742765) (lf 1044956066809110620) (lf 7315742765) (lf 7315742765)) (node (lf 3391797) (lf 828760198977306660) (lf 3391797) (lf 3391797))) (node (node (lf 1466531) (lf 963875883037933632) (lf 1466531) (lf 1466531)) (node (lf 133605361377491) (lf 9298276011418640646208) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 6051198665889813790732) (lf 16846315699) (lf 16846315699)) (node (lf 3375457) (lf 1098979475557613610) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9731907717) (lf 136352529252472) (lf 1099008063799459948) (lf 9731907717)) (node (lf 7717969971) (lf 9150548914451132366872) (lf 7717969971) (lf 7717969971)) (node (lf 16913244378) (lf 1004392886789505044) (lf 16913244378) (lf 16913244378)) (node (lf 14020102025499227619420) (lf 8117513225325939146764) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1677893651) (lf 1008913531397734458) (lf 1677893651) (lf 1677893651)) (node (lf 516143) (lf 1008906378532012076) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 122610311954524) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 882786896194338836) (lf 3219847) (lf 3219847))) (node (node (lf 10478164982626875818004) (lf 102264245534748) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5436432453) (lf 1116988373153251374) (lf 5436432453) (lf 5436432453)) (node (lf 7584211047) (lf 8559919828922833928200) (lf 7584211047) (lf 7584211047)) (node (lf 3375425) (lf 8707745998485074772004) (lf 3375425) (lf 3375425))) (node (node (lf 11208532105) (lf 138548129792084) (lf 11208532105) (lf 11208532105)) (node (lf 64327672045589) (lf 1008926169741606996) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 828752500785184780) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3285391) (lf 12348686384) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p33359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ae18d912aa2270c1c889473f89ea1cfa131c30704c509a618382688787124c1e1422b83ba08aa117c1dd045d08b60ee822ca3bf0c948774443891e110a8eec32106650de6192837886ef0c941bb460983be18221dec49307790eee24983ba8783124c1e042b7860a0ada15dc30505750af618282bc87cb0c9c1f242e986060ba20fdc1db03f508c60ee8230850b077c142428983be0a221f6c32707d90f9e19383e68833124420c42b5860a0ad215cc30505710a360ef828c850f077c143428b83be0a2a119c1dd04650d36191834c86f70c941bd437d864a0df21f5c32707d5112e247844a888f123c2234445891e1112224c48f0891129624684a4a3930c8c8e451a1864e46828cbc1dd232d44c60ef9130a2330c1488c51db80a21f128ecc58d0b89475e0a191d58fc61c5e40b87168e4f1c9c0cc51d3807a0cba3e7c7e90f9d1dae40b876aa3a316342df4fc183860372755ceab1f81473e2768332a39b15ac2b684caa39705cc08c51c980da14541a651c781920314014432f86320cba8e1c4850dca126a7dac6e508ca04148db915f23850fa619383e89d57471c75584011f69471e1fc83f51d4d471618380c12225470e0dc816702fd47061fc909a886b1b74244843507a21f4c3ea8831104a1f7c3e5849b031210228dfc6dd08ca46dc8d6c1bb0fd605fc392c78b0e493e660e091ac886b05ac33083d108693de67cc8f791d2a0fcc7bd449f890a127a8dec5890b0e132a8ddc30502560ad28dcc7e3102b205c40a51b7890a06ec232849aa36b0e241d18e72a3673cb485283f721c946c635d86c30d450fa62f083e89f833abc7e083f71f7140c680b8ed507ee40c21f4c0f907d146be3749135233e132a8d6c4850dca126c89d830ea3570c942ab84caa353066c0d28162a34f014c19951a581de0faa8d1c491091a10b28d0c48f09220f928cfc5130a1e1b3a8cec32701de0fa27cccf991d360fbc74e4f9987fa0fdc7cc51358dd244d28cdc32707d146663fd870f8fba1c3a733ce671ce60eb473e5083a106423c1d69098a32f155c0518230a32b1b4c2f7867e84cf0c1c13341e783b213cc0f3519389a614828c8c1d7011e08828c5c5950b22132a112c1d7011e089218bc6f9062d46268c4918b1cb20e24742518ba312462c1c38e5ca31f134c197518d83b207f415c81faa3170e348c4ce711cda0e7c729518787360e5c1c29088a30b013c08751838606174c2eb82e8a3030e3c1c590a2a2ff075c0488224a2f707648bd47938fba1e4a8bec4f30c0145ee02581e6a2f313ac34e8600a2ef1a7c3015175821a05fa8b9c4e30a164572401c823104a200a8b8c0c101b545be2c185630b6945b636c830ca2d7457437386cea2d30c8c2498491069919460e591588c7f18fc32886cea2cf024411140df8aca15845a340d981be067c06c44d789ae137c26d90aa89af3dfc26b8f808e131c2484b84dd21c11c2626b84d921311c1e24287c90f9a1c2438387df0f5a12740c583b0a2cb03e41f642a785fa0a9a386c70d0f1d0c4617c831080cf0c8c03380cd0699458e04c83788e9720c43a55161890a12740be915f8fc21c76412871ca2bb199433184caa2b707248acc0c101b902d62a78598816302c400780b4a2af02641bd5155a0520e2480e515386021bcc1618316a2a3453c84b91452109453e8a7838b071239ea8a7d0bf074639a28a6c55306f60ddc010866b0995452e1808316a2930c8c0e480dd00ce030c1a6514782d210da8a2c391071239521dfc493019a0efa8a1c09906f945068a09097074239ea8a0c39f074a395289fce7721b20e8c849513d89c6152c2b9513b8f0e1f9e3f487e6a273072406e431183820c4289bc66102d60b6289ac5870d9d44ce0e68316a263178407c8288a25f03040e480d4a25b174426586150c0944ae282805f068144a60f1912780e24496398870d903e1c32891c6690d9d44863e488310e25447e3508574a23b08d40f1511b85c606ca069c0d3015544663118137057116ee2dd85b90d9d190e2ef8673051518de31b86430d9d445e38c87e9103144560cf819d04ce1b2415d51138b1a099a888c2fd023e183c15486330ece20c440841198cce111a089c1190022044a327c097015518f631e864f0d9d443e192910e8b8f44340d9814b021d17062e086bd0b8d443e2ab80a306f5443607580e903650efe2cb83be84cb0c1c13250f783be43da885c493077d1cfe27484f321511c16382873e8f3f1f743cf47a3903a1e8a3cbc4f50af11bf637e8796a20f1e5c40e87f48f8b0c848834741903a1d02380c7010f89001600280010fef13fc19f46ff8dfe1fda3ccc6ff0f31442627484f509de429a883c4f1066509861838260a20b1b6c317510382b6043a39cc81d0e7115e60ec81e6826b04c409a80288aeb15e42588574a20304cc0978028a1ff04a409380289fab170c27185c4861f0be4187460981da0a2203cc07900fe00a2301c6090966180a70bce231c2e091c7ea4e238486090411a8e229e7b37f47ad823f1e7943f67d18f5d048a382a87dc247048638da87cc5af0b5241ea87bc0ed0bae0a2287ac2ab05a1078e0e981e2a1e7076c25d828303f51b0636086bf21e3019403481b2a1df013419950ed8092045a6bbcd7721da00b40188ddea1db35dc6c280371ae935de0178035007635da875c1c10619) (ReplayFast.packedGroup 6 0x25c06d46a9843e092c3a187490e961e1412a86a9061d4b9e1e28bf2a5cb28441e58a14a5c7175c30252e182d211648ba52df808202aa966d2cd02de0a1296ec05b03dd4af62cb92bca5b709840d682bca59b44c49668286a5b3155411852d7820606dc0bf52d5828e4b4e38c876ca5a320b40c252cf852236ea966c5df088d190e361864305714b2e3d787e4a59309ec15e513784fa44da963c463037e4b168f092c3a2ce19fa8b6c6d722d94b068e38266a57f0c9c1928444a57b033413352bb8c220a9a95cc3bf232e45ca8f2d1e502f51ece39487b2a56f1be425252b58d721af422492b3834e442a955c2bf22961aec35e92aa8e071c5c38152b182b6044a957c7250cfd4ab60d38448a55307c413182610d924aa2955c1f104ce4aa60d682baa2e703348b952a780de07a428b8218a54b022406e472782421c9a951c35f0b894a86051822ea39f01348e7529fa2ce478294ec1a701b94a6e38b8783061d4a661a383bca3ef07048fb5155a2aa403294bc4b10982181294ac045252713bc2bc52918f9a1f8a947c34707814a36082817ca5171f543f05289861e0604943c7230f0d4926924832ea50b1bd491c528380de0d82940c53b0b16497a93fc7c90fbe127a158c2b1051149f63ea87aaa4f7127c8ea8148a4f338c471483871c5949de30d86cea4eb0d94939c585075d49c62ed86cea4df161412a526d809e15e2935c52124d31bfc3985267a4ce0e841c7900aa4cf40441c5901ea4cb11ac36b849ca4c715341164e1f8482387a930c1c10dca127a92fc6f70b8949764068780a4b707c415d81ad2225496610f82daa4af1be491b5255893e47540a3525380de49460f48214a49f09841338591046149360b3924b83021c743f08498a4931cdc3ca5247810a070c9169245835a058a921c66106ca10da920c30d235e051a91fc0bb076148f6339844aa477163491cc53b0b8948de0e282c9229548d60449218a46702248ad523189021122917c125081548b604281c301a948ae09582b8a453380c70f82351c5d489e0088288a44b012405652218b0609bc910522381121942910d20723d616d2906c5610daa11cc0b4865b06ca1a049068436905b1c7c38b81428e4f1c7439347258e4a20b290fc53b227d487604480d8a43714ec2e052198186037290bc2471c3d48560438fc0a42708bc174435986b20372908c6d708ce15a48b6d16d0939035e0d380d6a41f0d5c06e520d8efa20aa404c8090b69463e32e88310b06087c400874b0ee2463c12a520b82ea19cc2245209820a05fa903c1b9240547fe8ff92058f0e1f9c24f52038dc60c3a900c0c104c947fe372830ea3fb457c0c051fb82d206028fcc0c1230147de372830f23eb44ec24e51f382ce06028f8d011072e38c28f7c099016547b61ca8e28a3d71e2440551e9839612928f3c0a90aca093a8f2c71d0e292026404849ea35f1c643c3518f83220b6a404c7e7101146062c68264a2e7165c132516f8e021e42401c8030d0145b63409167901a1f8218bc301062d45868028ffd0746389a8a6c7ef0fbd1cae1a683608017002c3955147838a452a8a2c58b0781450632d8816a27f162c2e251358dae11ac8f0513387ea3b1a894c64f01560314130511d8b1a098a88ac2db0ef71dec3f550eb81f21784145483783b646ba21ac60d086920d60dd9160906700c4894449b8dba126a418c6d522dd20be8a0913e904b0e448c048238066463a332c66522690cce1928332903f076c8b942f985f245b240ec54522cd205e2439146901f068488a48078dea44ca3fbc31b0fed1fa61c191448fbb0c948a647d989aa447212ac2ff04a9088e0eb822286e30c741b8449d890a127219dc31b06750d0618d834085530bf415441ef83aa07ba0f6c1d503d90a9617e82a485470bf4151425785fe095a110c1d704411e2e17c90ea861b0be4186430b85f20c2a1ecc31f07b10cf618d833c867f0c6c19f43d5863e0f521eec31f07b90f5e18f83d6886f121c21b43af89160eba394c78b0e511e263c587888ef71e2c3bd476f8f161dba3b2c78b0ec906663f481988e471fa439147b18fd21ec23bec7e90fb11c663f487188eb71df43ad47378efa1cda388c77d0e21002e3ee800a8f7b1f743de4805900e20123d7c8070f5d1d3e403874e8e93201c3a44761902e1d823e6c8170f99203641288228fab20943ea47c7904a1f1a3d3c8250f4d1dce41287728ebf20943af4745904a1d123f7c8310fdd1f4e41887d28f9320c43e447a990621ea23b8c8310ee11d9e41887668fff1ffc40647db8ffe1f6a3dcc80f0f711d5e40787568f6f207c3db4755903e1d523f6c81d0fd91bee40e86fa8f8320743e046b790661ada3f9c8370d6d1fc641a86b68fdf20bc35b44ad8fde12b23f6c7ed09591cb63f984ac8e571fc425641998e560662394c72d03311c0e394819880171c0c00546fb8df6002a8f1c05123b90b5e17d82d685b30bec16c42db85f60b6a204c4890811102e244840a8763122c1d843db863e0f6a8f0c4850935125e24284968933121424c51cf8642473a8e5c48f2395470e0e091c28233123c08c4317839a0c5a877c32121dd469e19091a6a35707748d551a5864e4692188c6e5062145fe2a2917ea2e307248b85163864a458a8b2c5e122c9450e19291428c87077c321513785f644da8abc32522ad)) (q (ReplayFast.packedGroup 6 0xe3c64e4d6d89d61a749f84d6189e6355e02285789a9b123c2499162867f017c282833e9a8346e43194d2ba3ae478267bc06322d131ce259939093ef35346398d41070627da5f1c4af275927de248848f13ee355c19391652802468467b49f79ada27dc9fc8d6093ef2f8c6b88c731a8210bc1f889f697c735b46508be31ac13286246848f28092f8e6398d41085e27dc1f983ef282232824fbcc731a8206c40d1848f09262f8c6a683ad1a56483c4fb4d1589da478a639c48f092634548b18c72a84b005c8c64d159a2a4ff46b64d158746508c68a4cf799ee32841498d70a847123c249837906ee003c25891dc94df0f2c53740b7816e02e437d5421902a18caa0fc4f322f55076248848f18c5506e16e82eca8330af41685417a6c21a8aa0ac051022949be05d926ea827123c246847aa823476c68a53298cc24ca489b540f8dc60c2aa06c0970a9a15d41758230a4bb497433f540b805a0904a04d12500ed501e12981ec87db03bc1f654058d3611e2a00c491091e5002a01c0ed230946862ea91a0a80303bc1f34c63864e459262dcc632392316a9ffc4ef24d94ff6247849327f7152c1bb53f9891a123c3508478a4f31b5c3415267a4ce49e29fbc4670c5e46e48f042cd838a0b348a5512383b607641094ddb890a118c2f6849b1b9346e43174dc78dd2448a6cfc2c50575366e079919a81af066c06b4d9180be07b26c3cd8705220a4c6c24d879b0e0a546cd4d8d8a9a368a61dc04700a2367c6ca804700a230ec6c9804700a20e746c74c3b80a6011c0288d85002230ec028804706624f146c8839b1b1d30fe1ad821a987713042a4854b0a8e36341c78d9118760f3c22581751b8d30ee3508c3f18760a446c38d8905120ab42ba8ddb0d9d371e14582911b0d368e16e82309b3f371c6e48053008e0a541988da327ea367c1c28da0a7eb152c9e24da3808e014c14a8da3073636829f9c66708854fc62a68576a7df15342b94dc9808e371c1988dc89baf187c2654dc99ba6375c6e9854b070a37226ebc39b278a375a9f6c54b06f5371e1ad804700a6371c14a8da5073a36826edc6990dea11e26e3c04700a600ac6ee8ddb1b4e091c6e9834f1b8e4ef626793bd24d2078a9f5c15f02a206ca9f4c50100b607b29f3c4ff00ba0cfa112c543047e0892290c4ff0a414f961558288a61f188c98753e383da09dc39dc7570e754f86024811727bf007c05953dd8dbe4f6e18693cf0c5d0bce181830105e54f663269176a51306e494453d789d6181a9eac54b0aed4f4e3268604a7a3193430153cf8f12206a9e6c789061d4e6e258939aa7971ce40f653c980224f1e00f80aca78b1a842bb53c380b61c329e0c24703c54efe02e8070a77b13fc2d1851ea77713fc9db53b980e2466428f53b78b5e147a9dac4ff0a3d4ece2ea919aa49300fc92481e28e1b00cc197870d00e14ec6257917aa75f00342bc53ad897215da9c3c303060a0c1c116938704554e76275939ca75713042b753a982424c1c9d3d11702854e962a59156a74713ac34d85fea74310e41f2539f8d3a180a9cec56f27371304300519d8baa46729a8c30306024d429ccc55b0fd94e5e1818305060e4e561438285097600640fd53938b4a147a9c8c01123b94e3e380879ca24b44940f1538d941e0f144f7538b860a0c1c9c4c51500da07ea9c3c4b9270b005c0fd53838a96450a9c0c01701594dfe02491eea50f4a1c0bf537d89fe0cea9bdc43922850bce35082f2a6f31004197537789e243ba9bac76d26e71c640a153718baa17fa9b7c54b0add4db627390eea6d70c0c183935aa6d30c0c1839262a6cf175c143536589de45ea9b1c30306020bb29b0c04f03cd4d7e32682d0a6bb1394302535b812e08aa1a0c4ff00ba0d028c9c4ff23254d66206919ca6af03bc08a535589e24d4e02391dca6a31a74177534f85f619743f7534d8ece1dfa9a5c1dd03b6098a1f1c3e308314d2637b9236a68f0f441b2845721854d1637785390b7d49c62ef9270a687183c13e82a48d0319743405341a0ea0a547b7533f8dea47a2939c0bb24e54cf6306812108154b0e229865b0dae06ec9619264a677183409086dd037e050c38987190f9220642058633066a145c1b0533982ea19cc22352c58dae4b1299bc0bd017e00a295bc1cd256d4cd62288365078a42ea999c611024a0aa2998c1c926470b2c991532f88d60602996c1210c1a1022995c76b0ee94ca63b986b6a64f13841975325a2ce1a0a991c6f322951dbe24f931f0ede1faa98ac0970165037e98a80df16854c860dd816908aa47f68fe91e0a22b059c0dd92650cba445298fc11f263b183c1544e339c66091c1228f589c6738cc1218e06a6374c6c71382431bfd4c6e12382451e9d4c6672682411ee14c5e7cf903704823a2298ac0df0ad23092989c76b05454c462b18682a61f04dc20c530da3aa127a985c65b22d94c260df8146a60f18343175305823e048457e5303823e4bea07bd189104a42241d190c681e703dc07981b2a60309147ce52ff88ce11a42308ad2a5fb2b8c0548b48a5f71b7492ac1bf24a94be6006801701654bde0de82f8a5eb0c1415f8806a5e728441e289f0a51f032c2c5928e856343cc15852f1878e2fc2973d2e718454bbe50a8a11079227c2976c597019a0f0295dc12525754bae04b92e98a9a08ba3a1c22f0136) (ReplayFast.packedGroup 6 0xbdaa08c5f5162150168558fc724ea3772a00c13703e20aea9fcc1f11a014f4e0848a949f1312c425786cd01ae035464c80c10b313dee30786329eeb3e247bd838d1ee93e261c4839f1f114f068dc849ea76f100438653ad818209822d8c7e5100a16c29d5cbdd0bde2f6a9c9d32f17b609ac5c8532f84e209b45b553218b5e3e5298bc25b0b314c461ca839d1c014c2e84b8dd124ea3ef2932c76724c94b2e545826f15214b1e2fa85f3169949fe85590cd07163a3293dc35d09ed49d6019805b27d232140385265902218ba921c017045d468612d822c9b3746846cd5221837e49ea354c26b0d51468e2a7837c895b00dc2564ddb8da6376a8c2c4cf2725114e229930a856301a41584e339c664c5a881c6d52621436e0dd932e9dbb1b5c9634edb8dc64882664c507199122660dd88988fa311543e84ebb806e4f026e3c3031b8d368e05d92749b3f05ac921449b890a126a418c26d1061356e36e91108a8708fc2a14cc78dee452a099c133198d348e0188d1e9a0304ac6cf43e38c360f8a411c1bb24c9207618c882283af075c40e48078602201a3c5c6e50f1533fe061914499fb066c0d380da99ef01348f74cf189ea45ea2a1c08f0a86088a676c43906f9338e886811699bf010c0ac811499ab141c28486ce99a7183c1534cd1842213a410c4ccf812e024c1324ccd893a4b2c1d84ccb8d921b142f191bc9993151c27184ca998f07dc15d4cc58a0207b2656ccad051e0a548274cad9e460a4476e4cab99560a441478f0e99573b6c14a9046994b329482b82951dc53296148828f1e61326624980c3036532560de8142982b076c191851522b9226622a91e0912f225c44c84ca95a312142448c14944f289c0848ad09927324c086810314bd324e50f81091579323e0df8a1088b30f4422c8f24991709f414d4c818b8a08542c481fa98e74d942e04c5b848608d479092eb1d75315e7c8829521b5312e2c784ca9887025c1184c358d7a1b1435142cd8de60b32617c1cb01b51f460b487288f2b06ec0bf472983760602314c2711345168636e930689fb31cc1f344fb8dba06fc93f932c89f3205431744ad848e4ef2255c2dd057110ce27591790d3a4eaa218c6dd26410f660078578863b13cc9e9413f8ffa1cdc68f413d89f2140427f813d1886322c67b8c94827b13fc2808517193212b466a813d191e06ac18e8c5b18ae056c024829126e6324a09ec4ff0a0212b466a8c35199200cc2538401065e1e5438880770a0213fc2568cd50526324ca0e8c4b186a332401984a708020cbc3c687c1095603fc1ed813f09fe140461a8cc9095a335420080ff190230bc09e848309fa12ac01984a7065e1e343e082931926507462583d908161f4439487cd0f1e1bfc27d8431086633343f893fd0c52334c2d08522992712442498c929903129c02b870c895b13fc2808c99095a32043268c35199200cc253848d092246842168c4b02760fdc19787950e2201da64cc4ff0a02322a61ac4ff0a02322c64c834f09fe14046528cd50c9a13c430285d719e20a3c61a4ca589fe140414a8c35986a315a650c64d0859326628b92b1063930d60fe8cca985f12442498c35239230ba64ac2031995324e67891c91989312e2488493199e47246914c438922124c62591c91885322e248849319fa47246634c5b8922124c62d4c858e721c2a641c049021d31fe26084b30aed318e04b8da298af12442498cac984303b488146c7812e08ba256c64d095919e638887a0895b056c8d1431d991e315c3638ca5063a473c645848f2706324c1c38ca119390c766558679091e323c62b86c7194a4e0c649831d13ee06ac63f84d503a6320464a8c21191613b463184ad0dfe320c63dc4d5276d318e3638ca50d961afc29f85c50ae53086247938306fe324a363cc8f18ae123c24986c707063252363d163192519e6248848f0b9a173c64c8c63190906aea0981aa8c1303b408b43ed8fea1bf489541ab8d8e1afc9d693f9282e4fe49d68c8f07da308433c86cb0d8e06c435f81ab22f607f413382f705ea12c42599237057e4614304801f242519e66378c770cf24d8463d4c218d7e068c8a582f697130a2417443eda7f24eb41f64b41828610be8d7830c87db1b2c35f85bf13ee0fb466f842f0b4a3402217ccff091a123c610845118490fb602781e703fa49b426684b1096613d410483ed085e35a46688d11189a354c02d83f50e1910be0d886cb04ce1234247849306ee338c5a0842f08a2037a217cd45085e356a5a0cb41184209b45c44ce399c60e3467653f9a75a323c247849318ae329464e9163071a324a9d6cc8f27fe4d9462b4c0d8be63032669c4910926140427f8cd29a33016c4194c8f991e4ff4647941328464eb46b283a11a314eb61d183a51a214dce076810ea2d300dc26a824103c535c627a91a69a670eb419f4d2f87a22cf2647d413191d347e26a81e299a734bc8e48cd2996b15341184cad8a0213fc65691c919690c7e18f83f51045323e68f8d7099031244249850109fe32048e48c8e9a3f45a41c7839b1a69333624884930a0213fc66691c91a3d1ece3d983ae9a0b4dcc3b14cc98922124c28084ff199247246824cd58922124c66a91c91a650fb6248848f07d945a669d93ad1a2a45a29d6c3911ac94e4666891c91a4d45a61c58d10a2cb15342b84d719926))) (q (q (ReplayFast.packedGroup 6 0x517e2d485a51f25515ea158085289f28bc1378a28a86f0174386542da85a2c6a9a6d31f269a0c32a16c26f15e5481638c87b10762062c0a14d9d839612c42578651286520760178d9c8e7f204440d87670f120aa40c4830c8b5b0b8c04f924e8b4f1af4274881d0b4e16b439f914b038a28ec54e810302263bd239fc4b1095e0c4c104944b134916b62d3881d09d213cc35e86c90b5a195c5a4944f20f916b62d385ad103a2c64279873f03fa08240f29205147612c425794371349508618694210f054816a2b89a4a14306f4902473f89d213d41638b010e7e0b3c51d473f837a1cfc5a1878b240a1e1c3f3839923851cfe08f81bd083a2cbc59b81090c22325438987150e2e1f243af878308120a7c17c83f107a20fd45a58b3d08ee42822d3c5a70b5a207427485a920e1169e2d6881d0e7e50b42d354398d9a1b2c144828705be03c40d9542d862608240f281fd285350e47c445a78592258c16582bf134e169ca14408d811a0deaa14d42d1032204c38c875f28520a7c2f994550286047c57d5455836e25e2a18c5f302124ea2a16c6330c6a183ca13c5f315f51cfe2d6881d041216a42748dcf0b5a20740f2820903fa1b2439f8627285a509ca18826f165212c42578599145250d60618fc0a86312c42579437145d509ea1684f30b5a20740fe820903ca169c2d484e928be09bc0de830d0f0e1c8c06c86c50d7a029ca1382f70d461134a2a8a8aa85b16b440e873f0b4e50c44cc8963285a070421389a2a86326640de942d861a1e0c40a94310c694b460818a909f8b193c130473f83ca08240fe85a70b5250b47e282cf0e7e28bc96881b914354b46902842514713f163648b1b04de2bcc594d42728691cfe10481fd09e60b1c96881bd061a48143c187170ed62ca439f81429653048408f8afd083a2bfa39fc1090e7e0a4c596841d15f64aec594473f89d213cc266873f27863f12a32c1cb15354b4657b811f25a23e240da81cb15222c5ca31c10328c3475c24f52d18d8a1af405382f715221a8c0db8103089a4b42a2fc13b1522040c0898f1ea85b269c16382cf2859516608481429b8304248eb4dab85d60a2a40ec5ad09d213cc27a86bd0d92169440e8657169236aca2c8a3b0b4a513c0458dc0a8b313d427985a509d21b2435e8657169236aca2c85a528831b7c0de830d0f061c5ca20545d8c1e18ba6d5c06f19a207a42d286bd1b5628ec91b8b1928ba513c832545d9476109c5a181c1072a48126d5c6bd1b56516658c94431349514e0a1818f02f536ae36f81bd061a1e0c3b0876b102a4c7c580944f053209ec9839119166d20762d685a509e613d426681fd04125164184831305960b245a48a3b28a63e2413c875b0ffa2074a278dab1fcb140428f481d8b4a0c2413c875b0ffa1d643c9944f0b4a12c42668fe5103a147c084850127c23abaa2cc5ad03ca08240fe85a5096212bca2c8a3b28a650de0e194371f11516e0e09204a8b316b42d284f304122c64a22945328af036458c8b490dbe06f418687870e461b1435e80a705ee1a8c2268a9d28ab040c0c254538b4a2692a20d4410291511616382cf160228ec08f842516861e2c3c18717288232527f2cfb90a02016c9f1825104a61b1c7f253b7884a2d0a2d6c4e90b5a41ec27481fd04123f0c6ec805b276e5114a298b48a88b13a427990e922121334a22545389d208246ec81fd1f86016c27990e928aa44229dbd3b70412515c7c481c309d208246ec81fd1f86016c27990e922121334a29545789d208246ec81fd1f86016c27990e922121334386840127c23cbaa2ac4cd059e514e386840102263cbaa28c6cd0d964436886810ea76f13a41048dd903fa3f0c02d84f321d2442426693b7059651429dbd0e913324edca28c9a7288b17cc38653b78dc60b1c167899512c6047c0de830d0f061c5c9db8c948b5b16b4a2284f309d21b2435e8657169241fca27c5f3165d51162d68209134a511406c4f899f1251360d680d4a88b16b44d284af041212c4a2283132897456ca195445814e16b44d284af09e608240fe84b10d8a1af43648b19288a2d2436f94190b32030c17b80dd0d4606d40e1844d061a2a7451d878702061c8c0c2541981824eb406e8c4305ba06740e19418a88b2c6427982090d8a1af4313944501860bdc06e86a3039611345a19449a386511e89d878aa40b1b94902878aa88b12c426684af0b32094413b875b0ffa148a8ccd19900e151060818a9c8b5b16b4a20543ba87602caa21c1c9229551062d79072a877007c04a8b888b5b08242d6943b01b20b2c2d784f3134e50c4870514d8cc24532a1fcaed151650f6081933aa87716b4058831303ca08240fe9439896212bca1bd427286748642cc53c7966617bc598530ba78e043a2d6c20903fa13cc27a930b0b5a0364a195435a75a030491680d505a20674a0d82bca86750ac1289405134e50c62f9899c8b5b082416382cf01b216b4a16c999132a258c08f81bd061a1e0c38b8143285304244ce530b841207f42d784f309ea1334a14942d261609bc58d85f3212e3ef49e18dd0a85b16bc8705429814e08240fe84f309ea1b1435e82c7059e50a417b86a3089a044ca16826f15ee28bc548811f020650be0db92d0a85b2a2c51481031b263c1493a8eaca857264c1378998a85307940fe80b1284f4c549d65417986a) (ReplayFast.packedGroup 6 0x1a8a838c0a70d8a1af42cb81f104b6097c17b91c90d46106c226948b05da41c406e81b503360ba413d9429175630148e38c22a0e32794a248a0e9e9343e483985a520e12f4e5ea8ac108622f4a6fdcdfb1e9101ae0358089220d52262b48452a48306f49204f8780be33127b1c2931d1d3a5e7c38e9705263d8a988c0950155441e035820900ca441c988806b0106080c89484b1095e16641ab9489018e02baa44c3bd28970264057531186ba365a964c0c5015d441e05c8b291f1b025c96f4d97a6223dfc1cb8e0896533e541228e0280d714d4594806b00ca365c10a4f8585ee17f41684d97896212bc36280d91b2e16647a2c6c7018603740e181c90336522427b834f2895365e25892c901b21b14060825b22b603746cb819b03861334a4484f7069e33dc7c2823907063d127c2cf9f1f1a3e141d693bb220e4f9a5ddcbd5078a2eeaa44c64d05da43d41744f8980d23e22a40c17505d13dd67ba8f8d1efe0e1c7ce5467878a516a9a6c04d01652ca60358b2900c93d267a482371c112ca629a8b2928ce1af41659237057e4d3410a54338be627ea9a6c1e9142a25cc4e589fb263e4c346d2c75f0ed1365e6d282391b2d37ee12282391bf5369e6c38da6a5933e5405c824504b61b1c7014b29a8ce1c1c2cb8535042a096c0f880b928be4e322d3c6df037a4d3205ccf9504723d1a035c5a72902169c06c81fd014e019405c806b1b3a13cc25884af0d8a1af43648b290b3251ac06180dd05ee06d40ce81c30d4650a496482d080d710ac2108d9d09d213cc27a84b1095e03641b080a7229207f4163948900d650caa44c6c50d7a06d417b86a3089a522ca448bc728923012a45ca6328922a12a44d4870212050c38a87170e3a1e0c0c28ac10f162b7a682d30d02123412a43c121023e2ea299dc5ef1b92127a8e3d30d0212047c68245a7817213a427a806506c20cd42d38425084e106c4b98a15140a27ec090860d261a102c3e787628b4f169c18984f509d20d8435e81fd03ca48dc15f82cb238e0d0c4b98a0f142a281499d9485820626328e3c4b5096612c425786cd0d9616642d6806b082a10340d991c7290e283c50a897313f6272c50b81bf2909521e1758113050e03ea606c5ef181952163078ddaa82f09146fc45a789ea13a427984af0e0e07f4a4285a70946505aa42ca0f13ca51242268c35142e118c4fd45ad834e16b4130548382ea0bd2a40c3130e7951ae5ea826b171550a622694491582324c0c2829722131d8438f4107837e041a383c9e504d626ea083c60f023e1b7408340b989d213cc27a8065096212bc36686cb0d7a09b40fe81e529021c1c1899237057e50a405c91090b3226f44b283610772338ca3589b2a21312bc2d3487d8aca02a41b28e7090f318bc3b2c7651035169e1b0841b00d502e613684e909e613d436286bd017226f44b289ab13721b6c2d3811f037e26fc351897b089a040c6954107893e1f8c07fc7170ed6205407f40b98b2e13a427984f5099a15ec1b08335017216bc2d492ef1bb243a47e191090be64f0a05cc0b912ea25bc2f990df0b4a438205cc107017101ae2cb86cd0d960d34033801700d5041e36d810713f2044ca354107837e127c3f187170ec21dac40a930d138a047c30780ff99a6050c149862e81732734508887910fa27c4647811f0dc2127c92a87e30fbe1c5c3d48143076203fc08380b9016e48be38580708e0f0194a4084e909e61c1c6ce842704e2279c4b5811328d62772383c065290207f4136827109d213cc27a84b1095e520c16287071652070ca1947078d8a1af42bd89af13ce27044f185970db6169c30789db13d20f24351844d06c20cd42118707245e277aa41c065290209b413884e909ea12c42579483165216649978a4516ce0d841a18b63954e50f45b15483935e279c4b589e30b2e1b6c0df89db0792127c3f18761261a2772a40c27109d20b2c1678c9328ff044ca3ed47f28f949ee4d7896b1382278c4ee8597023e1b840df810924f6276aa02c27d19a5169e2b185ef280a169a594c1e503fa1b24594547f8b5e16a4797547d9e42169478f546b821217cc79885a51e654c3608485f3053d49ee0a183c92619169e2b185ef21d101962d3946b00ca49eca3dc089134949ee29a821a80cb51ac2d386bd00ca01bc93d9237057e0b2c51d8b01169251e608f946d028e06dc54e546d8c1e1c4c38c876710320a9c13e8b0b05d62d2ca20c6d30bde18ba93dcb1924f62d24037944102c228ea93dc20f059e28eca36927aa8ef0d5c1de4065a8d60194189873d134951d636e81bf093d01a60fd800d00d251d29c0c00d2701511620d8b4280cb14d42d3946b096212bc3668215288a2d24a3982c5167a16640fd800d00d201944d281c3245a51d6a348c98967b0b14580821503d22c64362825b167a06e454e4b3d8c1e2c6436f830d0f061e1c3b58723054a4d0c13d8b0b05d205d454e8b3d25c22cbaa39c4b1095e1b1416890f503e216644d294718186036406e86c7033651be17482eca88b511458c546d8bca17f45a58b2f25ee04243c18761053d512e06c8cf707794c2e1e290a09e6f0a4c79b511b80924c2a39ec4b1095e512a035c06b249e446c130473b8e7a1e7c89541ed83da1cec139546b8a6a169c9905469812a02caa33c5352641517e213842505a14c86a2f93211f3d)) (q (ReplayFast.packedGroup 6 0x12c425786c50e051fa625b806503c2001c044853504361fa473282cf059628ba732c4b7000e02246ce806503c214d410d87e91cca28e41648b169ccb022429a821b042a07a4370949d1b5f36bc5178b1b15ee108c5898b111c434ccc2f9876710224c1a6d7c2bf058a28ba583c03128111fa625b806503c2001c0448535043608546ce87e905960b1c58b8daf1b022c1a6d7c4cd095e00c40f187350e661c3c3ab807104e6015412881fa9b530d0c2cc47e9896e001c044853500b2360458387e89b0316a42d78dd88fd312dc003806503c2022429a8215043601643f481e91b3a2d1457f86db263e183c3b687670e3220440a282950c5d2c1e25b800700ca07840448535042a086c3f486e124aa047ca4e8af68fd3022425884af0d8a0afc381c1f1055651c42cc4059896e01940f08007011214d410d82151b3a12c426684af0d8a00c40f187350e661c3c3ab807104e6015402b805904a20bfc2cc81fb01860afc15580d901ba2c5c36381b5033612141748a91160e040c0b38703028510be0de8103085e05122add4791601150e07a81b289531b9492043ab962e09bc577433f8062348c02e9126800f01940f086bd016214d419f8e230756001c109806104b606748a58706800f090c120800703c214d47198e230756022c04184b1099a12bc36686cb0406384c280851f0fea1ce425482510b321c1c116822f12e60c4c0b880c70b8e26340818df6895309041218d9106ae39921d5c4b1095e085410d825b0e0e08bc15f9384867f019405880071349088e36e81d7828e445c317408f811e12a4111408da63e047c96a4019826e0aea003c0070486090429a8dae800f001c29a808d1e921af491b859700320eac29a84cd0406075c2d485a51f7639e475d872f0dfa0cfc1c890af076642f20ebc3ab099a36bc01b81e30e5e1bf40eb85af1f860cfc1cb90b506a6429a0ebc3ab1f7a0cfc1ab90b080330eac29a81e109661334257821b042a0afc0fd800d00320d1c144836103ae04543d08d770e6e078a0ebc4f1022a361c65293e71955023629a84b1099a12bc2cc8251011a075c2d485a50ab6096c73c8ebb0e5e1d042a18fe88ab7133473c8ebb0e5e1d0439c85431f763fa46c8910f215e42f41a987e883af12c42578599000e094429a8309099a36bc01b855a811b12c425785990a6a001c18484cd1b0216940eb87330eae02326c0c4b1095e16641288309099a36042adc1e30e661d5c1394221a63e2be2046c25104e5001e0f080070486090429a9492800f001c1ae85352856165c12884cd011a00dc0f1872f0e8208842d2854307220e8c845910f1fc508861ab942b0b2e266c29a808d078e133401b82510442078c3978739216243747c38fbc811b14d4a15859704a212c42668daf0b4a36a472d872f0e82156c1c4808d1cde443c7104dafa9223a226d4c1e31d7600fc72d4d7fa7961cba003c1e1000e388c383825b0a6a0852003c1e109621334a1582510b2e266c29a821504b60f1c00385a50ab6075c3978741011a3fa20ebc1e31d7600c46bf408d8a86075c111808d1cdd001ea1585971336094429a81e1042a0f1c0f8899503d2122c266857b1b02078c39787350e821c3c6e8800705a9360601880371b01001e00380768f6736bc12d8da88f5b09f44cb42d5842a096c7f585af1fd9088629a82031e91001e0eb811f05fa26644cd8071037a001c02b82210f660ebc16a93130f5936462828d90a9471ec41d854a18eaa1cc40f1544788d2511c24e549f8f121e2aa4ec1c90e79415682a828f1e5d526e75f9499851e3f626c3c1e11b0e36541478dbea92f520c22454958d7a12920c2c71b0fa6367a0c1c183030e06128c6c5ef0daa1c7c39188151056465434186ad2319052601d81e2828b05240c48144a92738cca48c5af1cf551de08691bea867063c0bf542984f60a6a8b3c46b1046459c88152c9a5920a541478fef18c64162964cf331d7e0a4462182dd1dc94686235882322be06128c6c5a50c593f6e1b0842300d74724033826080cb1af4032806b1fb64b248a5819d285246346fd949300c312c425786c900c2096c8d084ab895607eaa14c6bd2296067ca21831709e613a48c691c7096212bc7a494292866166411780a328ed50ce72786c90d7a195c2cb943325dd463635e918ca5933f6c0448065259201ac7ed94911bf61c1c12d94938a6a084aa48c08909d213cc36486bd0cae393c7a49433142950a6723824520e54b267ed808900ca01ac7ed92c90a6a50a2a47c27113b9523650a948b84e2279aa14c7070426096c7b8942584723d02964c089259101e60b68078a59307fc3838fc580824b240208fc4a0e31b7c9204fdb80d6019425884af0d7a1b248388fdb22960674668942509d237ec12d91a1045e0b7400b82b903f55096668821b238e12c425786cd0d92096c8d082dd284a08ba8e3d1c71c9a08dc7ee4e4f9c9e091483f51c7848a08e470d4fdb81b21c1c668859704b637ec27a84e906c2472420d8f49271a3f6a838c06b0d7a41c48c6d4430161441e4bd810312c93f6e83982391fb541c603580650a6a086c27a8cd106c241c421191c90b2e0ee47e087078e0e09c413689aea0e3086c27a8cd106c201b436486bd09e6195c05384b1095e1b343628f4920e2166438383b91b3a0374a3581b5033a463417b827b2852) (q (ReplayFast.packedGroup 6 0x4dc15e930f01f243ac08485f30052337c1138b98a4cb3f8c034808913c947967f1947b00d1445e8908146a16b0f24046c1bf01193f8e85a82711fc601a4037808b12c625e4371842ea16b3f8c034808b216a25ac7f68007222e270408f808b12d601bc4c081b70152523c0a3846f020a1c548d7c71d0305445e045896b0b2e276c27784e303e2084c1e380b113024ac405481031bdd42d67f189989fdb1c1ca154fe983060d8c22684489fc702240344fdb8382511a41ac18f1069370608f8cd2967b1b8409087b388c206fc6e0849c83231124221816f233501a60348597000e13b427784e3042a1ecc034800709de138c10a81f103222cf44e581e9142a3f8c7ed85a7084e25ca7edc0690b2e064459e8fe3142a001c27784e3042a07c44e5825b03d213b42578fe91fb625ca7f4ca0f0dbe4e343b74fe383222cf44f24fc386c2106c8e44b8397462eac1e28b82973b1b743b74b8397062e727ddc11f1c43040c7104f89a35e32527c2c5f3159d36be5d68ab91b5e2e9a5c1ca5721422eaa0c8cb8300d2001c27784e3042a07c410d825104e206447c282cf084a49ea7c2c00700d2165c27784e3042a2e0c0c8827103e2270412d84ed095e3e14a454f87901a204a7c2c6db03d20d847ed91c912d6106c88889e30b5e1dbe0df876e832301a400384ef09c608542cb84ed0f6606427a2c6e1093d3aee08f81429d3f1b8424b4e97994a3a7a655ccab1d2d38860db91e5028506465c1827100d2001c27784e3042a097c0f8859709da06426d7c5f3021a2e6676082351d452c1e10a8daf04351ca624e87e30fc21dac38e82a9031e1ca20c8c1e90af603646ce8fc101ba029c0da8361066a06445838a6517ae2ef45618bc9023e1b841e4849f020a475a583c6db0c1e2e6452e8a1f14c2297c23283c9160e127a5ccc6db023e4c7c888876d0b5e1c643b78143157e04145e2419194a62e5c5cf8ab517362e6436d8465020a0f2441a819119992e0e59e8b83134936be0f882d0970701a400384ef09c608542cb84ed0f6601a400384ef09c608540f88b3d132a13b425789a717061b6c12d81e90b2e3f6c1b0896323924c7c3b687e7037a444420d85af093e268a5c1c069000e13bc271821503e213b42578b829b03109c4b14ce388ee11225c1c25b03d2165c7ed83612392106c2ad4b3d80d2001c2cb84ef09c6085427687b316792d8e8e48360967b13bc271821504be07c410d8fc105a12c1e66687e3032a1dac154455b962e28bc0df855a8f670d8421091c88b632be41e4945a8ab728bc58b8af7161e2c6c37083c90edd01a603483478e0e50ac4d24069896212bc2cc8d9d000e13b427784e304360854034855b00ca0d841a3834303f60b1c2d8946b0f6609ac5c88ab1287a2e0a3d9cbdb179e50f456045b184da09c49978b6316cd156e2ad8a3b16862a741b08347068607ec59b82c7287a2d222adc1e907561b841b08347068607ec163942d0ab636bc1378d808ab7156c137943e8ab72a44a1e8b1280d3030c36682c5038601a491642d58206060a02cca2f145209bc51d4007896e001c044805880cb2cf413682711489016658384b700ca016411a8243000e078425986bd0a6a08540f4855b0182096c0f887b31c4600c403b87110ffa0b540e492370b610b5612181e1042a08d412d8fed1c4607c4060821b099a338c0e182d105aa189c2914ce389661b3436594391fb20a3c75f804919c5156e25b806503c214d410a821b160e016411a8243000e12c425785990ab650d406c86c71fda3fac2d78b3d94c609ac5264b07896e019402c82350486001c0f084b30276022429a8215160e030412d81f11c462cf40e485b1a87216c4a4d4b3d896e019402c824303c2001c0448535042a08d4583825b1c4607c410d813b09623e1427b83310166007c08892c8960f12dc03281e1000e022429a8215043612c425786c50b323d1406c47e980ba46649da45b1809251422adc4b1095e16640e482bf0d9a080c7c4408d8dc216c424f4059896e001c03281e1096212bc04485350436023402c8a3b059e0b24a1a8b49167a166202cc4b7000e02246ce808d168601940f08535043608540f481bf00b20b2c1638b1916021b9418687830ed64ccc2108b3680b312dc0038089011a04ec03281e10a6a085410d805906120224a394059896e001c044808d169201940f0853504362c6402c82bf0ab5023625b806503c2001c0448535043636743f4808d160e0b3c3818a389b030b140f88a28960f12dc00380890a6a1334032808d160e36043f486e303c2086c10a81e91b3a516c51c8b45058a108c57f8b351c422cb2151c5f324c902363f484b700ca078400380890a6a086c10a81e91b3a023416382a29ccb11b43414aef88ce2cca151c1bd0dc60c343c1876b0e2e1c0c57f811f05460a3c64a47038796516a046c7e9037a09bc25b806503c2001c0448535042a07a46ce87031b02516c5a28aef03e2023457f4703896e01940188007099a078c39a870f00e2017402b87e90dc609bc0f080890a6a08540f48d9d0af61c0c5a28aef0b2e07c45908aff263e44443b685af29451c0e25b80650062001c26681e30e6a1c3c038805d00ae01543f481bd0dc607840448535042a07a410d84af0af61c0c0fd85970796088624f87e30fbe1dac3d483b104422c92381c3090112) (ReplayFast.packedGroup 6 0x40c2348182a3eb1b5c2b491f4a46306fc2ac856d13d21b5c8fac467093a1f8440692790bea27727f4c9e304d626e27c3c96504d625aa6cec58b1332268c3ad945a941b1b940de846723ea4bda421c105030509fe003853104fe17042ac84eb09de15b4a58884325ea4adc0588a0d12ea269c50c89fd022604242fa9252941b02c42268a0d1b3a25dc4ff8113294d367636985ef0d06209c40a862f260e183c4e3c41b138d28364d489950da617bc30794ba93e73e1c34148438b164bcc2c588430eb5273e4d883c51371210e40388430da617bc8e3896d078a25c2421c9f3078a284a403c98b078a260a3adc99b078a268a13fc27f000e52c43ad89750162263c0548103295d1d6e13f8007100e163425984b10eb64bd44e789670c1e02c44b080a9297a25dc175822d12d20a1c42149cf800e1d6c97a827f100e14c42c586c5295a36744f98991139e06dc0548103023e3eec0a1816502d21c4c38a8a0d0f521c747f492729b3b1b4c2f792310c1e15a48e389830c5e206440987b1101a49cc6d1868306c636744c454b7a74e18ba918c97d238f02a408187248eb709fc3ad897112c2211e36e81bb015211a424e87e10e3a060c086896e8eb709fc40380070b1a12c435e86c901621d6c15f914b033a0ae442389a185ba08b2423d47109de471a3adc0b10b1a12cc258875b131627240548103296e284c175822d050e2754421c21f04fa38623adc1bf020e53044be427f800e52c440383090b3609e43ad89a70b16266c421884712c613344d092f5132a047c13f871312c650fc4bc427f823e1d9c3d4931f19a649cc0f5827f06ce1cb24d0c6c50d7a1b244d181bf020e52cc4ca87df057e1ea48a58da324e6066c0ce89a106c60ae44bc844b21d648c417589a8a9870afc317860f12cd201e003858d13262594a6192f5298a201c16589bd1356047c4bd8103296e26fc71082eb02ce26b2a62c0070b1a264c054897aa98716344dc94c3296226f2a61c1bf0b1a25eca60c0a9106b11a441a54bf8c1e4ca62439328a97b1b4c2f784730ad252ee34184f989f2209aa5ccb5304fa2d6aa5bc6d30bde1c962b4847303061c9434154b58dba15a42f784670d0552ce36e849ea96314c4a1e84eb0b8152be0898deea95b15b42e054aba3ae126241ac1030dba20d4a3054a98d46113424c545d826e0af2918c469020619d441187df0fc21ea438e92731b461e541b189a102ca48c239ed29f24f101a60439434800f1af40349237000d018640a945c800f01a439e8061000e25ca6cec44d292d315e3f6870a800f01a439e8c57000e13ac2718069287a1af491b806109de25d44b0811312de17cc08680b124a5315e35e8069246e018400384ef09d652ac04494a91b3a0bac3508c56a9571af4034923700c2258a992c46b264a208a62bca39143628b437081bb079611a40b3849d0fc21c7462b8794a95315d400351678bde459a9e9c10327a5529e2f9810924a54f4e0848acea4a73a8c1208df8a4a3040c9e94061800e15d40348061000e3d9e35092b680c33d9c034800709c613ac0309253287a138c2779251142a283c4e5811f131a1b740df810302861c5c3f1846923c152960838b00a4a34f2ca1c932f020e4b242d7806f24a2356a929d2531ece283c034800709c613aca1e8f6700c2165c9298a15294727bc4e5949d878a041a9a0c06f0429494e2cb8f6724a652744f683c724a63d9c00384eb09c601a4a1e8a110db601844e4898b036e4d02a4ec59724a63d9c4d1525380d2001c27584e3287a01847b384ef0dc252742d792ef0792270c9649253222152760308f67000e13ac2718069287a15640df808ca937041c4ca532985fa4ca29a0c60f023e262c08184ef02861c4c38c87671032334c3178291016202a4701408d8dc215ec046898f268227328d6d1ad09390236370810712fa270c24f808d02061f7c3f0946124421ea438e8195031e04841d8817b005a369a9a0c11f28c501867b38069000e13bc27184eb0d7a526ca4e82bf0436084c8a5819d00c24d0427789a5016251c29a0d439265e1b6c03784ef09d60f2c9a09220a93b001c271806909de0afc0f88212a9371af436494938586195a705cf4b046e382aa48c3c9133551ee8af91e09ecf01a439ec1c901121cf255bcacd020e2ada74bcafb020e2cb2652cca51d2e3d9c7d05479995a3e5c74c82931ec9369e02e83410cf319e40384d879b0e369aa02c9cb13ae047ca0254738cfa1ab43175471a8e237fc11a8e1aa8e3090411b8f40a8db2d245808a9d023e51b4a1fc1b7287d51465d58adf1fc62ec2a23c2371c013f8e0548fe2a87f040c0a14f6785260a547b3543d8d7a1b241658656a873269ca15c26d1379502688f92b6a79726549c2c26d13554cbe4dc826d13454c4e39d8d90a5ab17cc8d952c9823e1b6c98193090b5e49ee38c88191ef5289e09d8103144d499608491e58be62e627f1c1671f75337e0e5911f094912a636b846323c101a67f180690112022c4b9806901123f8c037800709c613ac35e86c919be195c1638421084a521c4f284a9141d337e8f2806901121c1c2cb8fe300de001c3648a1524ca337c20d90710242281266fc08900de49ec0908cdf140949ee50786df271a495266fc3570112283c041807d00de13bc27589fb19be272c9c6930299bf1c1c25b84b503e2))))) (q (q (q (ReplayFast.packedGroup 6 0x8860ef83270bc2132a0f6c99b0792516c4cc40578d7a48dc2c685910b2a165c00388870546015c0f68a3929622a6c29e943d165a17ec08981050ae251f20f6d3310d7a48dc37089630f664c1499181b524a2518202bc8db0546165c44387b30d7a48dc18482510dc2015c59c8a3d164a2c0c09081bf0c22127c3f187cd0ed6102c19c833703da4cca02bc6e10546165c44387b30d7a48dc18485910b2a0944003857b04e61d4c3ac87390e1e015c5188a2b110a28d413f85e50d4e1f8c7a281bb1435015e0df930524aa5184017807100ae017402d82208f670afc95581f1101d0a8e21082a30d9250042cb88870d7a48dc51e8b4516061b8408f87b316610a8e2cb82a3110f221c46dd2331345221e1e4923313350a8e36d86c928021af491b85970af60a8c4438a3916422bfc08f860f165a17cc084862f240a20623b7c76f26064a9c7bd48878d92500435e92370612165c128857b110e28c45158a3304e61d4c39c88da910f48cc364940129350a8e36d86c92802101c35e923704a24c4c4438a3915fe183c98f82a31659221e203825126261b6c3649401080e1af491b83090b2e09442bd82730ea61bf439c8887146228ac51988db8be609fa443c76f037e52cc57d87e30be6042440a863106824882442c885110e132a46cc8d911b6132a463c8c71192132aa58c8d111a6132aa00c2bf28012c762268467186a2c72353c611024a1b1436487cd0ed61a9a8ebc1bf020a475c8db51c388c2470aa57c12109f64c1c1fc9460a95b07740ed93aca95306fca5987e30f9a1c5c306812108164bec0a18339005e01c2a39d2511466043450d519587be11ea353c40925760f3c13d85e28c6b175430246318c6a1a9c3184edd909221142654d918c1a18ca640c58d0b22291600385728173291405c4b6d8dae2db25efc65d0bda19fa5ecc2c504352f2e0dd898093d31b742f9846113d12e3e24a875a84ff1b74307862f103220443f387b10ece127c0c58189076236441544007800e09fc0458531171e086c5dfc4ef0b812e3e0458531058a1704298858d0d7a13bc2768215190201b41b0475d84fa183c14c8b8f0eba063c5ba4b8f85321d743af877110260b64352862c96eb1d9c6694b6d88ce125a593c08701b1299e2f993c68fa31b742f784970e4b1f8c3f08815101a18bc3569194869306ec3e8427f800e3b7459383490e4a09fc003858d0d7a138c277856d14a209ac7328a66964f0d243928007147e15b476e47d189321f84054871d0fa12bd604d822e86930d24392827f000e162c2c6857b0a5e3b7427784ed0ada02241b0833516c6283457a8b2704d62efc5ef8bcb28e62f62593cb6d16ea4c2c5c74af595ea2d345a38b27166651ce36e81bf01760f142308ccca5a74b4c1534e65a8860afc732527d9b3e49f46d15411820e2a329fbc44b034a1062522c2431489494e0909240a47f17bc2fa8b7e8e4b001c2978724995b17d47994a459fd608d47ca49f3a4a643f24e7c6d313e618d2392c27f000e1c942c58cac8e4b273c13f80070b161634392834923ea14c42e084ef09da45245b18a44a293452413583c514b945261e28a46948b001c2c689cf0e4a0d2429885c109da47d413f858b0b1a15ec0448361066a516c5228a5d14ca48fca5a880d0f5539960448e648e4b09fc003858b0e4a14b42e084ef09da2d8a732c0d925f232025b1c08908422d8c10a47258692273c003858d229214c42e085591cca09ac5eb86d3178a17b43928abe9ccb2d9c5c681bd05f21e044068e6516f545261a489cf000e06fc29885c10ab24fdc13584670dae47843f0880d0dae52d48a48bc8a7ef163423381bf0dae47843f087eb101a1e24a5a92f716d54a7e94f8680a4f3037405f8c809c4720544068e22a4a71b1c7a551f5949609ac530514988da17d434142d581520b52711c5ef28e537262f78e22939f09fc003858b139e14c4656c5c109de13b4506c0891f85273e4e7827f000e162c2978edd09de13b41a4808906c208548e4842116362c9451e8b45078a28321a4c00704fe3b7427684ef0a5e163425786bd2886022415f836119020d248a449e99b92125a4e7c27f000e162c2c686bd0a5e3b742ac84ef09da022406c83611f86086c10a806d19020afc15589cf0bde32b44f48a31078a28e24f4c9e9165a4bdc3c0880d1cc927a62f789e8995b13bc2758f9727c232b24e7c0070b162c5ca088b0f078a273a76ec52f0b81388e3698467037e376e96286ad27ed27a63698467037e1cf24e7c4ef09d6166c2668edd1f2e09e401f94a084ff27a471180070b1a273c13f826b084a26f213fc9e9139e09fc21289e693d3388c00385310b1a376c4f4826b295a26fa4f4cddb000e14c413f94ad13d1376e71180070b1a09fc6ed86d3000e14c42c685c10ab247d40de826b061a1e0440689b31ccb1b4c2f68e648e4b02a40828724a3eb1b4c2f791c71301388e00385311c4652b44d44e23800e163413f8ddb1332273c2988e229f873f0c10a4e238db24bdc3c0880d1c4610944d34e238bde17042ac868308e625e26fdce231bf53b7627584ed2131376e7c389629b3b06fc6ed85ed0d5a3b724e7c27f000e162c2c68d9d1fd247d4918826b139d48c61e289daa3eb16347f48f87214206fc36286bd246247d44f492532966279c2fe94a8a4a71f8438e89810152) (ReplayFast.packedGroup 6 0x1c5c14e8aed02854a960b3917495db04842108aec91ab0a749988886918f06fc08484631a550a76443859b00320a7425d84c10b32030c46381cb2549231e00c93e9110e00640e4829d0976166c26092350b310a760038019118e0a74965813b02060b4446a4ee3820a52da584c1bf023e1b6c08381030b5e49ec0a14ae795ce09bc57b48c7853a166c00388c716122c0ca3282eb153e2c3459c81b702ce18145988c3508de45d423b8ee2a8cb2c240038601169a166c74b813b166217d4084811328c52c26003859b118e519459c82eb0db60a7409d857b0c0a49440898c3528c611dc2f98afb161252fc5955465800e1804003859b1d2e04ec928811314ce518e79985a91e453b8e59f871b0ee244da74bc5470ae1367636d930291971b6c6ed48c7918e2d145988a9f0dc21e52463c6db053a04ec003860524a2044c46381bf1b3a232c54a8b1d1519232e35e82eb050e1b6c36291270f2a113446688cb15f62c243518e9704fa33242d78ee2918f2cb454d88c715fd36766ce8b330f2a2a826cec1bf1b3a376c54a4ae984de2ba2a2ac60d15d94fa6a1693e9075550ce0ed81df056d50662a886c6a80346e431853e980321b6c965930382064b462349127836e47843f187e10e2e1c74850d4330285376e23585ef1bb51f2e0df810302fe063ca55429d80320a74850942d1682449c5764403a65a100c3e387caa5574d3c953c65d104219fa902c7d50d6d449e36d81090be64ea40db92ca95db2bb41378b12853b006414e90a108360eaa850c8871b031af457c429d826e221c00c86bd15f250b45a083cb1b02446413d81bf0dc2127c3f188150ec204242f9922128c218c414e811d1895360600c86bd110e2be45a0942d000e181408485f31b012a2e1378a8a9b0306fc370859b000e1b2424f922128c21f8c08e8761102a18c42d28c4b053a09ec15e81fd16723e8a625c031224e348a46acb41285a181408988d496832bac1378b109673151c2b94af9857e510a51ac5931895221e00c86bd0b363fb491b8963133a221c4cd932f0dc225e43cac465020a46dc3f0871d0f2a063c8eb48878032267435e859b1fda48dc4b194390db628d418b82bf2796047c4434a35803250e44ce86bd0b363fb491b86c9265e28d425d84c10b322ce49e58af908592ce62cd8fed246e258c0df86db16392be609b82bf057217841a1930e946b006435e859b1fda48dc4b1842d003250e44ce932f0db606fc51a8b1d279528d600c859b1fda001c3648137057e0ae4a1c899d0b363fb46ce89a91b5603b4302925111ab17cc77c401980322be446a92230b1a28d42c6933116322d0c3728b2f08422cdc09088d7a3ae2a7246ac58d00322be406088d511ae485451d48d78b1a2d245978b371682048430681bf0dba18a246ac58d003223542118a3a91ab163400c8b2f15f2001c46a88d7231616443648b391683488c5a14b3996921b740df827f16022c7608f860f0c512be62c6801913490ec640c88110f621d9c1d89313055128d62158a3a879f04dc1e7930e8ab7005401180b280330064212855a93370734991455b8032488c2ad48c7823e183c0db86288ab700646c088c7134e156c4cf899b13391f260de87c89337183409081bd0dc618a2463c55b13321ecc4d386db260a26544ce88878c1e515431446a7902a1a9c2f293068c5304242f994b68ab7106c00c43cf8bc20af202bc11f037e518a00cc057000e006458b86290112156c29e842b11b628e41e78afe8f93040c5a043cf823e06f42ca85912962108459a83cf0286042459643cf8c22047c36286c90e261c5c3b387c90f060a9c20492f704f60f3c5a385fb0bc5156e00c8057162e18a404480c10ab63f0451c455b8ab604ec216480f83e20af49d6828318851d6606081f1042a45ec2bc80d5001e067492782830579156e00c8b2d0d92001c2ca85912962015c58b862904fe2bfc08f81bd0112030437180dd28ca04145a0427f811207c409b93ad057a0a0c62180d88033015c003801904fe156c443880f118e10ac2c88595110a28d429e808911b628ac0e08f450fc61fac3c487590d4d236e0f882c70431231e2158a2e910f10ac4b147598bf60be451f427f8032015c2ad875904fe203e0608597079202247e08a3084ff516c36480070b2e16542c8858d0eb2203c3708251145e2c3c58d827316264fe43a98af70e7215cc2bd827f0bca1a9c58e87e3092d203ea5688c709960f2444347598b2216542cb80070d92269c4cd89631dba4fe44ca860f07921b844cc81c1133e3d143f188150d4e1794317455b8032165c2ad83c9084628c22adc0570032108ca2d8a2e8033015c00c855b0eb24c143708597101e0f2454991d7163d203e3709305037e203a443d45b1189203ea30945b25a11d6621080188ab7001c0f882c703db14f410c8d570425006637080570b2e00640f685af07922c3c5928af91ef6527c40d41ed80ae156c0df8f450fc6205400c80570b2e09440f6455ba8b62c6a0f6d0a102761b841398af70ab61d4c9648f7b0e724fa200cc1f100ae001c36481ed25520064407825d0eb20224108917b01a907b60f880570b221b240f687590112506406c47598b2e266c1e4945b037e1b84589812125a251820f6c1f10b2216542cb80070d9204dc15e81ed0112088498783550e1f0854151d17b01b1)) (q (ReplayFast.packedGroup 6 0x2c3c4ef860d024213eca5494af06dd2c3e09b89dd057a17cc084942886df102c98392fb28c203943858337067217c401787c1016e1fb437d83db06de0eba14ec29d0112001ca56918b0046005405980d8951f247c138895a945b52cc3068d40853b16342cb8019000e0a74547918b10fe16342cb887710a2217c516883c951f2a3c43d4af390e609c442b4a8f90e62174427883b145b0f24083429d8b1a1b243d98061231607b643b827110b501860ee81db03be4b6a00cc0190856018200cc00700c20a740f6801900c210944d14019800e018414e801903db162c29c80890b8203648e7917b16c50066003801900c20a740f685390d7a1b244b1899d037e28b454786570bf626a436b846323c21fac3c492f713312a3e03082c7151e047c4ca4a8f821206fc14e858b171e1184a554a2d951e0a720f6c5390b12161c1659323033a1b24a1e9123145a0ae49988edd2646066ca1e82cb0bf607b417a81fb2486460a516c5d70c0e132c0138daa94531b5c231873c853b0184215829c91af0bac585429d853a28ec5978a29053a01842128b43145a2c642108b3702421b9446b4a2da6620182514c29d134922ae8bd9278823b1a6c2bb406180c2109c08e4061945a01845a28b31153e2c6c2329448910f076c0ec821080c304745168af300c2268c58b808515361b7c2f9810d03720c343c18761102a0a7c317863103c2183c28b8bd915fd0a6e2c380071dc104ce04288870a76086a030c11d145228b45798019000e17cc36e813300c22a34548860f0c5e20643f391c280c317cc36e846500c246da099c5890b0e1b2409582c51a020ae4a19813304f60a6c45584cb21e60bb214dc5f30dba04348db87e30ec20a6a030d4490fc6018457b4af3965a2c449f48a94945b28a49a4811c9453047414e86bd168648dc13cd42d1631047613c829d1476047400c8a2912c6286c0e585870e864cfc2268a3d14661b1451781b90dbe04342f9830d0f061e1c3b0872305364a948ba827b145a05941744a29823a09e451e8a2915e52c3636985ed255528a614e8a3b062e4cfc9ec8a1b146600645148113021a17cc5954af392c609e613c829d1692162c592811d15e6269c99f8a9f16362cc422681bd161e1d4c3528b4d08ee2cfc97083650e361f4c40b4af384f22cc454f8105036e047414e8b490b162c9400c8af30226269c99f844d22ee2cac2fa8b4d05d611dc5868b3f030a4a92595c1cd0032161c3a183170d7a3b041298eaf25ea080c10281fd24f12c5625d84c10b312c3e081842e95cf122c6cf8661240910be0db842f06192a3e2c48587000e3b7213cc11d04f249445478a91152a1b7c0de85f32752106c54b4a8f823a09e45738113151e2cd40db9251267e113423b8b2b161e1f4636f87d0961f161c2c58377161e2c542f9836522ee3c62595cb1116561b7c0b4928706192cd60db9251133a266436f830d0f061e1c38b87230286063c237817e95cf09e417b4a8f853a2c64533ca9d165e28c636f88d388de1f460de87c9061a063c3c3872322e91d4e08281bd08e20be4217c7830f0e1c5c39190a084f3047418b827905d6494415f842f152a2a3454785f3023e183c13e8c8b1b4a0a9a217c11d062e0afc13c9251085e06dc3a9933f089a1a842e08517041e036405381830e3e1c5c40a81430c62047ca134753823a0c5c15f827924a2044c00c842f0b0e0bac1168589133a17cc3a98ec11326094c7578203040a07ec0fe8d951e6201546258ea28ea745dc95b4279823a0734217858b0b0e0c5c184829d0032044c928860314ce0bd43e882d30e863b0413c87530e8245fc78c91571bf203648c8820311a3094c75747d1823a299c9288317057e25e44d481b70da626543cac11f0c1e52da217c11d062e0a7415f946c823b0a743e8811d147628e4517858b28ce28c208ec7d1023a2a7c58d8b4516621b943ca411d8fa22b9c14e8007259604745a18b171536234446991bd0dbe06f418687870e46040c59687c9085e4b840c7812100de2cec8ba817b166a0f7c22680a701ae0462981c4612891047636e87d126062b9c92881bf0f161e0c3c387170ec220543918143028a063c08e806f01b2029c0bd8a950be64c346258630a85b2a749f4c46928914c0e9818a90a5971f4417b4ddb8b0e3b823e8cddb147a28e43e882eb143628b40b3947714651f466ed8a3f053a28ec2c58a31147228f423383c50fa1231e36b88c6a48f06b406e4ddb95ce0a7400c80071bb651b435e91b9811214ec06c917b1cc93b862bb921a9bb71af457c8ae68f9711a43e5476f837e52cc8dc876e95cf269c57389a28edf1b743b74ae792c625e446ac6dd26050eae36988d4853b0eac00c829d1bb6109ca274887a2f649b492343ab8032376c14e944f085600646ed83ab0032376c5a0942d0dc217cc1e592cb10322b9c00c8ddb053a513ca168ee1110e070ca2b80070256058c936821b0a2e18ac2119454a5971f9c2308e9e9dc30b14573c62f0c1e2b9a6edc887053a1af4998859b000e376c1758b3915f248dc5158a33143628f40898a2d0be611bc086946304fa45dc9718ee09bb7221c14e86bd2662166c0038e97246e28cc50d8a3d0226180c2f9810d28c523560dd8dda853b0a7421288d495d32ba45874aed8986166246ac01911aa2d0408483ab037e0f2c370849f0fc6) (q (ReplayFast.packedGroup 6 0x9fc00c826d0d7a0bac43c8ab316ba2be40b38a5d16ad21e614e805704fe00642cd80070d7a26ac59c8af90db60bac136887915462a94307811f04fa334c3b487670ee6204489b862f155a179423b8c3490f31af4a218103036e1b6c1368113136e047c43c81430a2e49ea4dbcb510aca11bc2f98f2b27b23cca4d5c29d00ae09fc35e8af90392006413689ab155e2a8c964810700de0f2406e80c3155126ae35e8af905d600641368d9d16b62d4ca5c816713a50a7602b801904da166c0038e97053a2e542b1887c919711cc08180a9285d21f602b8b9516fe48fc301867c853b015c003859b1d2e0064136829d0aca180c5c085f30cf90a7600380190b363a5c36d826d0ac6015c00c86030bde19f414e47659fde08d411b8fa322f63a323acc551045919f608981091e650a762f791c7155509fe00c826d0b363fb4a1c827f265e0c5c15f89ab053a0bac4bd8a6313590a7600c826d0b363fb413f932f062e0afc4d5811f0c1e1b6c4df85ef0c5e26fc2b186c51022204c3b3880d054e440c33e827b04fa113432d89ad136e05d417494970aa24a8213fc3cb003209b42cd8fed04fe25ec0df86bd0d92041c7a293cb0fc60afc3b0914b033a0bac15c89ad04f6040c14e8235052d09fe0df801904da26fc465897a80af163402b827f0eb22a1491189728eb309fc3ac8057003209c4530922312d509fe43e922310fa1d943ac80570b1a001c6118bd50dbe06f4a56858d12aa462c2c886c9180a27845d5827f2862304a4f0c6df037a2c7243ec7650eb2015c2c68a15141e163443e81bd0dbe27ec20d9431140921f62c689e4901f0414237942e8ecb1d9491180070eca0064138875900ae02245e294ad1226462c2c886c9157e0414054846f10fa203c5cd487d823e50ba3b2c759003209c4a45805713c61d944c0801904e22774003858d15e607b48c586db0b2e276c2c886c9036e04146408ab5186a11dc05889e106ee21f255ac5e50bae1e549d489c113be07c4a2e49c78c1a0484319d3a70c651d9617b8759a4661d642c6876512e5264653a81670be60434645910902f51d963ac80570032001c4ba896112e21ecc36d831712ce2644175896912de17cc0868c8b0eca530a4c8c58d1d2e25dc2b1897512ee17bc4b0896f0226180c0868f328eb3163402b8759138e308c18b859717e600640038ae3036e28540818ab513220bac59c8bb325fa059c605811302f611bc38d87d31b3e307c23b8f2b04863a724c8c58d15c6040c00380191d2e309c60585f513212ad68bd8209225d271e91980190eb2001c4c787b3139a271c17589d914c7059c52ec27d13a7040c08f81b702863eec38a82410ebe0a5a4e3c98f0206163474b8a190ac628644fe81130c0632b23acc9c72446274c17580570b1a1d6400c87b328a1274e02b858d0eb21dee56f80190ef630924e3c7590b1a006400387b327a6044c59c80b11396047c4e2898d036e34144fd49c5848609046fb49c3800e3a5c00c93d30226303430189911e6645eca0b477b8da61dea4c8c1130c06262675182431e6521e6081947c8eb348cc3ac477b8bde471a3acc7b300ae1d643d980190ef6183c36d85910b2e1b142bd89c313120bac4c2897f0be6042443c8c8a9313260c245811f0c1e0bf436d82f5132217bc317881110261d9c3f7880d263e0a9c32d910303d209ec4c4844d0b5a0ba4a4b80a306f5270e36d89c305d606dc08f860f020618a40a189d30e2609f45ba49c3836e047c30786db020618a43ca85ef13fd1dee36d897d036e040c4e285f32752271a3acc6db1392262c0db8103023e183c0a187950e2617bc3b38a13054e0bac13e89d4853b06ec0b38f450ef60b5a046c04b0c9d015e2c68057011a2c5c5318a252892119453a408d80ae023414e858d0b221b2458b875917b61b944e18bad023e2b8c8eb8c0a94a7455c2254759811a02243ac476fa6364c623accb1700ae023414e84950b1a16442cb80070d92203c06c82d122f6086c108851703d2356c5c14057811a0064138876f00ae48cc5324057803209c458b876f0d9215ec003829d011a165c5de8759173e0f2456186e100ad1d6604487590a2e159485a4859848608d475f476f803209c4587876f162e165c52e83c914a6287c00c82710dc206ec307849f0fc6205431785f314bd1ca60dd87288edf2c3c370801904e2165c58b876f0b5e0f245cb8f7b10321f9c55d91b717691dbe00c8271161e2c5c3b747cba3ae063c42c476f837e52cc3f0871d05a21dbc3e58ab4962f48cc0464b0f811a0a742c886c913870224407c0c101ba03640ce880e90b304148df408d8b1a023450a808d10b10dbe4e58103161e1e52046c4950b1a165c00c808d29164bbc3d989c2811b00641388597011a25ac4b683c912c2459c4bb82eb12d2059ca3b896e811b023400c829d0b2e15ec36487b303e20dba42cc8590b1a165ca518972961f272c08f85ef142e0bac4c6940502064dd207fc11f0c1e03fa4e1c975139a1b8402b898e876320643f3849f031606241d8408d837e1b842cb808d079227ac58e89c2811b06fc2cb94b3020e1f8c4e288150be618c42d2808c90b3163400c87b3291a1b2414e87b303e2165c00c857b06de163424a859713ca21569c6945a86df1b742e4827112d621544ed8859037e0f24a5987e30fbe1f343b088150f52) (ReplayFast.packedGroup 6 0x1f8438e8c9303051d1636e826b1fb62872394ca4f04d629921bbc6bd000e015c8dc867686df119c2b486d70376208c0549325234248443f082950d5a1d1412682530e510a760868a2284ff066c94e419986ee02e20c2c19900320614135827f101e0dbc5ed8ac1178e0a745ea436f901e21f40cc827f0cee006435e8af906de0bac5718bad14c62eca407c27f03324f4c00c818504d615ec4078bdb15822f1c2f980a908de0b54a17871f0e36065438b8761102a1d2c0a2930d0c6201bc0f082350a2e08540f48256901f1af433b827f0332006457c88cb15c62eb4605811f0152203a465c05710fa1af433b82eb0eb22be40038199167209fc089801903964f4c1bb84a51bf611348bb80a7173236bc08f942f1f0921f60cc8019030a09ac13f887d17ba2f6c36993ab238e2b0243ec6bd0cee2be40cc827f003221f46138ae3175a047c465487d833209fc4e14847a5f207ea110c5870aed06660cc858b00320614135867700ae001c35e8113144e022429d837701b2170411091cf141a39945de83c517ad20d648983c5120d1fc602487cb8166162600f81108333066414d8677000e0ddc2c4933f085a022429d80d9042a086c2e091cf03b643d41b0855b081a1a746654589800e19dc1bb8199053610bc21680890a76036410a821b0b8243bc0ed90f50d360d842ad840d199510be003867706ee162c044853b01b243bc7e143778af245ec03f80d88443316c74c41998cee066499f829b0d42486a0c2c27f00ae0614558818504fe015c5c8867700321af45be80a914622da4407811f15f22d520c2c67700ae00642c58377030a2dcc11082eb15662d740db810302ce02a40bd871b0e3a1f4c3f08b7f036e11bc6cf8b87085e2e3423b933e885f0f1424c4221830a015c5ca8019000e15a42c3857710f9061633b83770d7a510c0e4858700ae00640038199267e1d0c22693d904420bac23b8113054606149328aaa830b162c00c842f16de2de45ac818505a910be00c810523c9088633b837703321af4a21933f00ae161c2c4858b0032001c36281c90e8611fc2bb82f529060a8c1748dfb0442294a151c20905450dde2c5867700ae006414d837716e62dac2178b8d267e113423b8b7f15662e1c08280a906ca060c38d87d3102e1a94469442f8b164c2c5b94377853619dc02b842f0f961fc40de86df061a1e0c3b085870b1600645548aaf1556072c99f874308ee0ddc556836502124c3408982351d711fc63e5842f0b164c2c55447cb954e10be00c87cb27d21b7c0db830d0f0e1c8c3f8933f089a11dc217810516f202a48fd47f18dbe234c5bd47cb836e162c00c8b5f01521f2c5b3933f089a11dc5b08b65020a05a41b2817d0e361f4c40b86a50d5a17cc3f847cb8152162c5af81b7078a20d233bc057003219dc7c387cb108e258417580b112d21d64054821f12de044c0868de2908f1f2c33b801904da25cc4ba80571f0e2584423897125ea259c30794bd12ed211e33b80190f9625d413689730b1625b41e288468f97015c4b2867780ae09fc3e588d50cee0a6c50a48d580320a6c38347cb91aa006402b87cb100e26bc0de86df061a1e1c391897b05aa11bc4d948d58032015c3e5880704d62604081811313ba17cc05880a908de37cc8bb8df8900f26f413589e68f97015c3e589bd0f96006402b827f142a263c46a810312fa0bac3ac89d9043e201a4bec98f0206162c5088c8f057e273408f92f308d252aa46ac27f0f96235450a47cb8cee066402b82eb003209fc18b87cb11ab3d9c90d47cb931a0afca0287690ee626ec4eb89cb043e059c13e82d68cef001c6ed86768ecb0064003876488070f44201467783320c5c15f827f142e272c4c68223820606dc36985ef0f29066602b81990d7a07244db836e83330dbc2c582230f96015c33b89ed091602ec00c898b036e0bfc08182eb0eb2275410f8167100e0afc4e4811f04fa06643bc82d6900f00640038eb5223649b4a38467786de162c11187cb0cee23544be949d130519de0df858b00321af42bd86c905d60afc8a5819d057607a446a898312fe02ec10f82570ea21f9c40394b286df088c00c87cb04fe1af41b782eb0cee2b7c5d88af9043e059c5d5827d1b824cac16b477b890a453444c467785d6360436e81bf0cee183c08f8629159e298c5d7467795720a745d3436f941e1b744c681b70d7a1b240819127089a11541b78a0b057e452c0cd819d05d6046487582b8844719dc02b82230ef61af40e489b7800e3604455c0890a7622ac06c47f1820606dc31794b71032204c0c787230ebe05ec120829e8ef7284c00c85ef0da6471c4c54677844609fc3bd422391aa1f2c13f80071bb6006435e857b131a1b740df848505fe2b942f78af91572183c08f80ff0f2a18bc11187470fc61fc4408806f23c219dc3b380d9263e37040538253051e09324d5c0a701ad1f2e3e58057003226ac55781b7020626dc5a9811f05d62d6ca5c816719a61db43b487230ebe05ec1208296936f015c4d586bd15f226e24d5c27f00ae2354558858b155226aca4e8aa29357015c46a86bd15f225ea43cce8f04723a823e5c05704fe0a6c5c58dc9172519f6235947b21b50a7636e87ca84ff09fc00c826d00ae09c414e8565000e166c59c8b6b154e2d842378b61020a044c2f98f2b0d3e19f213fc29d00ae)))) (q (q (ReplayFast.packedGroup 6 0x2bb61b28ae787a23c42287c50f262d2b96572823d242d2b96701823f1e8d2b8e7b88e4d04763f72561cf3d047a385a55fc1bf2955284690191eb14212aee8e593ec957313b459c400b80be002a55acb2f165a0f2458f4ab389ba3e82557c65506c12ab602d805d1e712aa67748ef907ea3bc2552c4d521d12a8e26c84d31f3d2a3e26a84db09c2429a544ca8908020fdc83b4a89a0ca0fe482f4a8787ee3e6a532c04926ad298e81883f90802403a530c01127bd29766dc8d99047a36b252dd029047a3f4252bc58f22861d1214dc25b05350fae2f083ea94a700ec6c54a51806201da527c4d909ad292e5948243149529361e28ba2949739ec1208b28948f3d541238e2e948737ec00c4a4187060e548054a2d9f9a08f47a849e19ea608f47e743a793c20e9a4f3c6e30aca279a404ce4d070a41aa217c6e110110e9e21783a681e703cc1f34a2380260084059480987961594404489d838206f444e4a1f9e4a0fd47814a1388d238c2508c6e30b6928368998ecc940b076c0ec821693ff1b8440449f3838227a637291fe93cf16d49e6880a8b671b8c2d949e1885e06f40dc8a2293bf1b8c92049d987964b9a4e9c38b20d127462868da8939b1b7499d45a18dba4f042d042d999a6063c16c49c38bda118c9624825a31203dc41283a5074242324dec411027126ee875930e83df017c0f749b988e248224dbc5610d0126d6239845d08de300a4d9c45715cd26c658a83670c0926be9e7930693232044a20498fa6263f1a4c1c08b04292606406867a92ff46bc3f0497d8dba28b24bbc35f04210fae07c83ea92eb11dc351496d8c1e19da4b4c6d71999259e2f785f313fd24760cd84a4923321cc137885691ab06dc081945291a71c8c0c148cb936a277c1378a0480e7449403948ab80260084056487d8b5e356a42ac6c50d924fda41bc46b253d150e36686cb01e2150a03cc17100f1166615c8203057912fe25f84c50b31204e36f830c86730c8c19c480f89da0d82403c50d06991e9e1c58f048ecb3a841498f688eb31d642d785a51ba11d666e785a91bb10ce619283390e8b030c1de44038be6100a394c6dd0dbe2f52387c2911dc91a9e1e38ac68cef1b7ca10454f80ba20ca283c60d0c1e2ea2217c1c1085d13e65ea85a7175510be0dd81bf143d0f4e00f828a87630674a264367895e0d9a1d4c19d248d0e9e53081b7157d0dde09087c886df2eec1e583c717710da607690ec86cf12c42cc4339897a2bb20ccc6cd0d8a1b2c35e8198866f153c1bd432d8bae45f204ac095012606ca195c04d01550a8e07a82df05090a6e2a8822e83db09f495d418586c2108c1a64133813e06ca02bc057084e006409986bd00ae48dc0c287070b2e07b41388855141d07b6003801902661af402b9237030a2bcc38381ed23161b249fc859704a20a6ca4589db1382278c1e486dd05461a9c3f18bcb1e890a8e30783c90dba15ec1d8862f0be6523a14dc1330d7a015c91b89e5030b015c21381848333467c0fd418580ae0a8c00c818504e2015c09986bd246e51ac00c827104d604cc02b8085286a519c5b8418580ae02140e186bd246e1b240c2819927f20b1409594330572237c14d4199830a015c09986bd246e00640cc8bdb151e2f5c5cf8b6b018248b4053842317a2184409280190aca165c5de83c9000e246c8c585c9123a24645e484611d3e1f8c3f087cd0f4e102420583a707520f4c19c833706ce0da4196832b0015066602b81990547030490a4199830a015c04286bd246e2d9ca1a86bd00ae48dc5a7860f16be015c09986bd246e2da41e481988537058c07680dd01b2012499b42578a0e143c10c418580ae0214a1a8057026600641368251000e06142cc85470aa2130435e8057246e04cc5ed8019000e2f1c30285f30eca091411c82431c4a45ec7a54185810a141c287870e8267015c213858d0d7a015c91b8019000e1b3436286cb0d920a6c0998807030a3404162922b04ae213441b82830d7a48dc17642578d9248ac13d81e90b161b3436286cb0af609ac4ed885b017620dc14189d1043e095c3a6877305ae059c4c041858b1a162c0c289b90546519c4d842a38b1a1af491b89ae833327a45b041858b1a162c35e9237003209ac7f489c10c1e48c44f489dc8267015c003813300ae16340e186bd000e0b1445540578032015c0c2837706de1af433b80650392510c0038af903320a8c1758b39085e29342b286bd05d61d6425293d90eca17cc524442f84da295c5128a5b0152087c0b3827d05ae1dd43b58cd303122642151c01900ca001c74b842f14a2290430782a2885f00641368a571512183c2f786d30ad213e4341847314490a8e36985ef0d7a0724a218019000e0a8c252844d27b25104409880d0d0608e41218f4b0aa227ca0ccc019030a015c1bb806506de0664175842f14962874521816728ee2922217c26d150a289452d816728ee29d21b7ca8704da293a0ccc00706ee3a5c35e86770032061402b806515f20dbc0cc84c10aa2180421785a904da1d942f78a5086df0dbc5268a511496459c50e436f84da295c5428a8906de28920ccc00706ee3a5c33b8019030a015c03281c90e860664217826d149648d41e48a46885f06141bb8a8515120eac51243778032015c0c283770e5210bc8fa80190b16452436e8745143e06ec0548469093a) (ReplayFast.packedGroup 6 0x34a1b4c41b06990cc62b985770b161ba433386cf0c36375a094c4b90ae5015602a84f5068204a423a83d7195e0cc423a838305220a5467b8cf306d232421ebc5a3091612141ae852307ae0f32291c5a30486148c14a8c3d25623112291c48b090a323c6914475866213b427a84b1091612146608ceb0b5e0d746288c8f00620a443ec8cf918c6337221ec48906ba0d3c6288d2d0062369a198c4ed09ea0cc4660839d18b10f5e3da86fd199a0d3c659433187ae0cc414a8c550522045c0768c5c87af13b43dd839d19d504a602a84e7025231c427384ed073a35aa094c055009a13d42738cbf09da35ac25883410916121c244848519d216a409480ad079a1ed43e08295193e0e641c18d5f1a7e4dec8ab8d5500d217341ee80e1022104a604c83831a7d015625883410916121402a84750a46345c1ce838318be341c04c937b22ae450c686843d02521f0c3db83d707991eee24584850b5e323c8b445238d4215d46708c1f0dea1202069c0d3079911d602a84751a26138c68b83991a1d11d602a8d0f06820e641cd8d1709de32c467084cd0916121c0c98197090a16bc3de85232776340c1ab8c47079a1efc3dd87110fb629442f985ef1c4211d23dec5af091612143fd87bd0799034e2d78ce080ab0d0463c805501a513de1ca8d6281a7034c1ca83931ac5034e25984b1099a13bc1cb839306fe32ec69c8c6d007e455c6548d5100c64d6414a8c9a80c700fc69292ed199a4bac3d08cd90e6e1f646724055872e13dc63c8341096e12d425884cd0906346c69883f519520f540158033007a1f0c3cc8ccd072a0dfc03184ef194634b461c8c511a8601540694063896e12d42588483185a310463e8cb3196e018c069c09922ae00a407480d29a6313dc68d84b11a6213bc65c937b06fe32da698c44d09620e541bf8c809a373164277839518e913de63c85170682078427b86a10aea166c266803f091612141e687b70f7a1e3c3fd832f0be6148a656c4011959330e21c837f1a7d31e663c8340995b121c244848517ea106c5ff40558916122402a8063067a34b2654c3f5195931e663c83fb07ea0e541cb837f195131e6266839707260e541bf8c79195232b6197916f07a932a62588c8109c631c46af8d3f26f63552640cd6318ea350c9bd8d5887ab121c24485cd07a931e601f8c7909c613a46604c79807e32fc27783951ad5034e0209143076a026421e80d30365314e14a8c888253173461984b7096a121c24483dd01c203946448049005202b4088812902aa32623c8c09900510f5e2d48ce0868332b4654848709120d0468d803d072e0e4c1ca837f18f2359c6b98d470a964dec6ae80e507ee0f5c3808791065e13849b28cc286830d6c1ae8c531ade0d3c1a08d310f42320402e871123ba01346458c789903133427a84ed198632046b94d058a9633b2671c0930132442a666c48b09124df21a0c48906ba0d3c62983411a6132b66568ccd1a8d32b66568d1b0706338a666cd05199a31e26a0c7371a4534166568d1b073a338e68a8d72999b02646568d1b00a202ca656c39706fe31e49bf8d46991f0f343dc8732991700b40384c818f421bf439b87f51a4615949da440b9e8a4a442054c5b88ee4ada617c1c92469309e2fd85fd14692e6e18286190d9d2dce2c68b8c8ca32e6c3288ccf16e5309630b8656983f001c7ea4c139c16090411a8e24981b43c40fd4bf397e60a541488ed898070b9496c4bf39d2a0a4c7b04bdda4e20a1a5ecc4b30c492f5e5eb893f0be6257a5ebc5f50bde24f25eacf2b1e0a0e1c78b45d98bba17643674bd1a7da443c062826497971bdc91d4bbd8a9215da5ddcf07051e410213ad4a104e9174e2e985d10d9d2ece3259176935f1b7c4d7830e976319a41744409820a050c89084088c27185430984ca975f14ec92f4bab8dde473430985fb0cad2ea637a85c4974f048430686df061e1e0c38b87cd102a325499683f90c5d2e8e1a192ec973f3d8c79f46658dd219943678667228501de37b858b01863f542e193d5221501d603b800100e92e6e0608c2e97331444367426983b609a25cbc12b02c52e564ee89fb04e2267258ecb1d202240d42008ece97270ff48074b8fa02240b41fb8ece90171b6492e92f68a5b15242b845298d8a1ae429485be86171b8c405878906151496296852522b914c693792730f621d42294c5290a6245725c6c539170f1bbc2e24b838dc21b5c5ee42b181e20ac25bac26d231d10d62278434962f37ec58b450f8aa2143a551c4e11545293e2ac8a4e8e531b6c39443e38cce338a1e7c623079d04c609883e296e701040594b71873a0e0c7224b69a2a22d4e5a98395073a0e0c7294b6396c62da41ca839d1c852da672383a320b92d8e8399063072e39325afc2471e812d3e2cb8325169e0cda5aec38320b52d6e1d083931c8d2d5e1af85c08d5302ec05486a896ab0e4c1c0900a962f3cf45618e17047638d2572cae5162e39ec11d8f9496a72d4c1c2839721192d4e72e837f1ce12d3e010918a967f138c2b94b358d8a1b2420c81a5088d2cae1c38e68965311742348bfe964b06fc2174a8787f2395a531ca63150e3a8a531c3f508023a6a506ca63141a40c258fc39b0742403258ecb1d1daa0fec7634b1d87fe0ff480b4b1795ca3faa15dc3b105752c3e0c893ed003e466c8e54af3820a)) (q (ReplayFast.packedGroup 6 0xc02380551a26341c1aa83830776345c2c58e9687bb0d040048003091211d41a783dc88eb1d144fa43dd808e0d041aa843d1986344a1eac477123a0f8a1b8c3f5072e0dfc2008c651922299469b433d8776442c206834b034e0cc4225433b90aa0eea198c66b0cde132a001c33b0836000c02383311abe0cf41c98d12867b0cc4023805507ba000c02383310736357a198c33b00aa0d04241833d07260e641cd83d506b630cc68b854b27060dc404c93ed2706152c61983250906121468683f106610f561ad8c5e867b0d6c001833b064a01541a08d0f072a0e5c6b18c6d0a964e0c8ab833d2706152c0018c37067601542418d5106e3103c22085bb0ae50cf661b8483090a0fd4198c93706610cee0018325008e01541a08487091212141ea833b181e250c1b9837517ee0cf423a835b094e0dc464d8d0f1aa20e541cb80ef1ac631b40248029251e15ca253c48509122fdc2378ad688eb011c02a8d5f07260e6c68983dda3be31c219dc427084a000c95b83d5008e01541a0848709120f7437a86eb08ea0cf419d8c111832306c1b9846d0ac215bc6b1433b891217b419d8a8088eb1ad40c6848917f619dc5e043dd800612248f489f5000647a42128341091217cc503433d87fe0cf41ad8d5e87ab000c02386b509160634244848517d64adc5db83d50cee2fb21eac489090a122c2128bea86e30fd41ad8d0e867b10041ff8d0e86771ad40c681970d5618ca070c0c30781000e02380550682038421c84750a76000a004c48b091212145f5842508ee2f845f685ed17dd000e1a08055008e038421c847506b6000c6868395227a3562001c341008e038421c843d00aa11d41af835b090e12242e6833d06761e843ce87110e020f541ee83f5000600240388c46867b340c1b88c488677122c244833b067a129c000805d1952311a23ac43d091612246948d5508ea0d7468984dd07ea32a41ea80010a4511d66aa843d1a52122c2448361189e11d402e83d50a474e3c19e443d869e0d5c1aa8c4f1a2635541b8c03309ba32a2070c0e10682121c2448485181e024421285f3182103861a080e1090e121420d842117fe0bce2f98c1c81cf1b241d9841881c3106c1a080e70872038420083f5192e108c08940e186e2015402380e101ce0c942418485126e0e54179843d066235aa179c2f3187110f602a832501c2121449b80e7072a0dc421c8483087a0cc46ac443d81ce0d0426e8ca908460d7c019803d022630f21b8c34100aa011c07080e7087610e4192848b090612141bd915700420e541cb8c7518e230a4635843d07ea16ec2b7847717c9039e20d80e68667003c2c440e788720ccc1a08055008e10e41b8847501c20c941ba80e688eb478c1ad8d5507f2327a073c343008e01541a0848b090e12246898d0d1a060d7c2e683f9188e322402e833d0f421e74388870107ba039c67781df087a106409a80491916317a199c0e1064a011c02a848b090a0dec8ab8929001e0ccc4f68d1306be0d5421e83b108310dc621c841b06e110f6284861b09950dc6210848b090a2f940238341031a065c3558c0708460d0c539930f174a3dec40c88110e321d9c0a1829319a503862a580e108720dcc1b8841b091612145f2437186e20e74226841b0916064c0c68197090a2b1c2118a6d020a20b49464371808e0d046b58d5906b6345c26e8ca900660d7c62840e1883611ea023c341008e0e541b8843d08ea0e0c1ce8d0718be02641e680e11a190f36206843919da13041f240e1872a168c245848501c21f0c3db83cc81c31734243848907aa0f741fc80e121da322223ac34f06e110f61b8834f008e0e546878399008d0f5e1cc839d23ba013463643718682011c1ca805507ae340c1ce837087af011c2d1848b090a33343cd87b907990dc68f190ef1ae20f5a048c48709122fd2031c04b0155011e03180470121014e2a584ca808f01541a0804723ba35c48e78d1526a600ac1a783d706e20fe41ff805287af0f5c62a405380aa47740078d15239e35c4029834086e3122461e8da71919014e2918385052a326c64b8d051921011e02a834106e24774007802b009a01440238053069e10f41ea8475199a1e843888523052a4efc61e452398b232e465d83851a0a32da23acd2518c234841c28d051a3910f63e18799199a323414a8cb286e301541b891dc87af0a5462c437180a60144026834106e20e6c62a4371852a0e6c62c40d3873631d2048c0631ae210f4660406381220e5c04880630682134406983f519520f5401987c318a21e6466683571a59034e069837f1a85034e1c983631ab2358c6408439098246946568ca280c70d0402a839707260dfc1b880631a724f14069848b090a1a842ba859b0799034e26887b50f6e1bf43e0878f199a0f5c1ea832f007a034a1ebc40107ea034a031c4d109060c942a5938322ae15cc2bb858b0dd247bc009802b0096012465493630cca0cc41eb937b0bb232ec265851100c50f5e24484851aa2325c23b840117ed0dc663293f518d9034e260854b1a6e34749ac8c908123015468b809118be0e141cd8d0727ea343a048c0550682034c2b985770dd2166c28b848b090a0f343da87a323b24bac66b80911a0e47bc025804918a632c2048c48b090e02442a2837081a7122c24384850a7e152c2a68d0719ae02441b887a50f6e) (q (ReplayFast.packedGroup 6 0x244004800301ce1bac33384a50336111c2ea812d07aa106c587412d8baa13c48ee80110836466a073c0910012000c2f286b10916064c0c686ab0912039a08cc0910012000c2f286b10916064c0c686ab091211dc073c41b084e2fbc5628be107ba29aa069c47702310246004848b090a12245f5842109121214245800917d62b1c00186b5031a065c3558bf117ca17942118ee314d902060b9816e808301043c840538d3a15da023c6ef0dd217fa004c0030012191402380530dd217fc27584e50b81014e00180090c8a014c348860280a7014c0048003256a02041ea84eb0d1e4dba040c00900a64ad4023800309e2477c1eb85ff0d1e034a029c0090d7a121c244848500a6303c1a183c101862822029c05300121bac20b40538012014c2438489090a303c3788c1080a7106c0048003090e12143228c1c808f002435e86bb000617942ea805301021bc437c80470d6a121c0c686ab09122f349ed8c1081031214029848700121aec35e80030baa12240238c0e80a7020400486b90d7a000c2ea8053088e066c0d383c1091212141a1920f14050206004800300f71bc4375860280a7002400186910c8a180a023c343008e0f02004c003012201ec2ea800906860152004c00300f61754029809103ae00242f2818d0d56121404083b301ce4c3c0968ba514e61084603879505e7040c56640818906174c9ec8c3080f702440eb8009090a0d0419d893700f628d419e83730996187c21e834a80f712140eb8009000624dc1a0809109e2139417989f901860d0c1b083c100f602041f0433b864e0c94191833a8683075c0048487090a2ffa029c48703ae1214029800917fd014e0488053094e103429140538122014c0d383b7087a1b0c207844680a7024402986c506860f02029c483000602441a0834b06e60c9402983b909ee132a1dcc1d70012121449b40538906000c04883410696075c0048485126e014a1a0c5d5088e06940d480e70ba502460eb80090121075e20d81d7089a002400185e50d6a1ac424386ab09122fd423b8bfd06822fe42b0867b104e109440a862f17f50d0620d8009091227d467f8355227d075e20d91e9001212244fa4009890e122400483b90882075c56a847723d2261a0ebc00906820ee400185e503ae1b1423884a50336071c2a292bf088e17548cd8025146a13c428845458d6a121c0c681970d5612247718a7a8a23000c27583d483af11041dc800303ae13c4275851108ee0f52288c3b90682002435a8487031a065c3558489084e18a453d41d788820ee400181d7068b1a7c95b41d788820ee40048003090e120c2448345179a2434485847706e2075c1b984a50ba2132c0cf851107810d1635a83410d56000c2f28009077218bc40d878909060634244830f08e212948f4819f0342442c1e0834506aa171446585d3235645ca238c44107720024243848908ee28040e5923487730ee4220c341082f189c30180028773002424384850912303c33380030d3e1a741dc83d509e2477c1eb80d381a6358a1dcc1910baa129a1a0c341090a002424483b914fa10ac56843b980120d0456884850912000c56b8105027612242428943128a121c60786b10906064c0c686ab0772305c3338c27022630ac643863b0d9d0d06004834100050ee62f283dc8683109c2438489084a304453f8ad908de04141a08477094a326c0cd919d02310d062448ad914fe17943588193031a1aac1ee8c1a83af199c23b86cf03421292004c00903ae106c2438485084230720ebc0090836108c35a8487031a065c35584850c522a0a004c41b06820ee421e840f07720d0421e800907760dcc192861f0c2e1b0c0d784830006174c06181a7090a111c9d1842303ae21b426541d78006179435a818d032e1aac24284f109ca16f41b092e500de075c4b840098d86105c004443d835e06b424186cf0686106422083ba87731b241a081ad0772106400185d5064e0edc061841b090a0bcc3194341884210f41a0834b00060d0c1de83c108e212dc264860488e30c94001847101ce175421c8a3500a613de27883d488e3199c00181a508221a7c223443d8006108430143d587aa10f21f0c375064a04d401483e101cd10f627b8d0e87bb11c495789b887ab0e4c1cc8d16876b13942ff434b8b260d2c1e043418d6a121c0c681970d56121420d842308422a0c3148c1c80a70c94275805285e7000c27584f105e6350c1bf8d1685e70e0c1ca8d0682df05bc0144009834e0ed422540038682121c244848500120f540018c0f08420bca02ac3bb077a1b24023c1ad0831000e001804706820f7402a843d07760ef436281a7089501561ee80030b120eec00183dd0b121d14193800900aa12142a283df0c6721b451a458987aa011c1a08355069e344c1fd8cc31abd151624484850e8a280a29fc6670895148e1dd83bd0d8a4ab2253c443088a1b14959447582ea48f21eec00906820f54244848509162fac21085f317e10f56004800300aa0f542458487090a2f9449b8bff12720d0c19e885507be28d21eac009012312242428bf68013109420d8341090e12240048c110be602421b8c6eb07a90026001800906e20f7468383931a710f761bf83811a1d0dc6001804700aa129a004c4270836000c02380550682002423b83dd06e211d4253d0ef06b631c41c28d3e88eb) (ReplayFast.packedGroup 6 0x11442348461159511ae23581bb22d91cde34585748e5b1554172823286e72fcc1b947118a8e1524367470b84c60bac290470589c249222b7c58d0add1c062fa8a288df71aec8a546f1a316132c2a682648db34f4c0868a248d97151c2a692008d634af419b86b08d6f300c18a86ce8d6b0e2483446b1a21e098a355ca8f15463dfc2678f7c8d2317ec2fe84ca8d07067c132467b9ede090c839466f999e4b7a335ca152916269a332d2bd221d197e63d926922d118ce1ce8e0e87ab0f5474483d50c6639e230fc3950c3d18ce1ea83951cb517a602185e88c53055c089461f8706422a2f4c1570229174637780908a43153429045bd835a099a2c9cccf015d163e06180bd06f516262e080570aee15be37485c48a8b333c059452980ee297a291c6bb0d921712290ccb5045a026c13345198242445c99e44f78b16201a253c0c104cd12460dd8455093910ee311945c886f3fec1478ed486e70dcc7c0440588720faa17ec34301c10aa60e28b96853f0a7c1d1839d207d0a962a9843b06f90a7e14f8d71073a0a941a78f652086091c19f42a586b6412a14fc39d06ba36f214cc1f104cd0a36248927684ab49c4146424f88de4a92126c4eb0ae50926054928883170d94330816b1b3e05e43eb818b0f5e0eba0ebc4ef043504de09b862303e20af2038c05d0a0a01c464292dc832f065c54283c714d9065e1e28a6e832b478420287c70fc10626228836502f31274945843680ef25bc03b8a3280f30a4c7ae407780ee072403c821d0182099435e914b275a080c8ad407780f2292410f8a59266229dc1758a790c0617bc0ca84f70ad20bac53c82492662180c53b85ef0312510c81a80770da601e4510868310521d240bc81131daa08ec1478e371ff6298415f913108fe0a2423a84c122ad065653c8a750ac609b42ba903a8313288437c86f714e629d40dd856303ad060636a89b682f302a42b4824e80f3072403c915302f229dc301817914f217bc5198181149207240c4914b0dee29d42b1826d20763f5c2a6874283130afc03c41818f6601e20bcc07902471bb457c4079839228841808891112a295403c8a790dda28cc0918a752886044c1758a5902ce09f416b87750eee1dac3a792bb14e212440bc82a7054a065408d81e9238a2924099933114ee06040c486cf0c3e186c8e685bf0a2e082c143827d1f923f641218b9f0eb906262bd805704a90606345852882f32954307933114ed048e9988a3314aa0bf45108893111e29dc30786db02f229640b3827d05ae1dd43b987610ed64d0c66981e9032e048c0c085170a32146c0448c2f042a29a40f08d710b020a6414b86b70bd2042c32f87ed0e5a1c2c3c6870500ea0cbc662826d1b69060653b8a5502f2296413e8a2102ce28cc16b87750ed6334c0c487770e921de439188150db6183c31680a90aca093414a817a82f301e41758a7880f328cc124852114ea1b5452a81c914420c0444888950ac605e41368a492662030453b80570c1e04b42f7826714b207a48c68683104e1dac1548189031e129c0c08079135509262398a2082f329542908a750cea4cc453b81790226180c2f7812d1daa3f5c52c828f05ba3fea0bcca770ac6288412487470e921d8441485630cea17bc14f8603220640ec7ae817926ca38da290c6750dee510c27b933105ea044c53b86030bde3b547eb82dd1ff60a3c7ae820903fa082c6b88dbb1f5e40e480b851180b6134c38644f78dee2884998805714ee17bc27b933f0b86171422685590a2e273a27bca77075629ca253c11b024a06cc2488a70826708ac04d813289072a2455444718b1e03821ebc3d71d1a397c1ca8e7c8883405c71b8397205510f61f5930e882f05140de929a87c30c841348b6887bb0e6c1cc8e5c87af0f5c1cb83a321c10f5e855839d21310f561ea8397074643721ead0a7073a42521dcc1bd174d0ede29c85c087670ecc7218e4706fe39121d9c3b320ba0e1482d43b3872e274a09ec39502790dce0f08bf317750d2e2698ab286830e5c1d18f9485f3131425b856e84d3130c25a856e8363077413441ab860e1bd42c686ce834746f42df413d865220bc1cb83931d09038e0de89708003038c62682f913ee35240008cbd0d9606c435f81a319ce17142d781ff04120224133914b0e0e2692071c001197a0be40d5802f068201bc07189f7027a352436581b10d7e068c247849319ce171406e85af13de21c443a807114161c2c38886fb0ffa0db48c2834b1a75002e0ea800a80030be44fb84d5000235242d78ce6867b0f2c59042f986e60d6c6884001867a0dcc6888d4d1a760be409e851f0fea1ff437e873703c6348c0008c4d06a6349c3fb83ad1a910dce249833d091e0dcc8b18d3a86e70dfc6a4434ba7fa359219ecc6f067a34ec1c28d4886831244249805b00ba4e4219ed3fd1aca0e8ca118d1085f30be41a08d6d067a0d0666d823519cd0cf66b48295193a339c1208c6f012e0cee02480b285f335941218ce681c703940718cf5283a354a16cc6d905f21e0c711878083af1b5c39e419383263b9c1fa8ede832710041fb9050831b135469192690a4105ce6bf81e2825b09f4307865d025a26420b7c6f70b7d04b63b3877105b104660ce914a81cf0c1c2ca86ce812346f42e24009837647f2001c48b0006002424380910912106c5f440038232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130c25e8325015e08cc473882112560d94a58847b043e3f9a242c60d0c1e1dda235c3210646223a21ac5810b06205c3d087d6831311ac43b8189086a21ac4378661090e1e843e382fb01b611441e584970fce12143f9858310991216306860f0fb506263e38189015e12142c0849083131f1c0c48491831621aa235c7c708d610d424880af018206240c58935129a22e423083c50382059c7da924b1136029c91644918f8e12142c0818b129a22e43a788ce890b25544a788e9078a12420c5c48508a20f140c5448585f6036c41689b312710626357858112aa253c0e083c502d6062221ac7c705f6036c491892b125a249c24284350796113c3308817092e183c3f187e70fe620542c188e1015e3dec2ce91f681b721fc393895706460c9406d847b12a21ebc67f9335125d1ebe45e80db12a205a43d7872712ae24f423088dc81b71ebc06d88bd0e4e255c49e8461064a0c9c23a853f02ca236446ec7c70011236648187af0e4e255c45e81bb10fe24f4230832319fe24bc1e2924c8f5f22f426384b5098612f405488d881b71c9c4ab88bd037621fc49e846106460c94193895f090212a446e87df0fc233fc3e9871d125e1ebc4a88475257e240c0cd81a723e6029c06d48ef864a0c9c240844291db0c84193909108024352475cf2307ea3bfa452c32106463c3c1fa8efa8ef30c8c19283271e223c6c1d68f0a8e4f1de449e841b1292109c4528821125e009c00a8325064e22f408881050e4e21c457689508e4f1de421388a5117a06dc43f933f064a0c9c4af847f08ea240c0b38726915b107c08847278ef2208449788ad11d602ec17f848b127a109c20d88a512921c9c4dc47798ef221fa472c3f51cf91de63bc895f10e225444ad893d06460c941938745125e0f1c1b290b907a2106c4a4477992b624f426384b506420c8c19283270cea15842ff82690ef21d1449783c721c2425c1fa90d28ef319d43bc83e091bb131c25a85ff11b9237e1928327268d23764ad893d06420c9c4af826908da158487190a307ea439a465c1bf28c1219e492846b10cd0f0e19183250785226636e8898918b475424d48b18dda510a406c80d10791e8e19183270c1a1e8a448ce8f1d660a447604875a8e221d2445cfcb1e9e08f480248759f963d3c11d8e2690b7030414c482d86460c9c306860f105920d62ad8b68902f0c8c19388ef261e24923edc323064e1f6a406c46b11191e8e30787a28faf0c8c19388dd261e23923ddc323064e183430787ba8fab26043f043c381860f0a2dbc6e304de16da3dac5810b0624ac3d088e68f5f0d948a047ab89c2078a0f7c50503dd1e8e47b930f12951a062ac8ac2885f09b4217449188a249f2127c85b049e11ae19183250e89093e340891308d624841928327106a124448784750f7223e4458844d121206ec24c87e10e3a093a248c681106a241c48980af11be11441b28da30f561ea43ea87df1162205c35284908d03216c2358921004e00541918325064e21c44878427083624243a2888b022224344838af3116114fe19283270a7d11ae45886810f461a0433a846b04d2208448387af12120c9c192847511f202bc46f8585091611cc3da8b0c88d711ac340c7d7122606ec36b8473015e237c1928327120e20d424e87df0fc21ea438e880d1b4649cc487847511f247cc1c886808faf0c8c192874510b51ebe48784730cea02bc46f836522821f5c3d78da3078e216c48b847f267d11ae33a802306420054192846b122e1bd45b480ad267e17042e18023002a0c941908b69015a11fc3628325064e112c1af827e90430c8c192879a88d70c8c192885b08d61d14483446b815e237c2c186d508e60c94193848b241a243c23a88f903022084476934e815f1e8405788751122241c45889210916231448b85810daa232c47c865d08e615840c083c7104211ac9a7891311db1ed43d148cb90ea02bc4488921118a245c3d0890711620c941938475241a243a462c0af10ea224445888ad122606ec8fc821d12420c9419388cb222a23e423a890f29122312465c0af112222b43d08834915b1634328412d917e04b4456489385ba1bea448c55b22e121d6057887505d6008c060924f0dda510c101855b225d21d643a890f0f722156350885490eb2154350887512261e8448383252669223e044836090eb1e844838871121e0d944588027002a0c941938909084e106c4458111121a0414573487188ee1ee242ac02306420054192885181662da2057c85b179612d400a8023098615cc057882887c30c941f046fb838a0b0409586fb0571190e160812b0c8521263508b68905b23cc987894490530c841928b6890370d9449147f782ce4b5a3edc851261e219a3ecc46510811f1e3e389570dc2256a3e3c6db0dba25523e1c56120511efe192893112a64cd44ac47bd871242ea3ddc8ad261e22da3dcc325064e4fca3dbc58113fd1ed619183270c1e1834476930f12191e961fa90b88f47109448f47a18b2e0c8c19280cd07851e761fc8f028f37162c1dd4799909209ac426479186420c94412478da66a248a3c0c323064e047c09087768ef3008c00a80ae8eef23c49878932833b0b0c30c82b9033a454a2eec5dd07c91a562f78c128d131a5434486ce8eeb1a2c5f1474f82ce11a405480088e8f06ec22a91ac8e873c8c1fb90d48e7b) (ReplayFast.packedGroup 6 0x62423f802306420054192918702ca4cfc1bf80ad1cb10626004817f0352131c25a85ff030203dc410812d01b60c841928327031611d423c87bf02ca17b41bf90a482ff060407b8821025a0c94193817f0312062c23a847a831723fc1e288fa831305fc07b8009098e0c8419283270312062c1cb855b16a639ac9d183f51ce5062e0c481810dd20c84192818b2016015c2e1418b864a0c840c48327210e05fc00484c7004e00549d1908f07f2071c77e418981ee21c40bf8181104200242638027064200541918325064e0dfc1c2855b16a6394472b93a3075a397c49383f907a237ac456892482ff062407b818100460c8400a8325230e05fc99f80ad1cda0dfc72c417f81ee0c841929187031205fc1bf855b1cb105fe3dc818101ee208411983c5124e06240048027002a0c9419390c302fe0f440c589248467060441087b9031200240138015129a24ac1e188df02fe25140c5c423022105961908325064e422486183f5219103de07b8009098e12d40c5860502c9062e1908325064e1e948424165864a430207bc009025a036c2638027096a0c8400a8325064e059407b847510e217fc48285ed213243541fb81c71e4503de0b281811042002406d84c7096a03dc2ff818b0bda08cc011801508fe4cfc056423386420bec134418b92a60d9449840f782ca002426380f70ab620a411993a306ca22e40c588ce8467060441088b30012131c41493a31192062e054826881ef060499f81890012009c0118321002a0c94056824901ee1a7408b83e107ea1e720c4c009089a115c23781a90f7222e20b2c00902ca11340c587b9035105960968325064e08cc23a88ff03120c9c19281648313036c0968327064a08cc23a88ff0dba002426384b5064217fc47789050cb217b40c4909887c342941c58e86846711ec00480db098e009c25a8321002a0c9c11943c3929a0d944954339864a0c9c862837f21a90bee1c5909884d30c841938486835306a423688be84930c8419283272186426c1c58e7e838f109c088416588ea14fc0b2812d115e0024a3b80da8317118422b894c830312d42618321064a15cc41a400981b6060436f8327064a04b447e8475126a233445a816908ba02a40c5800904d6015c43189390ca2238a0c5c16908ba09220c0c181127e04b447e818385d6093a0c0c183025a23f426384b50cea17fc0c08327064a11d449a845b0046005423f83c307c202b499f826917ae439a0c1c12d11fa19d4193832508ea11e426384b50cea17fc1938325025a23f423a893508b62f5c0c141818ad22332096c181025a22d20c4c46706fe0e243ea8b6c830712d42618321064a0ce20b5d27f236a423c1c88e5e825b036c0b58181025a060c23680db0bda131c25a816b0bfe009c1908015064e062408b91b28313107c1918327261e060c23680db0da619740c082fb031222dc244818b0fde15ec2508491247222ea0c4c1c706460c9c987818308da036c2f686d302d6009c477842d0c86093c0c48bdf128a209c40a9306883f036c0c087ba838f060c23680db0bda131c25a816b0bfe130c1908325038e0ce686490a5071215dc87341c782d611fa0c5c5ed0da64a9a0c4c65d0382270a0c1c18102d622fa0c0c1c70cba05ac0c5847f0352131c25a85ff01b6008c00a8339126a06241e183e1015a060c99f8723127620ac0c043e1864a0f84736882110350f0e05383e1267e218a0c4c1c701b61b4c0b38939037620dc33e8559014e062219cc6d306420c9419385ed21924394852867f07160fdc469882a838f05ac0c5847f03520bec06d87a312a60ce44ac86dd11321dec3ef857b0fa6367c49883c3038d0ce649f8953004e00541938427022222a408284590836252a0d4c47308de24fa0c5c18b004600541928327083e06a4361844b067202cc67e441f864a0c9c35c84a1088506a619283270352112c362833902d6008c00a80b3083d060e06d86d302d6060c5eb867f104e2054317810d0909107e1f092a301b10ce626384b502d617fc06d8023064200541918325015a0f8441088631106217c2f68e6721060e2c1cb90c08353062c0cd84a50046005419c80ad0352123c26384b502d617fc190843f0d9e2f5c02b8440867305ac25a84c30aee06a40c5848f083e10fc367849724460ce224bcb5704fd107e0cd84a5031705ac24088ef257e1b0c0e38323034a0c9c20c818b0859071e0118015015a06242ac816b01b621bc36e81bb106e220a0c4c16b09021e420b5c55b031205ac67e853e8317069c90a41899082218c0b5853f02ca21c406d947710dd05fe1908325064e422486183f71e2505ae0c581890dd60c8c1928855094a47a40cf81c7077a210495b8863049e117406d84c7096a130c25e816b0fa2225c46f888c82d7093c0dc80db0dbe05ac20f830d0f0e1c8c3be817f1b3e0414446448581b60c8c193848489230c8c192857b0b020eec45944879caa239473a418b80460c8400a832510a2062c25a84c30ae5062e49a80db119e2084493832106460c9445c855b01522da434e85f31ccd062606d8189129a233c36e874f1171062606d84c7004e12d41908015064e062436e8451031611ec119c605022e4b520c5c8cd0e9e22d20c4c1890466036c36f82d30046130c410892b03161614473823123f221ba119c93908ae0b4c26384b50046)) (q (ReplayFast.packedGroup 6 0xcc60048330834700240d1408180120202048c0090121149600485248ad300245d5455b8012184a29fc009184d14de0048a348997002466544c780123322261c009266d12f6004918a896b00248e644a1801246f224bc009103d1246004916a8913002489644858012457223cc009220111ae00490fe826b002409a4029801200a222cc00909950a9e0b38103036e183c08f827d054e1db43b487230ebe1dcc0bd829704760b5a228d42b1429113e22782351c3d113e7a382371c0510d621a90fc8883378c14a8e24887f096c52144358482090c746442f85223eba03cc0791e99107e0ef81d903b60a5479b44178d8a17121f0c5830b6d0dde36f8376830705b40c1434b807e1eaa160c4e106950aa616082a881c7070407141ab891a06aa1e8c6e517050f0e04b8c0286931b4c392433988a20d22193ca5701c10c962ea8d9a864711bc59443218dbe3dea035d17300d50c2e52d8f5485f7246403042f98186442a0c5c08b0315045e0128013022d0bc6030826b10ad085e29d82148363227448881bf1111067613086bd033e452a0c5c1d903b6062a030c19d00c252b40d882f110e5018610b819d03b60774a56934b04c21b2435e819f00c2213c17c9237264620ec083887a85f3516c42b4217842e0674a56886c85e3076c0ee911c856f2ec417641b1842e06740d882b710d90b0e8fb82b787922172134c30b0b65093e43087531075092626484b70c0d08ce1e3885c836303342cb81b0842f0674a5681db03ba44749a586bd04c2067c25288ab03b2085c23b82f9162e211210bc013096e47740ce94ad03b607749a586bd04c2067c2648b4f094a22ac424847e83db3b4c7ad828f1ff1071e0ec81dd11562c5a0d4c1c1079627a20ceca23243a212a0c5c2cf0a7a085a08cc2b7056a1aec08c401d82ea00720c4c6652759060e14082e8830318e432286ce82ff0264912416589c2134c7ac4145a05604b67658125852a3d52057c0af16aa03de80f837f202102be80e9025070e4032013c5370b162e1a00ec1df03ba19cc17440158896111433384808013002421580f7003a227c00a945b049e0024998883c803b03dc092801d004e02bc127812d037e1b840a2811f024210d421787d6828b00540df800928c204249988862825b03dc01380af024a0074473826d0339009e00a8125003a09c4a2d81bd0f6a279a00ac009085600242128027002a21ba013c01502ca218c3ec8188802b007407b80270792005444f402781ee0c8c1928745125605940c48923089a113c0c18926802b00740048027002a0c8c1e48115127204240968779075a3bac32688a4824b0024013801502ca06042268425085604540c58125128a24cc0c48109035104960c5801500120604092842b004e04542128327064a11d41908323024205fc47f8939021206a40e384830caa0d840378233028a093c38982c30ece07b4479423393be00720e3c01d0012131c25a864d0c92181c34d8ef50b463bda0d4c00906420c9c78d8eef0c9a23aa0bfc18b001205940c0842b089a00740c4817f23aa3a7a0c5c0090856131c25a84c3097a22120bfc32106464c240bf9282824b00242128165003a00240138321002a0c8c1928327024a25144a6842b1272045444f810907a21de47788f1b1256195432683bb06c23c9ca1e806f0b5e16ac20b824e824b060422681650012131c01384b509860c8425e801506460c9c2158115031205fc1b0806f024a225444b889b101a0f443bc906d0c9a23b20c4c01d06460c941e4880d10ce062443187451245062600e86e1037e04840848d2a830305940c08183864e0c9495f819b0f7211d4004932305e1060600484c7004e12d426184bd002a0604212842b022a06240c189451266225c4a0844f02123c720c4c01d079621ba0c1c015004e00242158115084a0c8419181831272225449a8451024a41bc0378aae830700740c183d1129a2cf444d418386420c9c84890cf07fa3c6a0c0c00908560c8c19287450012009c1908015064e0454212818101120d8432486550905060619289390f1a24d2096c00906420c941938f111dfa3bb41fa864d1e31049600e86e124aa4884084878081b70b2c29c8212803b0604004842b084a059409684c7004e00541448115003a23d44a3893b12aa228409281090316231c127895d0596060c76b827d120100760c0812d003a12f40d481fb001210ac212853d096a00540ce80db049e0b2c2bc821281b7036c0c4419d802a009c08a800906420c9c0ce41a996e600220cec89f12722834084864d1d890606004818116e606740c080db0f31067600481810a7a04b400e84bd002a02bc12781fb0596084c5c681e7287904b600482c70259062e0048425127625540848f89062104b609681810316036e06d80088317002430c925b0f320624212886e83133e643ec886283030604044887683030c8c00483210a7a0d82096c12d02ff14f4004412d849e002409686f30c32005432b81e7043504b6004824f0de61864263802706be195c09684c7096a060c303416588420022096c28b033903de212800881b714e423540238dae4782004c12d01b6131c01384b5064200541918325064e00240c080f7104205fc2ff8189004611d448288fb0bda420c1bf8339084e0fdc0888f18804700240c080f7098e12d40bf85ff0352) (ReplayFast.packedGroup 6 0x196e19281fa8ca32dac1368bda8c7f13ac2bb463d801a01245cb81fa886f03b40144079886e01e231bc637021204344b0463792de18b608189848be317c470484cf1c0d17c626a84db1d1117ae24286a28ba317445dc45e19eba43ec81d45d99496291c81445d39c0a4c047ab4437852a10da2e5c9e12031171e7ab8fd3047a40ca2ddc76f263640122dac54d1341161600f859c861702e4185444fa452029c2278f5504763f422c1c3590511159e19884488ac70d8c17b416d82e205b4014455d89c64dba2a9ce29201a0e148054541a2aa14c6520902106fe405228cc19f24890aee57c82bf0422334435d917b05751436a3a913b0621140e1fc8dd289eb13449bc40f981f217849f2433d878e0cf2264c4dd23a51316021848c87f713142648f2907f63c02264c3ef07e23c1a262ca1f1e5912fe22a809f0365125e30c949289270dec1bc8553088d124627184970a590006000850c830300040c0448f80022f72246c0012219122e000871088bf0004344445580021ada229c0010c7910ee00093ea82670004099425580020952073c00101cd03ce00080f2812b000404a442f8002176220fc0010ba50f860008c0c86db00045cd4365800233521b1c0011b8d0d660009270864b00048cf42ff800218fa17dc00109210bc6000863685b700042dd42d98002171a161c0010d9d06ce00081b2854f009c97842698d8e12c48bd424f89761812124d4a51475045e6b883608003045ca09800083a313ac0e84233803e08c20f5c04301164dca0e8c54d0d3a15c20c5c121119505a626084b30ae5046e34e8574822f045c08d8381070e342c0b4811702360e3c1c091cf18d1045e9fe81168237062c08d8d350736473c63341b189da15ca0c5cd09072634d20b4c1170237046c1cc838d1a69046e6a283811a9d045e247849322c6045c1cc83a518d1045e63b839b1a9d042e06183590781036e0de85a712da047c0f48517268241c2055c47723d101d63b282950e1d009e24a89d8803713d4936400b81da320a001c0030016009c00181d903b6006c29d8982804b0e9480a401b804a002c001801b25020b4200dc01b0005009600580030b16077c0ec81db0876009403a853b243e170410a86d10d761ba437a855900de16640d8811b035a0f0419a80ab1236490445140ab8156242c28c88888157490416c88a680eb077c0ed818a804b000c940800a803b0a5476b4003846621cc08b887b0db607640ed8169004a215c001821500de007404582d0803b077c0ed843b058a2194929883a800721cc0b48233022e21ec0128857281e1e144028783102a1dfc085801d0db601842c181df03b6145c10780db04d20f84001807508763644432407590f620e403082ff03a2213c168860f03d604ec3f7862d00ea15042e585f118ad009615f82c9109e20ec012888105d6211442982a7107d009608581df004a076400985ef01563d72119c88706be448a10fc43b05a1062e16291ba82f33fd481582911ea9045e0c58116803b077c0ec81db0039045e085811705f6077c01281d9002605e47ae8f4d0526043c74841c7896e13142b9417981560a4414a810f1d85036e0ef81d901b505a6030887304da211208bc2cb0a7a448a085c2490d3a071c42240db9b324b3c6d8401d9f4a10bc79a401b8a76448a005c83f00160074440801b10e6018426481df004a076425b81db03ba004c06d934910f6180441d810f0bde040c08588d11121002e41f8857003a220442e800b078a21b4213824e803b218442e800b004a12dc01084c500260dec8ee83c510da0dc4213883f11560444434883b020a11bc5a983650d423c4a00dc23300170074005801b00c22174440811710ae0bac41f884510a606ec136821f24de1d443f38f44822f217400d80610016160c13782c30622070450887870f620e34939401d8016006c030883f10461f9440288311089006e41f806104a2002c2cd84bf0042006c067801d10ba21b4429884502ce1234030858304da2dd410f88810a6249bc37583630e9a1d2c3b9877f10020b6c90386a50cb2198442b85b510d20c040e6855908ee110c36786a3081e0c92085c1df03b2040c080ced51d860a4474840bb84fa040c76140ab821e10da00ec00b003a166c03081d900420774009888105d602ac42282fb10ae1a0476d401d8016007436a806110d2211432d845f0ac6200c418400b8ca2045c03082ff107e217441c886d10a606ec24580bb0b0a0074434816908aa211417882eb1102208c36b84530cb625a496187df02f21d1c2b3855d0fde17ac20f836d02160404281800a85e30bc48fb88568ca3076401081dd002602ac328811700c220fc42e886d108a06ec0b3821f24de1d443a687e70ee64964352849e822f21cc08b81dd03b2008400980ab0cba2b94422465d8dea077c0ee85590d161a8425292b7036a066c174884500c220fc42e88530d52215a328c44f1089045e26484b70c0e077c0ec811728f1191627286068aaf028c2ab822e8c87160413889e68c5f032c014417982d206ec0bc461389aa00c42f6c05d23324eea1edc0e507b517465d0896d17e10c8636f83210c1e1cfa095c6bf0d7a4d8c0d986c1025611ac66781fa8b871b2435e86568b6f1cec0f7450d8a1a2e62004c0090ba116ce00486f08b570024348459d80124b02020c0090081))) (q (q (ReplayFast.packedGroup 6 0xbb4113808d1ae207f425fc6b116d10f8e12880610af212c40038585046104de3c88e4e81cf1d44033846b05da0bdc16e822905c60b9409b800d002201140f283e30432165416880e7097d1656128806111b610fc02b85bd057912fe1288061060e0b443b2855b04ba12f461a85e30b2a26f40d943e380ce04dc0f28751011a0bb411482dd05ee0944030830703d207d40f8825b0f3212fc340413780ce1d4404682ed05ca0b8c11382dd08d615e42798799026e1ac4387413780ce15e400384f30f32099c0d6825100c2167425982f708d6086495880fb060e1d9416882bd026e46c421683e527420f8a3ccc46b00ce07f472781130f231884149903d048a38e23a8c06701821cdc3a8804b01b11e36349841e8ef337841228eac8ea3019c06087370af2036400385448e6f01140ff87510af11c3e1ae8b688d7f0fdc2008e80897f1b9c375870f0cd612fc35f89c08e4f37ac6fc83f51be11b5634c82c28d071e9c78b466f9bd637dc1c48dec8c4337a41228ef68b5b3f1c1228e148b2b128c0e7442f885e1892235c46b00ce13bc12880610af2003c2d685750d2e18742ca8683229518760fe82cb00ae098a2d6c72705d632d211bcde9046e3ad2235c067252a019c277825100c20c1c2358595043207c42bc80110b5a09940d382ed05ee1a5c2c18bb08b5b13bc9f7446b80ce1b549ff84ef03fa16b46b8846b11b60b3c38785750d161a8434e8b9502120fec89893ef28dd11ae27781af80ae06ba21fc6210c3a116207cc25100c20c1c11382e308d606ca033c0f900ce10fc3b745f7931e42da07cc067087e03e416485f70c6e044c344443f8bee02c2195c85910f103e619580f900ce1dba195c5f7087e0b3c07c80670655057e1e5938c81cf1b9c12880610c76039c2d540f98bee057c21f80f904a201843378007097a170c2fd82f681f317dc07c815e887f17dc0af808b0e1e019c21f8e33149616bc08993d30d1110fe02b815f0bee19ba195c70f172a4ac4084868882bf0854033815f1bf6096421f81f1043637ec18382f705da19a43bc415f80ce17dc10a821b03e2057c167911b0e1e07a421284210e6e2e540df810928fa521ca2c87130e2e1d9c3c1878b13824ccc5e7415f842a07cc0f881f5043617dc02b8ccf0656057a35fd31f0ece204439487371ef61afc5ce4737941e09c44f145f7811217da392d06704863db203fc07f01651c4626086248bef456c10a80670bee001c21f90ef042a17dc02b825b03ea1c422fbc5f701b11b0633487648d1327146ef82451d41191e31d8647058517de90083c3042a07c410d80c1060e1de417645ed98162b3c6028431180113e654284f918450fc62d383f107f5169e85590cd070e439a1f8c40107fe428a033c3f106ba019a290c52104c511262a6845887e3019c1f884490e6e0944030859506ae4bb42cfcbd1076511261f8806701160224224863702263a4c1208de88893015c033820304c6148422482eb0ae9164e1488e3a8893015c033820304c6148416e8267035a0fc404580890cd61c3c16882bd0c3a45e408994a71729110635082f687e3019c044808304a201841f885950b250fc604480f984063f12033c06709da1a2410a81f504361b0422482cb059e1c3c2ba86a10d3a167c609844f069e4ac45ca8d77021217dc2d380f908823a6c1f88e9c888308d412084408b4f32946c385ed1955167e1288061060e153412d872488931b0410a81f1060e015c2ba868b0d2e1a8434e82c30c16169c8b982651826069c0cf878d05d62f44224844f094a4bbc9c686db0b3e0f2c4e489d5265228223c6c66b0d9717cc5ca45a789da4fba25fc2710b4d10569ce828d1825019e10d878d05961b2c344821503e207d4033428d8146259c4fe40a38bea17cc50c406780ae0c541288061060e0d8405180cd04b2019c227841b08264bbc24582c3051a1a2c27589671825028e1b0830704ca10548e483bf2572028c175845517b2459220ac3610626105420984be8f1b08540f981f103ea086c0af8737860e1904329848b0e6e2914161415f82be0b423bec30704ca10ec3bdc2e3013e32d20afc307030a1df40af8151019a4ae417181b28d971a24060912f01ae1b2c10a81f104360c1c2b98575000e1a2c3bb46898ef613b436086888f0321f45ce477b84361dec16580570f0202c23c2d3d30db201da3c0d40d24011dee10a81f303e207d410d877b0ef91dfe345869705851dee12d877a8efb45cc388818505a11dee66781f1060e0f0c65a82590ef30b8c3bbc43b05a21d96320865305851d460038266835f4fbc13141a1834206bc06e474f84d62ac2331c5770cc611623a6c55b0cad1d2e0a6815503651d1e5df8578882b10541b0473f86c21034216473ba21e2da2357c04b225119f693a826d0cf916562ca86ae8e4f13bc8b247258d4a15c2388c361084201aa387c96b04e225ca378ceb71d7a0e1c75c4015802a11ea36ac4ef0d211b4e36186b90cad1b3e21586248d831b2c0d846bf8b5e279235bc40d23911abe36486bd000e015c2a38e970b56195a2d3c5a713950476275811c8d5313b42bb46a58ab60bea146c571182a1164376828c8d231b2c2b9468986562ce46674681883e116233fc0890e0d19f602d85010066134c9dc466185564e2232ec05b0a024ee20aec4e327dd053e0a7815d0365) (ReplayFast.packedGroup 6 0x16542e7833902ce26347f189d682f708ac116800f096215e20b3c26d12f626b40db80a902ce09f40bd871f0e361d843b8829705af08d416b4339a70a272a073c06301ce086c6b883390431039e03186d10daa0bd42ba82b100d20c04189831505960f8c02b84511ae207f424b85ef01cd1b5650b826d137d1b4615880d88d974f4c36c8a748b9f25cc13689648b2b173c365410f85961d32074c04f24da500c08784b1003e03a4075822f0b2a0ba2365d48512e50f8e15880690602018c10a8dfb05c60b940da42a985520f8c37d45cf84da441a24bc41f22f90ac615880b085771bcc24b42b18b9e01a4180806303921b2c025917b15f20aec25886b90dda1b1ca3480b305ea025415882e88d9701a42e786b1857e086a2e7c0690602018c2e7804d0d624c44678821504360c4c1f084af23b91ac603481c90b9e01345118a61098603722e7c5cf01611a060818aaa8b9f01a434085ce8bdb17b413686b08d872e2c5588b8508622e42358cb7b15562dfc2188b788d03012c0e483010cfb0ea4338c0950165033e00f80ce8ca3107c30284af0c49173e03185ad842a0ce69c48360861b09c4136867d0ca22d9c2188b6480d3018c383806901b109ee15982ad043108e634586970ce106d619283e082eb124c412406980d245ec00384b300c64d94025946902ea08649b182f703c2076405385cf0e0e298405982ed0472130c04c8669176209ec15882b3012a18741618ce31f8206d40e5920b0da20194005833927a60c3219cc27104da19f41b78b6706722d922d3c5ad178e09ac5be417580d2012ca3480630b4e0b14182917b000e33c49b282f70b9e0bb405987f117620264156861d0d0205d2357c67d0e9e2b0233ec27104da2a9a186d47d052e1d8c3b087230e321e0c46a830d1581169e034917b09660bdc02585cf28d208e61768a6105122ec20bac6f104722f52034c0630e0e085410d82f70cfa4d8c2e78069055e0b1416382ab00ae0bb430e866905d2060c0cd817102ea51a4641923506f201341958f75046a090ca4c406980c61c1c10a821b05ee19f49b185cf05da19a497c8a6103f6066425c84bb0a260c949f2861d0d261b9c17482d102e251a4034837b009201347ba832b04860a542d346a597a61942340c065192609c49e9467da6c6018c3458697064a211c338d363055e0b1c02b82c28b9f018c38385cf01b1187634686d48b7b4e1c0cf85bc8b9f018c17b809704560f0ca0c936b0d8e12c48bd821504361c1c25c82e30b9e0abc16186930dd60b1416e855705f21fc40598ca528f201341b785af06e609ac1c994491715173e0fd80bf0eed170e0c883e48b7b2bd425c83e08b5b09c41368b608b3f10fc16145958d860b8415c45918bde10d22afcf731ebe0a4c74941d583aa0d8225ac04d06c10756210880680c7018c2c6925f03a90bbea238f4283ab0754031856f05dd11ae1fe83fa86b30fec20091b283ab018c0ea911d03ea46040d3858d04a2018418382f70dd22ec48e883590969064e1b98f7907f60a3c0c941d583aa15bc03141d580c6163492f846b00c6075402287468a3f130411841d580c6170423580830112147c109825903aa193c031858d06ae45142cf451f88d6018c2c682ef05ba022c1019113035a171435d86ef0b320b42266c1bf0e0111ae031856f08d5120e17282ee88d7018c2e0846b09de4fc2235c0630b1a497c10a8259043607c4031846b05a2163424186e90efa4742241c21504b2086c0f8806308d60b4418382ef05c610ea235c1f50b1a0c1c9a2854d08d60bbc172876488d716341288061060e15b435241d589da4fc2051d2b92391019e0df896a80c7019c05181d500c50c667ef823920fd089e11c8eb483ab01140ff8263000e15e2031c0a308d6019c128806103aa187410c81f500c64c8c0cd819f04ca001c2e184bd044e460c17a4063848a015c13281a7033e03148a580630d721bb417a82e9063214641f1c04f0c110c66a0185bc848b480435e944283ab019c6b880a308d60c1c17682f70cd20754954821903ea089c9008265034e0314174913100c60c6412286e70b0603b42418b948633460c91381e6848b19ac3658e4e844f094403080570b2216ac2e141d580ce35c4051846b03fa4eb413086af018a12fa09bc67108b1039e2d680e7048a165487440e79cbe3a2c33e8d828147039c23580671ae204dc1138219008a1cdc2bc83e3033e030426684f305d60b74991808d1c9e028c0ea82451f62418c83d850100720cbc3c786ff1e92147a0eace0d1c72390c7258e4d03aa14042e783190b4a147c3fa855f0fd9089e1138067026e35c4235824520c60e5c839422780ce039c0ff825b044e023409b8d7108d6390c72683951c8d16f631b862081f348dc0e280f90dda0bd2113d12f0096151209bc0e70596015c03381fd094e0b24104846b044e09140468d71022618dc3bc81371b2619f478245959f8e42ac33e8ddc844f039c164806703fa0b2c02b84a708d635c4104808d022618dc113458589721c42113c7791bea35d433e8dea83cb27ac1e489f8826f37d41228f2e81cf1d440338d7108d60bb40468227097e019c23587510b0a0bb411482dd011a0bdc1288061060e07d412d80e7009e079422c878d026d039e12c806708d61d44073858505da0b74046857901f213cc0aa81368b0b)) (q (ReplayFast.packedGroup 6 0x1a2121c1cf002e0d1c0c992370dda1ae4085800709d249b48d4800709d2005c36a84510af20bd42f7800f1c9e0cb49cd92128327042c3b781cf0216001c274926d002e04ae2ca86208217005c0e78347000e042c10582c9223604ac2ca832a8257005c88d8451068e1b1c9ad84b109820bac30085950daa17bc4c4410b802e073c1a38003000e042c0e2923701f2142c31e93110256024c91285188217073c00380f90402061c00b8451068e193c363935b009212c426082eb0b2a1b5430085ef1df103e61088cd122f503560ad8210817301a41084085802e02c2031d13100c5005e00b80850326001a00bc01728861aec45881c9198e001c9988057010a042c05c852b01120ec406a8575017e043c17a8dfb09560842042c0b9002e001c024822d048602141648887042209ac16480c101f20912135c1c906023f0413f84c300d203b437d42438fe202e20c9c20f01b102e605c921c821744bc10384a68173005c05c8085059209aa05cc01704e20c540e780b919be02e40e780172662015c0038271040a129c15f820b0326042c1954193862a0c041e1809708aa1b1c1b284c108361892085c78504da042c3408076821704240868a1c817302e400b81c92662015c00381cf04e2083c08593a50a56138c10284a7057e0c5410580a706020d6c13f8a610aea288c2b981690b061a8434e85670916189420781930bd902e60e780172662015c0038271040a129c15f831504160724180824306560ae4247853502160d5405c82bb05ae065a177c4dd09c2293c7d142d7885a4f4c203826d0b5201d42fb42bb883e181215cc017266209c4003820b057e015c10284a7039e090c18a820f060214ac29a827f14c2288c2c1813785d219b409b42a989ca107c3004243862a029c02b8301000e0f0c04b84550d8e4d6c2ab82e306ca12c426082eb0c0218941ad840f089611f42f68f7904860fc2138c00704e2005c9988057094e081c8ad4271811208e400b88b10392331c138935b0aea061a138c017116207246638575002e08e410894430d760724180800704fe0ea403482b905ba061a087c4e924d9005e00b8b27000e09c41028017059e015c25381cf2726029c35784270b4e043c394810d08ca25fc8db4271802e09c49b18049038605343384271802e0214135c5191f81096e6558373286e361a034c50b07c1005e044801701b101962458572802f019400384e3039e1a44044825b000e019427181cf002e1954108849126c62ce42294017839e0194053800709c601a402b852b06aa09fc07093a50aea1a5c35091e90ace005a12dc065000e138c8bd40658112019406c41eba6d6096a032c0070a7a0194911800700ca015c25381f1040a08040f49201039e0e9c1aa92ed221e07ac0cb867a83d7001c28b867b0e4a0dbc0f58271004e1b948888a4c80cb001c29e806484b70f0ca0c845280cb073c03285a72726029c00385170be618c440c87230e3223543574239800e08b6274917a844f096c10841eb89f217442d483ad20d5073e29d800682cf0dfc73641198d3a13ac245857080d301841368068821f51ac138826d16cd01a6030826b1229018e3399480802f0c34361826b0d49001e00b85c100d2001c031867f0596022c087801702ce1654089862080d3015c00b80690232050637485be823301a400380830116005c08780630cfe0bac2ca8141057e073c31085bb03d607fc08c41cfa236193c1138ef680d3005c2e080070106005c08780630daa114403485ef039e16ec6b08e4e839f193c18c941f030f061c7ee82351ee1061e121942482cf043c0584069800e018c33f8301021e114436a80830116005c10483130bde16540348b17086a1a249cd8af5098901a688d864f0655005e034869d0d2e001c031807d02ce005c16582bb252a195c109861503f5005e0b38007011601a434e8697021e000c03187070ada15ac90f855b0cae0d742128209058e17147f486cd0162061c0e78016830f113c15483c5072651244ed4167800e01a40878063030e059c175929524c608860588874830f015c003808b00d21a5c087816705d60afc2e28141800e01bc03185cf08a2165419c811f01ce09f46e0876d0ed21c643af877302820a5c0c382d682cf015c0348697021e018c2e2870680d315d4034857500ae04e692f82f6821f022400340698dde059a003c069000e170200bc77b25d2268457a822d002e007c0d982c302721044265400780d208e437b8007000608842b5856d0d3a043c2c4422180d2088411c42a985de08d41208e1c845b0b94116423980d20bdc2b5823909de15e40068d7105521622158c54b07650aa65c6858b03a908e610a9363043601a403182f70dd21a2c2b68239064a4e240fd800d23ba0d8213dc27b0b05059e0b385c484431bdc92f8167983e0882003c0d900d24be40b382b1000e015c8bd933105520bb2158c5bf02de1ba417b42a980d2018c10a821b05520afc15782c705ee015c1b142a983f60664289816f0ac5059e97c806900c64d9410a821b26c6059c374868b0472196a0b3c21505ee2f8c35881fa81d31ae420b40e793ae09b44d64069856201a403180e70da20afc35880e90dda0bac91b817b0b2a044c11b40e980d2039c03186d10d620ac42ba82f5057e0aa42ca80e90c41039e03186d100d2039c17586ed246e) (q (ReplayFast.packedGroup 6 0x10f4216447f88fe4ada228c7051e9d0ffe1e28b22826b04d41ab841881eb03c407a43fb802e15d2032c0650ae90d661ac83fb07fe11422f6c66f0d060e441d18efc8bc3135493581e287df3b1c1f78ecc8ba33b1480382931fe100962e88e29004a40422e8c5d1073e0e8471a45d1a0660e8c71843419eee0d0470145cf8dce195a2e5cb15083d171e2e38b1c8b3b0cdc2ce45c7887228322dfc43907cd16f6860838b1cf916ee72a838f2109117e00c845e820304047ac42fb8bfa0bea2d9cecb052a40aa14bc5550aa2191a080c2971da101e603c81008b2b16542ab4591807e16422d3c6e70e99167e182859e8b3b1f7416142a5866e0a941614595a5da443a138c2c3094e1cb201cc03904e1164601b803b1bd5162625e826680cb13ac34780648ae3120458e4129895e04a22b3ced11eb20a3c7fb427589aa09d221ac4350bc1158e00385c68ab7001c2e54553878e190a2a1c3d30b6510260db84088a73001c8f3453384b216f227ac03d09e914be9a5859c8497001c1254273800e09ca13bc00704ed0d962ef83648a2706ec89a40ab8dd602aa284c03f264d0f4ea56800284630b7425984b107a608c227cc56d0ad6005c0018458881304842044275800e09d21a4c5ef0691131600393e2897f3b147a78295200d12ae7488eb10476379200cc0070031127677f829521310f0e1e1846d15c1125e97f83c31599039e0738553203a0e2c71744919ea240541238e2888fb001c7488ed3048e379220ac415072a1ad220ad06b06fe41ca1f8c41507e111ce7638f51051e3fca235d0171ea20a547634461a0ba3bbc200907488ab0e7c812428d82ce42ec73b838b2125059e146816688a30fcc235909e887f10fc71a91ed1c5d10fe21f900d074640a221fc39d072e4052208c4111ffd105620a83930732418a20bcf6f0e0a417220ad07320ba0e7c8374411a00a0e547fe43e384da0f8c1cd8e4287e341e4830839520dd03d607a81b282e3007c0b88b8887c709b483043c388de11cc60443b7a71208521acd1b306b247041fd42bb8dae1f5424e41678576461c0b343b198fe0242004cc7f00110e9e1099295043101e607e80788703150c142436585c20a1a1b1c52f08b10ce616b8b2c865b1a8463f432b8dba17cca0091b6864b107c9ae4319866a4cf2186d30502850ade15b82f685b34d8c19242d788c22bba15dd093230e396215cc4eb0bfd0aa600f93ec852f0a5481c40f781ee40920f5c4eb26a207aa004c6ef0a460024275865683d707ac323428d87360e041c98e52830b0d840c280bf241d09c601e8dde84db2d6c83783971c9109ae1c18e6e848b135401887e8848712bc25d85fe8483001c52d422b800e08aa11cc555058508862608220846f2dc4404423595c608d411f8b5e846b37fc11e8e1a8457073c80a4229800e2972110c5090c4906962b5856d090a167a00bc1a5002e022406c9365076d07ae3458bbc834b005c3778539243a022410d8215058e4d8c8ec80e925f2196a00bd21d002e058e29d8c72802f022490e801723f214ec10d821526c609fc2e080e925f207ac374832502c60694155946e83d74d8c5f181a505ed073e0038a2c835f001c44541a583920afc1f041878dd215b40484163a6c607ec3ba865a81cf154c1cb837f1c59021626984cf202901a60038fcb200a08fc7134017a4364da43bd921d25d603048e281f10112005c21d915b05a1005e90e921b011214ec9b2821a800f001c1af80e7010a073c003806909c6005c10282cf035d005e003853d01ce06940428017000e015c0c38265018a1464912947081cf02140e7800700d2138c00b834704520c0491b81c5059a0b2437680e7042209140a68415024f025491240e780d2001c27181cf002e0d1c04292370dda15c426082cd08a21ae435d82c9038a08a428b81e104024ffc680816323520ce4093828d05121d7417480e6810b073c003806909c614f402b8221010a07ac10282630a420bac8b241eb84420214003853d00ae0694132819f22961bb40e7857500d102161108301000e14f402b81eb039e01a427180170b9e1144114822b062a0afc19c8595010a08dc17580e7091e09f46e087690ebe0a5c11a82411c3108de0e7801700d2001c271822908a24e7434a86d48457005c034800709c6073c11481eb28e2005c034800709c6073c114911b0b2a3ad411a8e92845308a48b24221800e14f402b81eb039e005c38381a504c608141104229a4c60bac1a341eb839e01a400b8007041608049ff81a50a7a015c13182390b2a08da0d2c069000e073c0ae419389c615da06ac15901a901a6003853d00d1061e274820d040249b4085c51904cd01a6042805700d2001c085820504ce03141ad84be82670b7414384c1188504ae11482dd087e0af2085c10b010a1dba085c00700d2015c1008267018a042c6b884be8217001c106820101f101a6034835f000d01a600b81cf068e01a4165810b0ede042c0e78017068e01a416680070a660b2c936812a8217073c00b834700d2001c29982cb22f607ac0c34069802e073c1a38301000e042c034820b05920c4c18a8dfb03260bac099822b034a06b400782d90b2a1a220c9c01708a2015c1a38301000e1b54154859080d3042c00b81cf068e0c040038193038a090c1088dfb048a0534099889305c601a2122d1a9172e) (ReplayFast.packedGroup 6 0x1a8495b84a5033e517c0668100819f15d4051c0a30002022c107842d01622ea402b841281470004045820f085a2ea42c3863f0002022c107842d1752162c02b86cd01d2148c0d5859b0412020c03e8203000631fc06782a1022a04bc50680a2819f0b440e6862900f20a2406780f4825f0fa48cd812f0b3105163508101816218ba071c019068e0b943a740a3858211ac2f1806b0fea1fec39c879303de14247a9406b8bc63f9408040018002038c03580918a7a10841b082c7042a1ad49c580a300da165c360406b81c6000429e83610ca61904048800309de1a2c9b1816904a90006048843300d6024400184272812517c07186eb0d161a8417684a50336067c0a2836100020a620c8c19105510a6608980cd0c210006182800109de04c20a2c52b0a6a04c69f7857306ca04da066c01905320d1a035c0e30122000c09886970d161a8419882c50846056c03583550a5614d410580cd163a11b40a240cd80322e541a3874f06b20c1c217406b8662108c1628361098e1c9c10a806b27161dec06644c781c60244162856e866304c4071800305a20c1421686230efe13dc1aa82050662131a27bc09101c61a5c345813105a210b4311874f060a122c3bf855906c210341a189d100ce1a549ff8a0c88271a84317413181c6024415f82c905d616ec958841306c2082c27b807902620a1a27bc6a10602006427b873688270c04209840d0686117c03b81e50e6e1bc476545bb81c6024417582bf0602028c35785bb0429028e0fe820506c2028c2d647519f7e3cec14a8ea88e9f00641a38307058515be27793630add1abe29a856e8b7713bc2b7c12902d22ce4312877e8a430d0c2dd44f786b2103c3bf446d82d244f42dd40e3812215d2033c1e508da038c0338bc488db1ca4a2d89f883ab380c73e82951bdd024623686ef243e14ec048856d06c215bc5c381d5275e1ad2236c0910ada14ec23680570a4213dc10a8583a2f618ba27bc53b08da0d84048856d00061a742c6866100da13da290c6a101210c0e181858288db02443749238869b26544d3852112c5033610a806d085a0d3406686ae8123024417b42d785ae11b45a346d9800e2672290cb9d134502460018c7f0dee14ec1b0809109de1b6212ac48b04a9117e506845f06b105160f2814485cb148417282628c0313ac63f860089ef132c20684f68e9b2c44a2d8b2c8e8f001c03c406b8e4e01ac1b042d98436084c03e82d903f5125e21586028787125c97f83c28e7b27e41e289ea80d701ac2d646d9a4be16341db413586664d5c09a44ab800e12aa248c0070921069618281a48ca3001c5924589a7021b62299c3d30b11032e06592988893069c299425d8aa2097221bc1df086d07760ee844884f71aec13d457f8d7619420d2c6e9034904ae0ee812a830f061c2e0457d8afa15fc3f64737800e01dc5978a9516622cb45848afa83cb07944fd4107820e28fa394cbb5178e1edc5e247278a560d8428a82148e4b2694a4889a28e47001c4d4471f86ae1c6a083cb4d160a041c5a3471b86aa086a388c45d153510ee00c8521068d0336066843a8bc7178c7d746658cca155a12ec25d15e91c3e4d183cb13491a0e34190748e0f25dc109470186b61bee1ae821a870b3c641c28df88de735ec61d8dca8c630eec1de86bd0c610d9618282ad091506d61b282a3036917a650a83c713e1178e75282951e6915561ae821489a33a647c783f91f2d06366e58f8f215a063486842c18aaa0b047c084d11ef91276382849c82af055c02185e926ae03b42f146a585a21a944dd842c85c30ab417082c28de3040c55b8a2686070c0c1424041818e01041de46d980064f2402046d58dd647a2038cd8700e23aaa318c19f09490f3e31889fa866310b41e782d080c7018c19846d18c964e721c0c2d1087a087a12fd395091e097c1c0413182620a121dbc2bf076d1b0e506913100f117fe2ff836087e72e3c1f98b928d7f00cc01e8d848d6b085416393888897172c30243238e7a112c19146af842a0b149c44611842a43d403c415f82be1842352c2c5058e087e10f842c8d2b07c410a462f8c5e47c4812462f963e38a41c98e2e88f3085416383e0813b02749f641158666045423c80ed057918464f683c72719031e063862e8a0f141c5d6861118310aa655d93fa83230f948cd82a903211a46824838b1c81177633385dc8d1f1ae448e45558582137c26a90a888af11b4237845715b90c8e39e83228897115c2378ada85cf0a1c58a848e84ab000422c42338aaa0b9c119825486630cc422546898e4e1afc5438e5e8d0741741fa906c8c571b749e086dd0c551a061cb90d307ee3c8233fc6ef00321712218ca39147a286c2188a368cf714ec10c466f8cde4ed211cd36b0472310a15dc46705750dd604e837c814b0dd405246738cd20bb2337cd410ff902b604a80ac88a311447fe4415882a418c5ae905c8cdb0e4483446578152261232ac6f50dd615d207ac0f50511190e0038ffe8aa7154c5f8463d8bca1e5219ac3350815185629b82f887c7030457a426d87c609b482e45bb8a6e0eea1eec5a116250a36825828f1f2504f6417813d07ba428c1ce8e5882cf059c14686150b7518c61e389ea86470c8c5664621878e2f921a0cd970681165e2cb88068c2b0e84595424b8152092a2ffc3bf239117de1988446887b))))) (q (q (q (ReplayFast.packedGroup 6 0xb0450d80c700324adc548841b07722a5a160ca9f08560b0454f428388360a0a160ca1b084a031e0638a9a85070a0c54d8979010e031c50d4283952e0a0c15ec425153d0a0e2138a1b003225e454a83b9185e2a42063c9790506125400c82bd153e4cc406342bd80321af42868a91050f0a1ca2142af85062a6a153c283050e51d44bc88b11542119c1a442a594360a860438978850f0b2415f941114350a0e1e58a9d04b7005c4bc424d8a96093212ac1bf118a050a110c3012662180c01541ef8092010c06c41c3850a0a1c00f851e82a33ecc3198fb6826f378c6fb823d1bbd00e62c88038826302bc9d2862e82570e7c3de411586ce112a07ac03703c501ce018807281c7039c317847727f5029650d8a9b151a2e7454f4095855e0452048c04d0a8900ae01580d880e30b0c157865a805700ac035c0870fe1018e54d8a39168a088c57f402b81b20244105802b03920afc18a8c2f00c629841d48671009a01ac00b82eb050a07ba035c2eb050a07242528c5b06aa106c35083e702ca01e41b98d871956096c003854f14c5018e0158c2f062a0afc04882050416005c031915b044229840524063985e072429585350a7a488c13f83a92272106c04a81c302a20bd4511806308fd00ae048852b0a6a14f4102820b05ee0ea413f802b010e0b4400b8a2305da01c4141845906b604c417682dd06aa11c40b28087002e038c21e80f500ee51cc3a8806b1a323a6207ac0070b8e1502071c165002e03d403b849d00d63ddc55680e280e30bb45118017026e0af409586c90aae0be40f7402b810e0b4415081cb04e21bac1d480ab0daa2984176867106b60d5420d916307ce1104015816504aa096c0388caa82a305448ab427183964862127c45b136a2b2a049c5730a961852048c0d9049e0a940498271042a29849f284b321de0242152c24f04e24cc4176866904fe2ec404b8093042a0a6c3b2424f8126085413f8271002e093c15f82ab03e20abc17682b70cd2025c14d855705860be437581ee849f024c043824f05a109c61388299857e0bda138c09305ee093e0e4915b0752093a137c007010e005c54e8a9f151a286c3c08a9a849f19c402685ac82e3168c32e40c7818e2a6a049c0d926ca024a051c4690145045e0038117152102ce00b824e8127024c06c804b05ee072433e409381260364678804b03fa0ea405981c90ce102ce36a8c35094e05c40598099015d05c600b800700b20794084947d16864c0c58c409381b245ec2598cf1009647bc34c868d016651a4049809701ba072417682b702e2095617080190a8101660038087002e01620f2c00703c9093e003801916222cbc253826f15d504c634b81290261088600b81ef80f2001c03b9478838702f4117825d09721304312827083572f9c1e28c04830b0a9c97341518442167207bcb63013a0eca043c08701ed02e605c821a81ef10ac06c81c301ee03749f08518822f2a2c54e40f781b2045c9b681c3002e056c16282c904164d8c06e91590186109c21180f7030a29840f780c3002e01dca3c83e9050a0bdc0d5835881ef045c06c936d02b60b14164820b0386037406191590846109c13f815126c6025400b80f703df4d7430186930b9503de530936301ee2bd426082890e8d03de06180f709020adc1f481ab050903de003874707d20a142498475064603da0c2cab50e99045e0e181850436086421192352392045a0c2c0d9038607bc6b8917b095e48d40c241ef838645640e1815101b24d8c04a82c50b5a4d3406c41e596822cba0d5c0c3017a11ec34c84750b1e1614152407580ea41647d1828f1e65059617784d682af15fc16140a5814a0a22050c0a106f5051633986a2826b0b5c19c412f895e093a08ac50f058504063538ade81eb08ac11494370ab503a60d7845081c71c243868da0818f27cc54840a5962a0c0a051c711167501de19e83ff168501ae6e98da1052a363a033c393202901561cf83891e25010602380a3084210cc051841b084200041ab806b008e0824041807d0406022c0208055043e30840714055857e044c3614041840608242ac800300aa1a9410f82d10702019c16f82dd050200a402080c70149015615f807701ea044c0f292ed133a01e489885b500aa512c31684aa81c7447c58e406b808e028c2108433008e028c20d80070e1e00040458203008e028c210841b01c61b6400c806a81c700641a3843b043e0b74131406b8836082404582bf062a044c18094792262123c1ac82eb0901011e05180010106083c04580030a46011c09a820f041204042cd840704060d5c21080e9273e038c01f85e300d61fd43fd86fd0f2644ac197901b08023b22080c1651ea2135480940e381c63d62074d0091f5244ac3cf87fb276a404a023c001041e00642e286e9008e000410780190406028c92f8b8d000e148c20380830116000c168813505421b6406785f312c604241ab8f0f0b6e3aba071cf531e6a0fb49da40cf800e269a051c0e901460b2c000820301c6051406740f59eaa05e461085b281c7194c32080e281d3028c163862700020824101820f0006166c0748523170e1b3400c864d0582033c33a81870b92055c03c846b00d644c43fd87f908be1e4c3ff85f90a123d72067c0a305960bda051c00106ae028a023c4eb18fe011a051c0a30002022c21680cf0dd6) (ReplayFast.packedGroup 6 0x84404d9297005508ae04a8229018208142ab80070e02150204ac22901a208549b183e30972030405e872d0186067c0d380170892086c1638283012a1a4c9cd422981a208a41858007018602f419d827705f608ac2a0839507260de47ad8ed30ac6138421c902f07ee1c340d7805b040a3eb217dc35b04ef4d8c06880c1035a067c0d38671096a086c10a82770cc20ada177c6a10ab90b9e27584a103010b0620693b2850b103414242a380964c52142c5bf003e0f32078c017050a0a8c17380f1193109ae1358d711c0d09ae73c83991d0609ac74593d91c9509ae13582951be909ae02891db05823a2a03bc077002e1d6a056c0ad04d50b0614886091c7902b616083830712425417782c107064ddc0268d4b21be0a540568f1e85df0bbc160838907064252177c2c1070635c47c942c1a17a187c135804d1a7a0b0478a80ad815a1f2a160c61f04d64ddc8658d71052a3e2a135c2c1073a09aa160c2ef1cf1049e9b1812682570e5409542338d7208ca117c6eb045d008e231802285431b241604039865200e2036c01700d90a0e23c821a84f71b2413d4277876e086a13ac3a30d01097e9cb825e84671b14119422f8cce25d2011c1bf004507462c38017050506ae271854b0a7615ca0d2c1ab07961882080c10107960f14564415d872a0e4c1bf90c680ff1a54168406d80da0c1c0e8854d243a025c9b2807f00562cfc10d40dba1e611640fc828880db02240e8854d045e0574007929326d20b1a023c0db1601011627693d4800b3c8c0028f33008e0e5478340059e4600140238f07008a0bea002c005034a01b410d41a5994e0a84023804080db13bc0238f07008a4d946fc838b0ae6152c78c404786b6011c1ae8d94808f3b5479880471bf20134003834f1e1e0cfc3cb8ea2808f029c18180471e6601140d84047873a3c8a022c0471e0e0d6c02285c0808f011479983951e45011629d8f311daa001c0028d95002e166c0228ea304360af4787834f008d011602293651bf1011629d80451d4601b40fe8ef880db3b542778f31000a36542cd8eaf00b61404262825104a63b041ec92e8808b00146ca853b1e620bfc0f0802d002e000c2cd8ed5000e00648b482bd0e663c3c10d87570a2a01b413a827704a207ec0d282f6800b3b5418287f50dfa0d7c79882fd1e0e0d4c78784ff1e4602240228ea30cbe04fc6fc8005075a0c02182c35f1e620bf478383531e1e13fc79180451d4631ec76a42fd86be3cc40228ea3007e0d5c7918f0f09fe0bf2180c5891e3101160ff80450602199418180890c9d0c0e1c28f22860307fc76a80191d82098c94a8ed503fe3abc129800706be3cc479985a50b822bc217fc0311e463abc28082fd827e3b5217dc37f227a3c62177c3912179028e05180a484bb001c2e98e31048e40ca106c20d1b6613a426e926d1d8a100410093c31f4d026e04d825d0e5a0bfa172c3bb04ba0ef2170cf0907f242ca16fd09d21560fe478242d789b21c320d0c08903420b1e015821a8127005c049402786de4b9c01385528363152c0d84237846e41cc3368e4685831aec1568302823b1a6c08e8c7f17c6151c9d1815589d606040a6c5490cc502b60438155029a02b2153c40109910a96275852d1d2e191c9ce427586120edc1288274827f001c09f8c7a82a7001c419400182a641040008dbf0112020c827839706fe3904a25904880030a941538153208233ec037821b0056000482c8395209d054e0a9835d1b7d054e1528f6b1ff60a9c82b8007067e054a153cffb06be36fc15382a51ed6001c27083550a9e411a15ec4d50cdd01ce26a805d00e50abe30c85ce854f0d6c82042a59ae241041528e4100964d9482c838923de4122152c0a71ae241041d183a10d22416482984ef27e90a1e05886a107f5054e1a79046829708240154127a236054c0a5812685071aa4023426fa80251d212dc4b909624a5c2f5405597aa0154781838d1df9073636986a2806f00dc0188d7881cb193497140b781ca00bc27f86fd0f8215f43f693e707b60dac05b83ae82af0c0404381ef0919045e89893392599031e9b181db05f50296152897902ae2a6c137825b153e0a9c137825b153e07340ab8a9b0276031c548850d022e129c0f481f10149096e998825a839b073454f80c7171907360ab82af0506055c54d81cd1542182c0df89cc85070a1c0ab82af05062a42143c0c706021bdc1618659039a2a840ab8a9b037e270c54a428382ae516c54d41cd839a25e2137c157055d07360ab8a9b002e2a7437081bf018e0abc24f87eb0f120734548825b0622045c25381e903e209ba12dc157153606fc00b8a9d0dc2127c548853d01121f8c3b580c713e6045c25388db03d22a349998421152d073654a81cd26622a7a0e6c6ed002e2a740ab8a9b018e073454b82fd15260f2414341cd82ae2a6c00b8a9d0dc206fca1841578582055c1a284250c060b020abca9108362a5c16085e502ae0af40de89ae82af0a0c0ab825b022d055e0e686f922960b2c16086f90602106c06382bf0c061a1c0ab42c192f2109454f82c1152a04ec92881130be63b52160c01703960a0c08b83010df2452c150c08900550a0e9118978818f0a8400c8a1b018e0a0c549825b153a0b045508575078e1f0a160c979152a0b0450d80c7083602ac1639251152e2a642268402858f)) (q (ReplayFast.packedGroup 6 0x1a7411080a726ce0bac043935f0bae0a2400881e7008e1a7416e82350d261a7c00f811721ee077c12d947306fa0cf2053d36705d6021c9af85d7051200440f380470d3a0b7411a801f0d3e045c87b8687030251cc8d1833c808f175c144801126ce079c17582dd0d3e045c87b86930d3a1a1c05380b123d2021c9af81af008e0604a3980191d89011e0d780a5010e005c21881031dde3b1477b85a91692011c58c42618d3e04f2110c69f0442092e058813c8443175c110824b05150886110824b80221f12110cd7105ba02c434f822100322c5c125842b282a51cc7698de5074a3b3a125c5d7044f13c430242218bae0a24278869f0d261a1c0ef836d04b6167a10fc01700061282030c25100c212f210ec6930d0e0b0a0e6c15b0399019e10e902900ce40ca10ec21d201a0e64808421d872a11520a4c1491ee907360ac821a83531b9c29e81cc83271ba491d414fa02e0e548154139a7de13b402040a180f20aac25f409d87e60fbc5c740458a96064c09c854b002e162c2dc83370142027402280530aee13bc1728017008200640a78333097d0686165821a80a713ac02940ff92c606fc08f81a101fe1f8c0d489a9014a040c0a187130ece0bac3d68dc08353144c05240ff8dba06fc07f41a18dba06fc07f8999037e1e0c40941899346021c51c41759cf2169473d41518d0a0b9a08ec0030239051e1238d228233001c0f1411586460542074c4fd07c900061478295000102ee02b923881670bcc539402f812a037200ac0bb0612021c00b8061005e051c00a8007016600645978a3303d207d40f88afb01d2488c5968781166218e406340e9802a001c00c920100da0c2405981f115f6021c0f48a33002e2cbc9118b2d0f022cc429e80e921f2516a074cb33010e28cc2f283030cb20ce44054015802a022407481fd040a0c24043864d160d00560748089002a0854272864b24460c2404380d7a5c6087a00ac0c104c201b495e922309e614cca0f85791ae2175406b800f031200540ba40e9811203046d980e904c204547d3806d1ae2016c80282d71ff903a604480170342080429e835b09ca180c94b935d09121a4c08c82ff044e03a20d0c21b283e03620a3d21d005e021c9118017011200ac0a381e903e206840038019165e28cc5968afb24021e040368b310a7a3d220d0c0870fe2488c0158fff002e06840d2917305ba4ae20d0c02b0ba1051e01580c104c20a8c08ac0c1094e0a04130402f81760c2400b81e5005e04542128b7a822b005c5be81a9017500be08a8087149202ec5bf801716fa1b8c0de81a116f608742d783c7061e0d4c3c181210e2e1f3464a8147267a00bc1a4421d83422dec0438a4901762dfc00b8b7d0dc606f41848aeb03ca15941878a110f0615ec2c087cd16de0d4c18c80e0834302ec00b870316f9045605d801716fa04543818b7a822b02ec5bf8017061207940438a490176005c5be86e3037a0c3c3c188151b220d4a05dc21d04960cd45bf80bb011203c43018b81044217bc1b3900681e3022400b88b10dda00ac1888c2f022902ee125821d0392021c2948369034222c437682eb057e2bac5558b5901e22d4400380ba83430c7419a81a086d3021c08941a18c0606821b3c00715d50d961008089041603e406c431d8496021c294833516fe08740448c2f063a0c5c4588b7b1b922e0218ec0170442052c37684f306390cd6998821c849748cc10ecb61066a2c440038087002e2f1c2948abd0226324c17b83650aca02ac5e1845d05aa1c843a4824b0a7208740f084ab1da60a1c7674365810e14a455e8017178e2f2436d92d117890cd619a842517890cd65888421002e2f1c2b283cb010e14a40df8495000e2f0409086510e521acc19a92ec816f06fc090860d0db63d1420592550fc61f7c02e88150f52048430681bf081613ec36d930712fa062c92a85cd0a3600bc05b922e86a7106c9118b7686934f9c02e8678868b00641328346847f04dc11f82471d1d00762af801d000a0a3c000401d8522007219ecef31bd20e3c7764331814a06e44cc4325889e36342ec432386460e5c1d18fbc8647384c1ca8e1085cf4d8c17340f1a6c603c20a5d363029504769b1811c82ab4d8c0aa402ba6c600aa0dad363036904569b1811480e34d8c038431da6c6112a05cd36301710c469b1832484674d8c1194297a6c60a5a185d3630b9504669b1811880cb4d8c0324307a6c6187213dd36304f50c169b1874a829f4d8c0a74303a6c6191a0c0d36303010c069b1848a81e74d8c07942ffa6c6107a17ed36319310bc69b182f085b74d8c16d42c3a6c60b0a0d9d36303650bee08685f300090b9627784ed0082086a163c4bd24010a969b18452850706dc75d42818112089a13bd3630ec908ae09086e50f9108a69b182a483f3175418e412b82b64d5a068c12b217e0e1c86c40c3a5da155c17240bf81120d4c02040bd8cae267204dd36301a2507c0159363283e076402584c3017e034406180c1033e069c1168cf122f6026c25783e1017a0a0417688b105e902f688c872a812b03040038095009608a40fe8201283e08ac67880d106c207e405f80c3017a005c8e49119081a10dc1b48a0d034a3ffa115d363033e069c9d883e0841b08347fe4229812a012c0f3809b81a208b49b1814b043102569b1809504520f8c06080d10456) (q (ReplayFast.packedGroup 6 0x4d45ca853d0be619aa09cc043009e084410d853b0a2e04d40038347018e07c4060853d06aa19ac976860f0e4a0cc4315413580920144089934924ae48dc3768575090204f208fc52706c5041e044815e806b164470080351d2903fe00b933116910236a39828080c702dc16482bf05960154003808d023e04d44d380070272041c0318a2b15fe06fc13789cd0b4a1ab415d4063800e041c02a80ff000e018a07fc00701fd04e65a18249169104d6003810700aa17bc4d3411f800e015438740b780aa02dc04687228183001c4ca40b780aa031c05b878b03821e1c3f384a9172902de02a80071331028e0038962811b015400c8007014a028c0608263257a064c5ca80c7011a145c29e832b0cd502360468139016e1cea063c007134503060fa83d300aa080c10280c105ca12140f880a3032607a40038331014a2e54063810d803209da063c10d000e0b44335813b0312119424d91bf28921f8c0c78af70ed64c72060c11f018e07c40fa80c0823f031c16782050146056c00c814100aa19ac00380a505f62e5206fc449056d031e051801903e207d416886e7018e05143208306818f18ec06340c180321a4c10e82ff0515028e00380a500aa006416582bf0592028c060820502de0242060c01901460bac02a8263232e0304058835b16d103061759197016e2da4046c08d1f1a085205bcd710aa9028e00c870b00aa01046b884ed0dda0afc16583d3003207d41028203090a0b0c05b84f90146189205bc04109da0b2416584c10c3615cc00c82348123001c4d38963134a268c584899480ab094400c8007010e088442d84a70182480405b811f01be081410181fd00560b4418481c9225e055c17582730d3e465c3aa80910e6201543558148823f006490084a703ea0f4c05b8089023e001c0438170823f00ac14b85aa816f48cc05b801910b6021c16880df8112036400c92010442024415184150e3e165205bd331016e488c04380071472005c51d83cb066d02de1b48251002a02dc08f80190442488c0038135014a0414998801709023cac06f83d123ad02de04480070032216c05b8b030a7a001c00c885b240202dc581818b26622bdc00b8b01044243e4911945b15fd062e9988019005618ec0f340b7a466001c00c885b15ee005c580922315fe02dc57e8ba30b6102de003801910b6488c57f808714562bdc0de801716022304461860d016e16bc33b40b78db6062c05b85a107f213ea13ec6df0db62c620a5d41f02950736081811f0c1e09f49698282825b4b1c9e34125800e03b2077c4ff0bc103b61bf8fff1d9603bc076812506d503be1bc820b070103b60768d7101da0de41a9902709d2160a076cfff01de40ac7aa80ed1d9619341478603003e3fd2095c4f10c6903be09680ed81de03b40e6811281db03b47ff804f025503be1ad80ed01de43b431741798c921a7c1da40ed86da0d347aa85b306f236dc1a68f5500620db481582db204e3ffc0ad81790522347c7fa80ed0666320c192417985b6409c1b6902b20460de46db87350f2605e418f900c82f33ffc0ad836d069a0cd40bc42db869a0db40bc902306da0d341c1850b070a077c1ad843f0c5e039c271854b08b2176c2ef82db05dd0e0e815835b201a0fd41c18385809230847ff438386b640347aa80e70e0a1994227434d86f20e0c1a99027069a1564116843e869b0d3476593ff20510e0e1a6801b1d950d361b6834d06f20e068138d7106a50db61b68ecb06ff4ac47ff436d86da13941ad837f1ffe507c5d9862e86db03f41bc902707020d4c1b68ffe870313c46b8837f9eaa0a3c7ff80e51fe90de61b38fff04123d541ae85b306db19349ec900d1eaa3b2c812828f1fea175c8bc839f20510dae9ec902a86cf05640894353a01a36dc1a98fff03fa14447d54353a01a0d4c765804f26c240ac1fa902302563ffa1a9d00d08020fdc815902303f23ffa1a6d02b1ffe082c092433d86c217fc9c4423f88c208fa049c08901260d0c40743398226324c1444171822605c219bc087145e49843f58789010e1e2c5174171a8e60a22032c5750c320194157402d805a133c0b8423f8c86105a11dc03f0d7d00f601e803b103904de11f81371d4208ec75f433581da5052191c39d04d50c760d88ab907750c66222868f08850c3e35c84a4809b0d740264303852a4382026c04d06b633c410d42f381360372026c04d0f8a00ac05840718d2e01c2173c4ed23ba004415082b6814713b42b983010c2e447c2ba80b102d24fbc0d881e903b6148420d815f089e0b9c05190251cee435c7c88dcd069a135409d940a85cf103c9f941d789c6075a16bcdef1dfe0e8c790428985123bba159c1d70ae50a261598ee906b63b1415982891dd10ace15983951ded0ace1cb8de907260a1c77942ad8d260bfa145c4230d9d0a26144835d1b110a260038ef51dde16bc1a78eeb057a35c4749408f800e501c129808e8503044c002425b8dea005c00183b10b8108d65d4842c82a315a42b5856d097605442d3422180da48020f3c21d09060c0a0d7c02b0421045e4d3899501fe268a053c007207608f47eb40478062294a00fc01f014e507c023821d055a0acc38340478d3e011c34e80a7283e4ddc0d7864d022d06be044821b0c92045e02b8066814f011c053935501b1029e34f869d0279011e34e8220803f) (ReplayFast.packedGroup 6 0x6648098041010a402427f862702be40542d1851d0fea1bf41b082031f5212b46998e2902fe402a0ccc19900322e320ccc15f032710941b08089000e006439283c125da067c99183468073137c01c418f851a3c7a078c18f042902ce089828901e202ca019c033065d0636033802a82eb05d40764179a64203b208cc11901d905ce1f58b69087204f20afc15f02f2425c020905c82bf057c102905c82bf03b40038fb3031a057c7bb819304a241740208067041e1c246e1805b006205cc28283552101064e0c6815f12ee03b40c6853b02be063c1a38f7700ce0b2484c829502263bfa0c7c08900ce06ba0c6c179212e062e02083a682bf14ec274818b02be4fbc84b418b89d23ecc07680191fc2098c129917b01da001c90e899282bf05e41008559045a057a0bcc55901da42542e0809282bf19945b4414d829a0e741cd9078829b39341cc8e488283001c574411b89da469c08d4121a1be43441fc8f1e82370d740208c3e82230b84856409185960242081c19d04c503c6084829c815f0f7458d407b834e067c1878446807b00f474a40678236019c1ad81110495019e1af80d906aa192403d80d700cd01ee324835b002a01ec057841480f703c403d806681e30d7c8ad864901e2180a073c1030511032e00b80030a4a0bc205fc53f0439020e16682cb026101c64fd8071178e07240449219159e020c60280ff015211a40438a75036e069424c86cb0281020e0388bc7010e29d4567841b17f2048495b844d010e29d4a1f87150e3a0b545974071810e29d40388bf9159e020c21283771815020e0388bf9159e021c53a822b180901c6567841b27d23012020c0710082020c0e88bae81070bdc020c0411ae201c400b80b109da000c374856b23ba478c90f800d001e020c1bd8217247248ec00c80ed0536066416282ab017e106c1b880e901ce132a05fc0770c6e12aa038c179002a01c4076804905960b240484071808200546b881b109da000c0bc815f0aea04a455c814d063a032c1df8351017e01c410a41899cfa164c701417982f213b4020417d8552059a0bcc5750ae64fbc37586a106024adc252819b05ce0102098c1130c6e0a2208fc017243e1cf2048c007014a0afc048408d825a0232088c53b0a7a10ca073c69d0aee151c34e81eb0c0102b604980ac81af015c070407b86aa083c29e853b01b200ac073874501ae488c03d89b10621035e29e8205041e00ac043853501ad039e02b80e1015f4a5c8ab406786aa0d6c1af80ed00ce05f405781110a6210fc07380e1075209c419386c90872106408f86490859046e324917681cf0d6c08d406786b6039c098806681cf039c1af80d901da0d6c00a853122ae13040bc8015023f00ac20840e786b6062488f832d0006047c2a5828701cd0626076835b0a6210fc8ab817f22c6130429d815f08ee19142e383ce82fb0d6c043811b815e0444058843e822314ec88f40af80ce06ac0574041802a0102049c5a500db001c02c403989b62a9200ac017023600540888017038e024c36981690aea1a843738c2502fa152c2e184b1055e04a4044806d116200e410d93ff1ae20d640f29267108e08620bec089002e005408882b28127044400b8575116205a435086d5010e10b400a809302fa009e0d28027032d05f6088815d810e190c0b8402786de06f403b81011462009a088c089022200aa09cc9b50271044634e80170451005600b801502221a743684111802a0436044802a802b48741fd811105d61a8434e8369021a02240368017227a473c905827f17620fac1ac801504a2079425f411185da22c41fd410da6ca4872082c26b1d1103fe07f842502de28ec02c8b2f02fa2cdc5a483b9163202942378105036e0484089943f0be6001438a86030e3a043207fcb43014a11a4088817d166e05bc51d81210206095455f80ff0e1d056e0df91e122be1fda088cb1900b23e62086d2a511ad016600c815b1686043402c82bf02222cdc311815d0dd619cc161415d821a0a6402c4111821a016415f8b19058a28ec0ae8189169101660ae8b4902b62d0c18b8b1902220d1c533805883130ddc052417d82b65112088c10d03e2006413381ad056a056c5a1831728364aa2086c15b168605f40528b01021a2c6492b899b05d628ec5a481cd161504360be830905da19a400c815b168605f437582c30c1602940dc8111021a2d2459785f327b905f60be811102b6517c5a1417d96962c040ad8b4324ae266c51d8b4904462a72088c111147605be0ad8427168504460ad8b43062e2c6409d80a5165e0414144804326ae0444075842508361d4c59b8507169610240698d2e82bb4edc0adc0a5037626940438a3b02ba056c58c80ff057e1b740448b010056040c31e415d934a09e407f88b107562d2a0add44908d202920abc0b102cd05260268360828b00a40f9852e8147016405140d182ba034201cc3d3058d00d601c8034823300c408c4047807e011a02cc05500b1050e185845881b7076c06d401586b200520a0c7e30fc21c5c38e8143031e05f209cc457049e2b4a017c02f01b104d673a8f8f031a091c86940b789e20392027c6a10da9012605b834680874ac4021804901b204e4021804f043608440f4853b026a0d1c0f880c10a76145c00384270a7a028c335827d222104e60f781390086013c10d853b03de)))) (q (q (ReplayFast.packedGroup 6 0x2c02440ef801604c2041c00b0105039e001814281cb002c0ab40e180164cba063c00b018d033e00580ce8183002c06040dd80160cc206cc00b068902f600580bc81af000c0b640cd8016049a05dc00b019902ce005870e8163002c39140ab801617a204dc00b0c6d026600583468103000c0404097801619aa04ac00b1729024e00185368113002c4b7408780162672042c00b135101f600589a280f7002c4b1407780162662035c00b132d0196005898480ab002c4fe404f80162772017c00b13e900ae005899e8043002c4c640178016262a00ac00b0161000e001800b801602240c6802b243a005402a8087002e4ddc447864d085a0d0c017836f03920082017c01500aa005c043800b011200ac0c6921d26ee223c326842d068604040d2802f14620612017c00b01120634015921d002a01540438017032e05241a18ca08043002c0208020802b005436a808900164f640154015884a0052013c5a30645005600586030219002e0058089243a00bc0a48027002a14d40708537064e019406b8077009e021c21683df166a1134035402f81121c6a013c06500ee013c02a8087002e009a010c055011200ba00ac015004212dc03d833b23c62d8a03dc089140a076403381df00390196044806480ef013c02a8089039222c4022802f875209fc01782fd00ed01ce6218551047101ae19c8f990165019629e800b0435013e005808904360d6c90e8089009e072c06e8095084a02aa009c0130902109430140138c061934042804d00d61f140098011001e0d3c27883c30272109403293712736090c1bd807b0bee0f040cd949480d70534837405b8dde068a025c00b016100a683f809320f9002e044800b01b2012c0a5802906ca35c403e80f88053022406c80870fe2022406c806b029622c417680f922f635c41b2809b04fe0ea40d981cb0096002c0ec802904d201cc04b829b028a016c07d40298cd212cc044943b01b1002e0358123011209fc00a80d901360ea40d981cb0296012ca0f806b00aa021c0ec836522f633c407c82ed055e12c40f881f70cd21b1c15b8183001600a404c80bb05f2015c29840bb80aa021c00b810101ce065a03ed1ef067901ae17b808903920bcc90e405b8112021c210873e80ab01540ae804100fa02240c6817902ba02240a580d880ab016c26d921d017607840ae804100fa022400b806b01ca03b402a87590126054c02e90af0cc2063a072c1e1011203c202dc15d0082039402d8fbc81cb0574020921d00d63c8414a90e1051e413400f80bb21ba02246e880e5055642c40998241067d016e0ae80410176437426a80891ba2016c0a980ec81cb0574044866122b60bda05dc15d01120632056c2d708020f5a055c0890396456418b801701fe487402783f1082a037413884110b1e05048b18f4903ca13041e380ab08720ed4341404f802e013c2ba407d802e049407f4073846215e2029c74307ea100478d40518a76038a019c0331cfa01cc03380e2806701f46bd805100a6380c27080ad01761cd43c98032817701440298e0309c20462056c051080237bc9588e4680fb391c039820f01c501ce723807300a602b2039c051065201cc2ba824d0d36059a039c12501fe01cc1af817480e704940338e791af6014c701807d00e63984076805100a6380c00383290e3e1c14020914f027a0a149ec848680a7014c05d80e38012170205dc0531cf203b40498e7b0082391a03ec13b022637bc03e805101c6391c05d81f907ee39d2071c07d00a239f42008e4701770144104820b03fa35ec73c85111c2101f603e8e46815b4ac40ea407da5620754020805106524f6409e40538416391a028ce5500a2014c8ed8e5480a739546f7805309e201f47018e4701ca0a3c71d407d9ae23952029ce5500a301446b88e0280a3078472a805303aa0144304405383c20622022c5750013005c058807d008202ec35e86c50b72161c2c680190012046c1b0836700a6011412d84ef01dd011602280e28013046c05d85b9001201f41b0808b0159002600b80030082054400440ad815a01f405d85b906c20d9c35e811f003210b40838c7f0d3a28348ca8b1c820f005c056807d017616e41b083670d7a047c00c8003030e0ae42b840bb815a48e43748045250a02ec020848107864002077c21301420b6205dc007250a01da022c07d0b161e6c29d85c50dd20112056c0ad252a02b41b380bb015a0d7400b8041023a08fa05dc0ad06ba14ec00b80ed0cfe02ec374804502ad02b605680410a7635c410d40ad8a7601f41b0408598fe4f5a03ec35700820d3c1aa807d002e0b9410d857702c60ac203ec6e9243e010403e83570cf501f61a780170d6e02c4350817c80cb0c649b8841d2765016601f810701d900fe1b0803f03fe08241d3842b0cfe001c02c947f000e51ca01fc3610cfe064c0448007010a189c02c803f26420d2c39886ff00ca0e8c04980ad0b1239e2032d0b12326437201fc01906c219fc0c980890006001c042862700820d9c109803f00ca3e0c7c991930ff61e4c09484f502aa3e5a032c04100320d8433f807d0112000c0428295025201940aa81fb016216f49768bd0807f3c7c74c8f09007e03ba042c199202640240af8ffd008240542d1817f1ea2021412280891b6905fe0cc8ffd04120d82042c1991ea20214326846a810b) (ReplayFast.packedGroup 6 0xdd201bc68904ea057c1ce82de806b010421380ee8063003401280aa8057003405540258b5e027200cc35d06be005400c80250406082402083d5022a00ac1a08501027e4ac401a4025802a0d74136805b16c5006600c80b306ba00541ab835f004a0d041048b62804b03b41ea815f00660e8c85884d316d216547f5800d01ea1cbc0128fbd04062d8a012c7390e82017c04740198116006402080ee803300541ab835d01da2da400c80970b2a4bb41318265040603da006c025001a01140254025802a01bc0128007006201a40308435006e0d6c027809080c310ac3018069004a0054033806f08fa001c018869f04ba0ff42489355009e086a018c00700d200c2027c16100e10096012804b802a0182012d3ff000e012c012800d008a00aa012cd71009e01a4a0f806d000e4f64012406d800e4582027c08b009e082c003802c809f001c0348289200e0a4c7f8804b009d01a6213801680c3001c015403788fa1004248403180361594028402b806210fa006c007006e03f4015806102360032030c037014e001c2b2801a809f013c034403782260a2400380410226006c015803714c2012c7488079047a0a84758941b05ba1bb40394037800e010400d8de508fa35c41d18ec68057001c34f8029802a00c4317402580620092010c01500520084015811b015100ae0208017062e001c0368097008600dc04a821903e207a498280c1263a183c01580770eda1d9c0de87cf0e322044186932d07f24412016c071010200b46b88db4805b01840408071002a010400d80ed03fa35c47d4802d1c510186040806100e102060208093003501c603880810082006c07685a301550206020801b01da00c40408215016211cc24881cf055604ca058c041072a006a038c0310082006c076839520250146028807080930144024406d80a201b2057c05101cd02ae02880fe80c7014403140a780a21b2a04cc0510155025e0288098812b014404b403780a20252018c0310236006a018c031006d028e12381d309fe133c0a382bd27321cba01bc35b009a028c2678d71069e0d746fe80ed1c5635e401b80270fd1028e1ad832301d900ee14a803a8143078410d409d8b46006a048cd710df50046028801d01220122006c041097e027c020801709de03942e88317009e4a4c17691731aae0034008809d0315027e01d820b0419027613d80db0caa0c0201dd0070082006c01d814e81270e54076403b86b635c425f8041003600147ae803b00f240e41a7835d203603b41ce93bd1c6e085405380a10265020e02b82ac80df01bc00e811280df00540378017084e044a040c041019a01be03792b11c4d01be00d8031873a03b200dc01b1b720d74040401b810600c400d8080806301bc7ad8031012640dc1a780ed20320d241e3824480df10fc049806f0106033410d40938106024c21f80cd2009024e04184e723c5020e0408d711eb64014769829503da02dc81d4081802a10fa030cd712025016614a8288809f0b740e1817b0f660bb201fc1a90007019c001803f0c9a086a001cd710bfa507c34e8003007e1a7c2fd8639043a02fc030864d04ae02d4412403f80b206049aa80670d3e013c210842b06ae1774089803f013901662fe85fb0126087c9aa8067084a0d5c02c404f8d0e060402784290c9a03ba027c5fd0bf6024c0418061043e07940d280f113e6020c02740038bf617f410f80cb000500262788606800700240014043803a028a014c425002d008620d8016803b0074020921b003a0b2402482c528bd0076215801d01c6109c0148021018e005c04b800701ba02940b7801d012a11942f9944921f2108c0574029884e005c00e8007092e04b4014401d810248dc35c80210032007404f810304ca081c0d3851900860bd430482e8813f14ec04080210162001c0b782cd019e0c5c07080070756029200ec081059a008418b80070a7605bc052801d019e03841d580b0803b02e404f82dd00ce006400e808b0402042a05cc081013e224c17181c502b2043c18280d504b202e204fc08100420bd2040c0070a76145c00c8099018a036405d8267018207a410081f300ce020400e8233054a025c19080768103010c182809f01d6020406b8176818b14ec04c81a7019203140458519008610dc087821103e2037a072c0450d421a2c00b800902d2046c20d819101c902ce00b8041062d02a62098044802f005c02240218dda451a00bc0b301f6005435080170042040423280a91c61040600a80fb017a284a010c01701f6002401083cb01d9005e00b8015016603ec02080a91c4d02ce07d8009016603b207dc041000e05c40458009008203ec04c81010a5607d410c4101801205a400480990082075c0ee8543034e14640218609056d03ee91b86ed0089016e004911e808f2da49d0813c8027016c1ce8d71008e004c00f91db069e0d6c08d810101f64152080c05b00261a7c278935302360e6c6ea40fb81f641141478f0c81f7184c0f6405b9ae2011c009801f23b6013408d805b1bee0a3c71f405b823635c4026835b0be2004c34f91db09e24d4c6bb834f073204140138e630fd235f2023c0130d3e013408d80471c0a0e647044047873a046c009869f07363e7201ec23b008e00f2001c00300b5002e0058116817f000c05f40f9800617da048c00b012103c600589f88093)) (q (ReplayFast.packedGroup 5 0x60008005005e0122002c0010086001c001d25100710006001800504160d6c0208000800b0094001c00500de000a002c00d0156006401090028007019c01940018036024c7a881e10032000c10d80670012000401c400380de003c037800506b607840048ca50ace19349e88083000500160378005001f005400f8011001e4f4200fc06f002a4f6401440158082005400f400580de078400c851700820134002864d27a2000c34982ff00ae01c2002c1e10012000403a800505220a7c6f3401f801200040f08075000a0dcc14883a31bcd0026004801f06b6078400c821b05921ac40d08215001a0c54189825f05d6009a004c01f06b6078400c821b00de02dc00a800d003e0d6c0f08019043601046bb80310e5e1d0410a82ab05da00b4169804b003600ec75882251bc9000e0048003044d00b616e81c2803f01bc0168035003e4f4201ac02d00ce0064050402d802a0034016803500821c140b98036805b078401a846b001a00f40208165005a3464023402d8556012c1898315005a06d2025c2ab28be0042023cfb9052a3a9a01ec0191b160a546e24035809600f401a8016807b13840f08019007a00340f187050e6a1e4c0278047080a04f2027c5ed054e05aa025c05920c9011e02983970d11008e36b84630212008c2fa84cd0fc2065438e83a3108600340524045837e004a01cc06f051100ce1ad809f097d00c601c81e2805b00bc0314021804203b2012c0190059008628b8021004900be0068425084e003c013c6030119004e006807a801f006401a8425005e109c00780311ae20134009834f06b600cc0898d77078e009c04d8d931e1a0d2479740338226029c0558005026e030c2f98098806300d40178427022600c4117801508360112018c69f006a005409e400f884e044c0178425006a1bac007815f0062014c13a929700661a7c25280d10336034c8a14031801e00d4018826100ce006453082c1029100c60078427022600bc01a822f0062298420d83e6806302b40af400f884a00d4018800f083603a2007c04d0066109c08980191ae20d6c1a7802f006a003c27884d10242044402580470a06363a025c31b006604d48698dcb21aa179c051400f809a00cc2138113003235c41ad834f005e00d48ee800f09a2048408886f3008f017402382471895011e1818f20801f47740078035084a00c4026835b069e35c42139297025e0df434f8019006a1bac95b8631015e01fc11b40318dd611dc11784a5025e13c4095819b01f100be00a8425006a00bc05e8032805f014402a8065084e106c36d809b011200bc0db8031138d011609e8b69094600dc02380f30982) (q (ReplayFast.packedGroup 1 0xe000800d0026001400582bf00050016002802b0002003405282cb002601f43708017007e0bac226815b00d50016006801300fa01140428023010d) (ReplayFast.packedGroup 0 0xbc015800d0002005c001801d003648dc37685610109)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33359 : (runProg 6 (evenMask 217) (s33359,get4 s33359 0) p33359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h26 h28 h38 h78 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R (R Z7508 u28 28) u88 88),(R u1 Z3 1)⟩,⟨(R u84 Z1000 84),(R Z4889 u8 8),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2156,(R Z5844 u106 106),Z2156,Z2156⟩,⟨(R Z3013 u90 90),Z6907,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4046 u8 8),(R Z7734 u104 104),(R u100 Z180 100)⟩,⟨Z1273,Z5046,Z1273,Z1273⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6108,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R Z3201 u30 30),Z7026,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u26 Z465 26),Z4504,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5349 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6488 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,Z7131,Z3324,Z3324⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4757 u8 8) u78 78),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u38 Z1926 38),(R Z5493 u106 106),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2814 63),Z6729,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,Z7256,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R Z7544 u88 88),(R u65 Z29 65)⟩,⟨Z1044,(R (R Z4914 u78 78) u106 106),Z1044,Z1044⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5867,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3062 127),Z6943,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4112,Z7763,(R u65 Z238 65)⟩,⟨Z1341,(R (R Z5087 u78 78) u86 86),Z1341,Z1341⟩,⟨(R u108 Z2492 108),Z6160,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u94 Z3223 94),Z7051,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z519 15),Z4552,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5393 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6579,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3455,(R Z7156 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4794 u8 8) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1942 38),Z5628,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2870,(R Z6757 u104 104),Z2870,Z2870⟩,⟨Z3651,Z7291,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3980 u8 8) u78 78),Z7596,(R u65 Z62 65)⟩,⟨Z1088,Z4953,Z1088,Z1088⟩,⟨Z2338,Z5963,Z2338,Z2338⟩,⟨(R u108 Z3107 108),Z6970,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4261 u86 86),(R Z7802 u104 104),(R u79 Z334 79)⟩,⟨Z1426,(R Z5145 u78 78),Z1426,Z1426⟩,⟨(R u113 Z2534 113),Z6227,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3252 127),Z7081,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4676,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z1789 u36 36),(R Z5411 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),Z6620,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3517,(R Z7190 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z768 15),(R Z4827 u8 8),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2028 u104 104),(R Z5732 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6828 u28 28),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3697,Z7387,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4022 u8 8) u106 106),(R Z7648 u28 28),(R u65 Z117 65)⟩,⟨(R Z1176 u88 88),Z5008,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2359 38),Z6067,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3140 63),(R Z7002 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,Z4340,(R Z7832 u104 104),Z406⟩,⟨(R u94 Z1480 94),(R Z5189 u78 78),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2551 49),(R Z6363 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),Z7103,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4733 u8 8) u78 78),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5457 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u38 Z2767 38),Z6692,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3566,Z7217,Z3566,Z3566⟩⟩,⟨⟨Z864,(R Z4854 u8 8),Z864,Z864⟩,⟨Z2122,(R Z5817 u106 106),Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z6885,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3759,(R Z7446 u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R Z7522 u88 88),(R u1 Z9 1)⟩,⟨(R u84 Z1010 84),(R Z4894 u8 8),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2212 u44 44),(R Z5849 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6915,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4078,Z7744,(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1285 u90 90),Z5055,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6131,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3211,Z7034,Z3211,Z3211⟩⟩,⟨⟨(R u26 Z475 26),(R Z4528 u106 106),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1606,(R (R Z5356 u86 86) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2622 113),Z6540,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3341,(R Z7138 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4763 u8 8) u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1930 38),Z5502,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2837 127),(R Z6736 u28 28),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3619,Z7268,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R (R Z7550 u88 88) u104 104),(R u65 Z34 65)⟩,⟨Z1064,(R Z4937 u86 86),Z1064,Z1064⟩,⟨(R u108 Z2287 108),Z5879,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3082,(R Z6949 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u38 Z267 38),Z4120,Z7767,(R u38 Z267 38)⟩,⟨(R Z1366 u28 28),(R Z5094 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2514 49),Z6167,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3234 63),(R Z7061 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4634,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1712,(R (R Z5397 u86 86) u106 106),Z1712,Z1712⟩,⟨(R u84 Z2680 84),Z6591,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3463,Z7162,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4798 u8 8) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1950 38),Z5640,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2875,Z6777,Z2875,Z2875⟩,⟨Z3680,(R Z7310 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3988 u8 8) u86 86),Z7611,(R u65 Z66 65)⟩,⟨(R Z1098 u30 30),(R Z4959 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2345,Z5995,Z2345,Z2345⟩,⟨(R u108 Z3111 108),(R Z6978 u28 28),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4284 u86 86),Z7814,(R u79 Z343 79)⟩,⟨(R u84 Z1437 84),(R Z5169 u78 78),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u113 Z2538 113),Z6256,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),(R Z7086 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4688,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u100 Z1800 100),(R Z5415 u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2731 113),(R Z6640 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3531,Z7200,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z792 79),(R Z4834 u8 8),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2038,(R Z5736 u106 106),Z2038,Z2038⟩,⟨Z2912,Z6862,Z2912,Z2912⟩,⟨Z3716,(R Z7398 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4030 u8 8),(R (R Z7660 u28 28) u104 104),(R u65 Z128 65)⟩,⟨Z1181,(R Z5029 u106 106),Z1181,Z1181⟩,⟨(R u38 Z2363 38),(R Z6076 u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3154 127),(R Z7009 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4360,Z7852,(R u65 Z434 65)⟩,⟨Z1499,(R Z5319 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2571 113),(R Z6391 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3292 127),(R Z7108 u28 28),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4739 u8 8),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1875 38),Z5461,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u38 Z2773 38),Z6700,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3574,Z7225,Z3574,Z3574⟩⟩,⟨⟨Z917,(R Z4858 u8 8),Z917,Z917⟩,⟨(R Z2133 u106 106),Z5823,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u26 Z2969 26),(R Z6889 u28 28),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3763,(R Z7471 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R Z7527 u88 88),(R u65 Z21 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4899 u8 8),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u108 Z2219 108),Z5855,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3037 63),(R Z6925 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4094 u106 106),(R Z7748 u104 104),(R u1 Z213 1)⟩,⟨(R u26 Z1297 26),(R (R Z5077 u78 78) u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6139,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,(R Z7039 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4538,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R Z1631 u28 28),(R (R Z5366 u86 86) u106 106),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2634 113),Z6556,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,Z7146,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4767 u8 8) u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1934 38),Z5506,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2847 127),Z6744,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,(R Z7274 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R Z7556 u88 88),(R u1 Z38 1)⟩,⟨(R Z1074 u86 86),(R Z4944 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2313,(R Z5907 u28 28),Z2313,Z2313⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6955 u88 88),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z4148 u78 78),(R Z7780 u104 104),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1381,(R Z5099 u78 78),Z1381,Z1381⟩,⟨(R u113 Z2526 113),Z6195,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3239 63),(R Z7068 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4648,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1754 100),(R (R Z5401 u86 86) u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u84 Z2686 84),Z6599,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3489,Z7171,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z755 79),(R Z4805 u8 8),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2002,Z5702,Z2002,Z2002⟩,⟨Z2880,(R Z6793 u88 88),Z2880,Z2880⟩,⟨Z3686,(R Z7341 u28 28),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4000 u8 8),Z7622,(R u65 Z70 65)⟩,⟨Z1129,Z4965,Z1129,Z1129⟩,⟨(R u38 Z2350 38),Z6023,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3115,Z6992,Z3115,Z3115⟩⟩,⟨⟨Z380,(R Z4298 u86 86),(R Z7820 u104 104),Z380⟩,⟨(R Z1443 u90 90),(R (R Z5176 u78 78) u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2543 49),Z6280,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,(R Z7092 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u108 Z601 108),Z4704,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u100 Z1847 100),(R Z5436 u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2739 113),Z6659,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,(R Z7205 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z811,(R Z4838 u8 8),Z811,Z811⟩,⟨Z2084,Z5741,Z2084,Z2084⟩,⟨(R u113 Z2940 113),(R Z6867 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3724,(R (R Z7404 u88 88) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R Z4037 u8 8),(R (R Z7670 u28 28) u104 104),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1197,(R Z5036 u106 106),Z1197,Z1197⟩,⟨Z2367,Z6091,Z2367,Z2367⟩,⟨(R u127 Z3165 127),Z7014,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4444 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R (R Z1549 u78 78) u90 90) 94),(R Z5324 u86 86),(R u94 (R (R Z1549 u78 78) u90 90) 94),(R u94 (R (R Z1549 u78 78) u90 90) 94)⟩,⟨(R u113 Z2575 113),Z6416,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3296 127),(R Z7112 u28 28),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4747 u8 8),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1897,Z5485,Z1897,Z1897⟩,⟨(R Z2801 u86 86),Z6708,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3589,(R Z7236 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u84 Z948 84),(R Z4881 u8 8),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2142,Z5833,Z2142,Z2142⟩,⟨(R u26 Z2980 26),Z6895,(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3773,(R (R Z7489 u28 28) u88 88),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R Z7537 u88 88),(R u65 Z25 65)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z4903 u8 8),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2241,Z5860,Z2241,Z2241⟩,⟨(R u127 Z3051 127),Z6933,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4100,(R Z7753 u104 104),(R u65 Z227 65)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R Z5083 u78 78) u86 86),(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R Z2476 u44 44),Z6148,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u94 Z3219 94),(R Z7046 u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),Z4545,(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5370 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,Z6564,Z2652,Z2652⟩,⟨Z3437,Z7151,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4788 u8 8) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1938 38),(R Z5601 u106 106),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2855,(R Z6750 u88 88),Z2855,Z2855⟩,⟨Z3644,Z7279,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3895 u8 8),(R Z7565 u88 88),(R u1 Z42 1)⟩,⟨Z1080,(R Z4948 u86 86),Z1080,Z1080⟩,⟨Z2326,Z5947,Z2326,Z2326⟩,⟨(R u108 Z3100 108),(R Z6959 u28 28),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4172 u78 78),(R Z7797 u104 104),(R u15 Z318 15)⟩,⟨Z1390,(R Z5124 u78 78),Z1390,Z1390⟩,⟨(R u113 Z2530 113),Z6211,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),Z7074,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z562,(R Z4660 u106 106),Z562,Z562⟩,⟨Z1783,(R Z5406 u86 86),Z1783,Z1783⟩,⟨(R u84 Z2691 84),Z6615,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3498,Z7179,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z761 15),(R Z4809 u8 8),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2022,Z5728,Z2022,Z2022⟩,⟨Z2886,(R Z6804 u88 88),Z2886,Z2886⟩,⟨Z3691,Z7361,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4007 u8 8),Z7632,(R u1 Z90 1)⟩,⟨Z1167,(R Z4995 u106 106),Z1167,Z1167⟩,⟨Z2355,Z6035,Z2355,Z2355⟩,⟨Z3124,Z6997,Z3124,Z3124⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4306 u86 86),(R Z7828 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1470 u30 30),(R Z5181 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2547 49),Z6335,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),Z7097,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4720,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u100 Z1854 100),(R Z5447 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2753,Z6667,Z2753,Z2753⟩,⟨Z3550,(R Z7212 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4847 u8 8),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2107,Z5749,Z2107,Z2107⟩,⟨(R u113 Z2952 113),Z6881,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3739,Z7421,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4041 u8 8),(R Z7683 u28 28),(R u84 Z173 84)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5041 u106 106),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6099,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3194,(R Z7019 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z452 65),Z4472,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5344 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6443,Z2594,Z2594⟩,⟨(R u127 Z3300 127),(R Z7117 u28 28),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z689,(R (R (R Z4752 u8 8) u78 78) u86 86),Z689,Z689⟩,⟨(R Z1919 u102 102),(R Z5489 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6717 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3595,Z7251,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z4885 u8 8) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2146,(R Z5840 u106 106),Z2146,Z2146⟩,⟨Z2986,Z6900,Z2986,Z2986⟩,⟨Z3797,(R Z7499 u88 88),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R (R Z7509 u28 28) u88 88),(R u1 Z5 1)⟩,⟨(R u84 Z1004 84),(R Z4890 u8 8),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2159 u44 44),(R Z5846 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6910 u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4048 u8 8),Z7740,(R u100 (R u84 Z183 84) 100)⟩,⟨Z1274,Z5047,Z1274,Z1274⟩,⟨Z2401,(R Z6116 u88 88),Z2401,Z2401⟩,⟨(R Z3203 u30 30),Z7031,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u26 Z471 26),Z4508,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5350 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2608 49),Z6535,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3325,Z7133,Z3325,Z3325⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4760 u8 8) u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u38 Z1927 38),Z5496,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2815 63),Z6730,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3616,(R Z7258 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R (R Z7546 u88 88) u104 104),(R u65 Z30 65)⟩,⟨Z1046,(R Z4917 u78 78),Z1046,Z1046⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5869,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3063 127),Z6944,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4114,Z7764,(R u65 Z239 65)⟩,⟨(R Z1362 u28 28),(R Z5089 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2493 108),Z6163,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3224,Z7052,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z529 15),(R Z4624 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5394 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6580,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3456,(R Z7157 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4795 u8 8) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1943 38),Z5629,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2871,Z6760,Z2871,Z2871⟩,⟨Z3661,Z7292,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3985 u8 8) u86 86),(R Z7598 u104 104),(R u65 Z63 65)⟩,⟨Z1089,Z4954,Z1089,Z1089⟩,⟨Z2342,Z5968,Z2342,Z2342⟩,⟨Z3108,(R Z6972 u28 28),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z335 79),(R Z4263 u86 86),Z7804,(R u79 Z335 79)⟩,⟨Z1427,(R Z5146 u78 78),Z1427,Z1427⟩,⟨(R u113 Z2535 113),Z6231,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3253 127),(R Z7082 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4678,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u100 Z1796 100),(R Z5412 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2707 49),Z6623,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3527,Z7192,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z789 79),(R Z4830 u8 8),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2029,(R Z5733 u106 106),Z2029,Z2029⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6841 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3699,Z7395,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4024 u8 8) u106 106),(R Z7650 u28 28),(R u65 Z118 65)⟩,⟨(R Z1177 u88 88),Z5009,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2360,Z6068,Z2360,Z2360⟩,⟨(R u127 Z3151 127),Z7005,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4344 u106 106),Z7838,(R u1 Z414 1)⟩,⟨(R u94 Z1481 94),(R Z5190 u78 78),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2568 113),(R Z6372 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3273 63),Z7104,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z612,(R (R Z4735 u8 8) u86 86),Z612,Z612⟩,⟨Z1871,Z5458,Z1871,Z1871⟩,⟨Z2768,Z6695,Z2768,Z2768⟩,⟨Z3569,Z7218,Z3569,Z3569⟩⟩,⟨⟨(R Z887 u20 20),(R Z4855 u8 8),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2125,(R Z5818 u106 106),Z2125,Z2125⟩,⟨Z2961,Z6886,Z2961,Z2961⟩,⟨Z3760,Z7450,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R Z7523 u88 88),(R u1 Z18 1)⟩,⟨(R u84 Z1011 84),(R Z4895 u8 8),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2214 u44 44),(R Z5850 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3018,Z6916,Z3018,Z3018⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4080,Z7745,(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1286 u90 90),(R (R Z5073 u78 78) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6132,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3212 94),Z7035,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u26 Z476 26),Z4530,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R (R Z1628 u28 28) u30 30),(R Z5360 u86 86),(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨(R u113 Z2624 113),(R Z6544 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3351,Z7139,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4764 u8 8) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1931 38),Z5503,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2840 127),Z6738,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3620,Z7269,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3878,(R (R Z7551 u88 88) u104 104),Z35⟩,⟨(R Z1070 u86 86),(R Z4939 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5883,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3092 u44 44),(R Z6950 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4128 u78 78) u86 86),Z7768,(R (R Z294 u78 78) u86 86)⟩,⟨Z1369,(R (R Z5095 u78 78) u106 106),Z1369,Z1369⟩,⟨(R u49 Z2515 49),Z6168,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),Z7062,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4636,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u38 Z1729 38),(R (R Z5398 u86 86) u106 106),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6592,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3465,Z7168,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),(R Z4800 u8 8),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,Z5647,Z1977,Z1977⟩,⟨Z2876,Z6778,Z2876,Z2876⟩,⟨Z3682,(R (R Z7313 u88 88) u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3990 u8 8),(R Z7615 u104 104),(R u65 Z67 65)⟩,⟨(R Z1100 u30 30),Z4962,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2347,Z5996,Z2347,Z2347⟩,⟨Z3112,(R Z6979 u28 28),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4286 u86 86) u106 106),Z7816,(R u79 Z344 79)⟩,⟨(R u84 Z1438 84),(R (R Z5173 u78 78) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2540 113),Z6260,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3260 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z594,Z4692,Z594,Z594⟩,⟨Z1808,(R Z5416 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2732 113),(R Z6642 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,Z7201,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z793 79),(R Z4835 u8 8),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z2044 38),(R Z5737 u106 106),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2917 49),(R Z6863 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3718,(R (R Z7399 u28 28) u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4032 u8 8),(R Z7665 u28 28),(R u65 Z129 65)⟩,⟨Z1184,Z5030,Z1184,Z1184⟩,⟨Z2364,Z6079,Z2364,Z2364⟩,⟨(R u127 Z3162 127),Z7010,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4364,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1530 94),(R (R Z5320 u86 86) u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2572 113),(R Z6395 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3293 127),(R Z7109 u28 28),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4740 u8 8),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1885,Z5462,Z1885,Z1885⟩,⟨Z2781,Z6703,Z2781,Z2781⟩,⟨Z3575,Z7226,Z3575,Z3575⟩⟩,⟨⟨Z935,(R (R Z4876 u8 8) u106 106),Z935,Z935⟩,⟨(R Z2134 u106 106),Z5824,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u26 Z2972 26),Z6891,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3764,(R Z7472 u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R Z7528 u88 88),(R u65 Z22 65)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z4900 u8 8),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u108 Z2223 108),Z5857,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3045 127),Z6930,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4095 u106 106),(R Z7750 u104 104),(R u65 Z221 65)⟩,⟨(R u26 Z1298 26),(R (R Z5080 u78 78) u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6140,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3216 94),(R Z7041 u28 28),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),Z4540,(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨(R u94 Z1644 94),(R Z5367 u86 86),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2635 113),Z6559,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,Z7148,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4784 u8 8) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1935 38),Z5507,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2849 127),Z6746,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,(R Z7275 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R Z7562 u88 88),(R u1 Z39 1)⟩,⟨Z1075,(R (R Z4945 u86 86) u106 106),Z1075,Z1075⟩,⟨Z2314,Z5915,Z2314,Z2314⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6956 u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z4160 u78 78),(R Z7781 u104 104),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1382,(R Z5100 u78 78),Z1382,Z1382⟩,⟨(R u113 Z2527 113),Z6199,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3241 63),Z7069,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4652 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5402 u86 86) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u84 Z2688 84),Z6600,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3491,Z7172,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4806 u8 8) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2015,Z5705,Z2015,Z2015⟩,⟨Z2881,(R (R Z6794 u28 28) u88 88),Z2881,Z2881⟩,⟨Z3688,(R Z7355 u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4002 u8 8),Z7629,(R u65 Z71 65)⟩,⟨Z1130,Z4980,Z1130,Z1130⟩,⟨Z2351,Z6027,Z2351,Z2351⟩,⟨(R u108 Z3116 108),Z6993,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z390,(R Z4300 u86 86),(R Z7821 u104 104),Z390⟩,⟨Z1447,(R (R Z5177 u78 78) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2544 49),Z6288,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),(R Z7093 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z603,Z4708,Z603,Z603⟩,⟨(R u100 Z1848 100),Z5439,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2743 113),Z6660,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3545,(R Z7206 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4842 u8 8) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2087,Z5744,Z2087,Z2087⟩,⟨(R u113 Z2943 113),(R Z6868 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3733,(R Z7407 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4038 u8 8),(R (R Z7671 u28 28) u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5038 u106 106),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u38 Z2368 38),Z6092,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3166 127),Z7015,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4456,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R (R Z1550 u78 78) u86 86) 94),(R Z5325 u86 86),(R u94 (R (R Z1550 u78 78) u86 86) 94),(R u94 (R (R Z1550 u78 78) u86 86) 94)⟩,⟨(R u113 Z2576 113),Z6419,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3297 127),(R Z7114 u28 28),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4748 u8 8),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1911,Z5486,Z1911,Z1911⟩,⟨(R (R Z2802 u86 86) u102 102),Z6711,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3591,(R Z7237 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z949 84),(R Z4882 u8 8),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2143,Z5835,Z2143,Z2143⟩,⟨(R u26 Z2981 26),Z6897,(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3774,(R Z7491 u88 88),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R Z7538 u88 88),(R u65 Z26 65)⟩,⟨(R (R u84 Z1022 84) u88 88),(R (R Z4905 u78 78) u86 86),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5862,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3056 127),(R Z6934 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4104,Z7755,(R u65 Z232 65)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R Z5084 u78 78) u86 86),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R Z2477 u44 44),Z6155,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3220,Z7047,Z3220,Z3220⟩⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5371 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2658,Z6567,Z2658,Z2658⟩,⟨Z3451,(R Z7152 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4791 u8 8) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1939 38),Z5604,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2859,Z6751,Z2859,Z2859⟩,⟨Z3645,Z7282,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3974 u8 8),(R Z7566 u88 88),(R u1 Z43 1)⟩,⟨Z1082,(R Z4949 u86 86),Z1082,Z1082⟩,⟨Z2329,Z5958,Z2329,Z2329⟩,⟨Z3101,(R Z6964 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z320 15),(R Z4180 u78 78),(R Z7799 u104 104),(R u15 Z320 15)⟩,⟨Z1392,(R Z5140 u78 78),Z1392,Z1392⟩,⟨(R u113 Z2531 113),Z6219,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),(R Z7075 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z565,(R Z4664 u106 106),Z565,Z565⟩,⟨(R Z1786 u36 36),(R Z5408 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6616,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3501,(R Z7181 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z762 15),(R Z4810 u8 8),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2024 u104 104),Z5729,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2896,(R Z6805 u88 88),Z2896,Z2896⟩,⟨Z3692,(R Z7380 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4008 u8 8),(R Z7644 u28 28),(R u1 Z91 1)⟩,⟨Z1168,Z4999,Z1168,Z1168⟩,⟨(R u38 Z2356 38),Z6040,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3127 63),Z6998,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4308 u86 86),(R Z7829 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1471 u30 30),(R Z5183 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2548 49),Z6336,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),Z7098,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4724,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5450,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u38 Z2756 38),Z6668,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3551,(R Z7213 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4851 u8 8),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2108,Z5750,Z2108,Z2108⟩,⟨(R u113 Z2953 113),Z6882,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3746,(R (R Z7427 u28 28) u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4042 u8 8),(R Z7685 u28 28),(R u100 Z174 100)⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6100,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨Z3198,(R Z7020 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z455,Z4484,Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5345 u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),Z6446,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4753 u8 8) u78 78),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1920 u102 102),(R Z5490 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,(R Z6724 u104 104),Z2806,Z2806⟩,⟨Z3596,Z7253,Z3596,Z3596⟩⟩,⟨⟨Z969,(R (R Z4886 u8 8) u106 106),Z969,Z969⟩,⟨Z2153,(R Z5841 u106 106),Z2153,Z2153⟩,⟨Z2992,Z6902,Z2992,Z2992⟩,⟨Z3799,(R Z7500 u88 88),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R (R Z7510 u28 28) u88 88),(R u1 Z7 1)⟩,⟨(R u84 Z1005 84),(R Z4891 u8 8),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2162 u44 44),(R Z5847 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6913,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4058 u86 86),(R Z7741 u104 104),(R u84 Z184 84)⟩,⟨(R Z1282 u90 90),Z5051,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6120,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,Z7032,Z3208,Z3208⟩⟩,⟨⟨Z472,Z4512,Z472,Z472⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5351 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6536,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3328,Z7135,Z3328,Z3328⟩⟩,⟨⟨(R Z697 u30 30),(R (R (R Z4761 u8 8) u78 78) u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z1928 38),Z5500,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2826 63),Z6731,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3617,Z7263,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R (R Z7548 u88 88) u104 104),(R u65 Z31 65)⟩,⟨Z1048,(R Z4918 u78 78),Z1048,Z1048⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5870,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3068,Z6945,Z3068,Z3068⟩⟩,⟨⟨Z244,Z4116,Z7765,Z244⟩,⟨(R Z1363 u28 28),(R Z5090 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2504 u104 104),Z6164,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3232 63),(R Z7054 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4628,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5395 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2678,Z6587,Z2678,Z2678⟩,⟨Z3458,Z7159,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4796 u8 8) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1944 38),(R Z5634 u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2872,Z6762,Z2872,Z2872⟩,⟨Z3663,(R Z7307 u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3986 u8 8) u86 86),Z7603,(R u65 Z64 65)⟩,⟨Z1092,Z4955,Z1092,Z1092⟩,⟨Z2343,(R Z5983 u28 28),Z2343,Z2343⟩,⟨(R u108 Z3109 108),(R Z6974 u28 28),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4272 u86 86),Z7807,(R u79 Z340 79)⟩,⟨(R u84 Z1428 84),(R Z5166 u78 78),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2536 113),Z6244,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3254 127),(R (R Z7083 u28 28) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4680,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u100 Z1797 100),(R Z5413 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2719 49),Z6624,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,Z7194,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z4831 u8 8) u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z2032 38),(R Z5734 u106 106),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6847,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3703,Z7396,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4026 u8 8),(R Z7651 u28 28),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),Z5010,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2361,Z6071,Z2361,Z2361⟩,⟨(R u127 Z3152 127),Z7007,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4348,Z7839,(R u1 Z415 1)⟩,⟨(R u94 Z1482 94),(R Z5191 u78 78),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2569 113),(R Z6387 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3274 63),Z7105,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z618,(R Z4736 u8 8),Z618,Z618⟩,⟨(R u38 Z1873 38),Z5459,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2769 38),Z6696,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3570,(R Z7220 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u84 Z906 84),(R Z4856 u8 8),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z2130 u106 106),(R Z5819 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,(R Z6887 u88 88),Z2965,Z2965⟩,⟨Z3761,Z7452,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R (R Z7524 u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R u84 Z1012 84),(R Z4897 u8 8),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 Z2217 108),(R Z5851 u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3024 63),(R Z6920 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z194,Z4092,Z7746,Z194⟩,⟨Z1287,(R (R Z5075 u78 78) u86 86),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6135,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3213 94),Z7036,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u26 Z478 26),Z4532,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5361 u86 86),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2632 113),Z6547,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3352,Z7143,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4765 u8 8) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1932 38),Z5504,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2841 127),Z6740,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3632,Z7270,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R Z7553 u88 88),(R u1 Z36 1)⟩,⟨(R Z1071 u86 86),(R Z4940 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5887,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R Z3093 u28 28),(R Z6951 u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4140 u78 78),(R Z7776 u104 104),(R (R Z295 u78 78) u102 102)⟩,⟨Z1371,(R Z5097 u78 78),Z1371,Z1371⟩,⟨(R u49 Z2524 49),Z6172,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3237 63),Z7066,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4640,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u38 Z1730 38),(R (R Z5399 u86 86) u106 106),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2684,Z6595,Z2684,Z2684⟩,⟨Z3467,Z7169,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z751 79),(R Z4801 u8 8),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1978,Z5650,Z1978,Z1978⟩,⟨Z2877,(R Z6779 u88 88),Z2877,Z2877⟩,⟨Z3683,(R Z7318 u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3992 u8 8),(R Z7616 u104 104),(R u65 Z68 65)⟩,⟨(R Z1101 u30 30),Z4963,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2348,Z6016,Z2348,Z2348⟩,⟨(R u108 Z3113 108),(R Z6980 u28 28),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4288 u86 86) u106 106),Z7817,(R u79 Z346 79)⟩,⟨Z1439,(R (R Z5174 u78 78) u106 106),Z1439,Z1439⟩,⟨Z2541,Z6264,Z2541,Z2541⟩,⟨(R u127 Z3261 127),(R Z7089 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4696,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1817,(R Z5417 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R Z6644 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3538,(R Z7202 u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z794 79),(R Z4836 u8 8),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2055 u8 8) u36 36),Z5738,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u49 Z2920 49),(R Z6865 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3719,(R Z7401 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4034 u8 8),(R (R Z7667 u28 28) u104 104),(R u65 Z130 65)⟩,⟨Z1186,Z5032,Z1186,Z1186⟩,⟨(R u38 Z2365 38),Z6087,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3163 127),Z7012,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4428,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),(R Z5321 u86 86),(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94)⟩,⟨(R u113 Z2573 113),(R Z6396 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3294 127),(R Z7110 u28 28),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4743 u8 8),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1886,Z5463,Z1886,Z1886⟩,⟨Z2790,Z6704,Z2790,Z2790⟩,⟨Z3578,(R Z7229 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R Z940 u20 20),(R Z4879 u8 8),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2135,Z5826,Z2135,Z2135⟩,⟨Z2977,Z6893,Z2977,Z2977⟩,⟨Z3765,Z7486,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R Z7529 u88 88),(R u65 Z23 65)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z4901 u8 8),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u108 Z2224 108),Z5858,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3049 127),Z6931,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4096 u106 106),(R Z7751 u104 104),(R u65 Z225 65)⟩,⟨(R u26 Z1308 26),(R (R (R Z5081 u78 78) u86 86) u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2454,(R Z6144 u104 104),Z2454,Z2454⟩,⟨Z3217,Z7043,Z3217,Z3217⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4542,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u94 Z1645 94),(R Z5368 u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2636 113),Z6560,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3433,Z7149,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4786 u8 8) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1936 38),Z5508,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2850 127),Z6747,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3641,(R Z7276 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R Z7563 u88 88),(R u1 Z40 1)⟩,⟨Z1077,(R Z4946 u86 86),Z1077,Z1077⟩,⟨Z2318,Z5918,Z2318,Z2318⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6957 u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R (R Z4164 u78 78) u106 106),Z7794,(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1388,(R Z5116 u78 78),Z1388,Z1388⟩,⟨(R u113 Z2528 113),Z6200,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3242 63),(R Z7070 u28 28),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4656 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1765,(R Z5404 u86 86),Z1765,Z1765⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z6604 u104 104),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3495,(R Z7174 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z758,(R Z4807 u8 8),Z758,Z758⟩,⟨Z2016,(R Z5725 u106 106),Z2016,Z2016⟩,⟨Z2883,(R Z6796 u88 88),Z2883,Z2883⟩,⟨Z3689,Z7356,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,(R Z4005 u8 8),Z7630,Z88⟩,⟨Z1153,(R Z4984 u106 106),Z1153,Z1153⟩,⟨Z2352,Z6031,Z2352,Z2352⟩,⟨(R u108 Z3117 108),(R Z6994 u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4302 u86 86),(R Z7822 u104 104),(R Z400 u88 88)⟩,⟨Z1464,(R Z5178 u78 78),Z1464,Z1464⟩,⟨(R u49 Z2545 49),Z6292,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),(R Z7094 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4712,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5440,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2744 113),Z6663,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3546,(R (R Z7208 u88 88) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4845 u8 8),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2104,Z5747,Z2104,Z2104⟩,⟨(R u113 Z2946 113),Z6879,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3735,(R Z7409 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),(R Z4039 u8 8),(R (R Z7672 u28 28) u104 104),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨(R Z1204 u20 20),(R Z5039 u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2371,Z6095,Z2371,Z2371⟩,⟨Z3177,(R Z7016 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),Z4460,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R Z5326 u86 86),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94)⟩,⟨(R u113 Z2577 113),Z6436,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3298 127),(R Z7115 u28 28),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4749 u8 8),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1912,Z5487,Z1912,Z1912⟩,⟨(R (R Z2803 u86 86) u102 102),Z6713,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3593,Z7249,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z4883 u8 8) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2144,(R Z5838 u106 106),Z2144,Z2144⟩,⟨(R u26 Z2984 26),Z6898,(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3793,(R (R Z7494 u88 88) u104 104),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R (R Z7539 u88 88) u104 104),(R u65 Z27 65)⟩,⟨Z1023,(R Z4906 u78 78),Z1023,Z1023⟩,⟨(R u108 Z2274 108),Z5864,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3057 127),Z6936,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4106,Z7757,(R u65 Z233 65)⟩,⟨(R (R u26 Z1312 26) u28 28),(R (R Z5085 u78 78) u86 86),(R (R u26 Z1312 26) u28 28),(R (R u26 Z1312 26) u28 28)⟩,⟨Z2478,Z6156,Z2478,Z2478⟩,⟨(R u94 Z3221 94),Z7049,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z517 15),Z4547,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5372 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2668 u36 36),Z6571,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3452,(R Z7154 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4792 u8 8) u86 86) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1940 38),Z5605,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2866,Z6754,Z2866,Z2866⟩,⟨Z3647,Z7288,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3976 u8 8),(R Z7576 u28 28),(R u1 Z44 1)⟩,⟨Z1083,(R Z4950 u86 86),Z1083,Z1083⟩,⟨Z2330,Z5959,Z2330,Z2330⟩,⟨(R u108 Z3105 108),Z6968,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4184 u78 78),(R Z7800 u104 104),(R u79 Z328 79)⟩,⟨Z1393,(R (R Z5141 u78 78) u106 106),Z1393,Z1393⟩,⟨(R u113 Z2532 113),Z6220,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3250 127),Z7078,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z567,(R Z4668 u106 106),Z567,Z567⟩,⟨(R Z1787 u36 36),(R Z5409 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6618,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3505,(R Z7188 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z764 15),(R Z4811 u8 8),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2025 u104 104),Z5730,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2906 u104 104),(R Z6811 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3694,(R Z7381 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4018 u8 8),(R (R Z7645 u28 28) u104 104),(R u1 Z92 1)⟩,⟨Z1171,Z5004,Z1171,Z1171⟩,⟨(R u38 Z2357 38),Z6051,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3128 63),Z6999,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4320,(R Z7830 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u94 Z1478 94),(R Z5186 u78 78),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2549 49),Z6343,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3270 63),(R Z7100 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4728,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5452,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2762,Z6671,Z2762,Z2762⟩,⟨Z3563,(R Z7214 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4852 u8 8) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2109,Z5751,Z2109,Z2109⟩,⟨(R u113 Z2955 113),Z6883,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3756,(R Z7432 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R Z4043 u8 8),(R Z7686 u28 28),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u26 Z1236 26),Z5043,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6103,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3199 u30 30),(R Z7021 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z459,(R Z4488 u106 106),Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5346 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6460 u28 28),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3318,Z7129,Z3318,Z3318⟩⟩,⟨⟨Z693,(R (R Z4755 u8 8) u78 78),Z693,Z693⟩,⟨(R Z1922 u102 102),(R Z5491 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2808 63),Z6727,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3613,Z7254,Z3613,Z3613⟩⟩,⟨⟨(R u84 Z998 84),(R (R Z4887 u8 8) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2154,(R Z5842 u106 106),Z2154,Z2154⟩,⟨Z3002,(R Z6903 u88 88),Z3002,Z3002⟩,⟨Z3800,(R (R Z7502 u28 28) u88 88),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R (R Z7511 u28 28) u88 88),(R u1 Z8 1)⟩,⟨(R u84 Z1006 84),(R Z4892 u8 8),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2189,(R Z5848 u106 106),Z2189,Z2189⟩,⟨(R (R Z3016 u90 90) u106 106),Z6914,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4060 u86 86),Z7742,(R u100 Z185 100)⟩,⟨(R Z1283 u90 90),Z5054,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6123 u28 28),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3210 94),Z7033,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u26 Z473 26),Z4524,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5352 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6539,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3333,Z7136,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4762 u8 8) u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1929 38),Z5501,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2834 127),Z6735,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3618,Z7264,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R (R Z7549 u88 88) u104 104),(R u65 Z32 65)⟩,⟨Z1063,(R Z4919 u78 78),Z1063,Z1063⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5872,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3071,(R (R Z6947 u28 28) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z247,Z4118,Z7766,Z247⟩,⟨(R Z1364 u28 28),(R Z5091 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2509 49),Z6166,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),Z7058,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4632,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5396 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2679 100),Z6588,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3462,Z7160,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4797 u8 8) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1948 38),(R Z5635 u106 106),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2874,Z6763,Z2874,Z2874⟩,⟨Z3672,(R (R Z7308 u28 28) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3987 u8 8) u86 86),Z7604,(R u65 Z65 65)⟩,⟨Z1095,Z4958,Z1095,Z1095⟩,⟨Z2344,Z5991,Z2344,Z2344⟩,⟨Z3110,(R (R Z6975 u28 28) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z341 79),(R Z4282 u86 86),Z7813,(R u79 Z341 79)⟩,⟨(R u84 Z1429 84),(R Z5168 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2537 113),(R Z6248 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3255 127),(R Z7085 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4684,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u100 Z1798 100),(R Z5414 u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2727 113),Z6627,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3530,(R Z7195 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z791 79),(R Z4832 u8 8),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z2033 38),(R Z5735 u106 106),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6855,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3708,Z7397,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4028 u8 8),(R Z7658 u28 28),(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),Z5011,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2362 38),Z6072,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3153 127),Z7008,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4356,Z7851,(R u1 Z426 1)⟩,⟨Z1491,(R Z5314 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2570 113),(R Z6388 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3291 127),Z7106,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4738 u8 8),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1874 38),Z5460,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2771,Z6699,Z2771,Z2771⟩,⟨Z3572,Z7224,Z3572,Z3572⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4857 u8 8),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2131 u106 106),(R Z5820 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2968,Z6888,Z2968,Z2968⟩,⟨Z3762,Z7464,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R Z7525 u88 88),(R u65 Z20 65)⟩,⟨(R u84 Z1016 84),(R Z4898 u8 8),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u108 Z2218 108),Z5853,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3025 63),Z6922,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4093 u106 106),Z7747,(R u1 Z200 1)⟩,⟨(R u26 Z1296 26),(R (R Z5076 u78 78) u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,Z7038,Z3214,Z3214⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4536,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1630 u30 30),(R Z5365 u86 86),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2633 113),Z6555,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,Z7144,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4766 u8 8) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1933 38),Z5505,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2846 127),(R Z6741 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3633,(R Z7272 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R Z7555 u88 88),(R u1 Z37 1)⟩,⟨(R Z1072 u86 86),(R Z4941 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2300,Z5890,Z2300,Z2300⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z6952 u88 88) u104 104),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4144 u78 78),(R Z7779 u104 104),(R (R Z296 u86 86) u102 102)⟩,⟨Z1376,(R Z5098 u78 78),Z1376,Z1376⟩,⟨(R u113 Z2525 113),(R Z6179 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3238 63),Z7067,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4644,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1736 u36 36),(R (R Z5400 u86 86) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2685 100),Z6596,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3488,Z7170,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z754 79),(R Z4802 u8 8),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2001,(R Z5690 u106 106),Z2001,Z2001⟩,⟨Z2878,Z6791,Z2878,Z2878⟩,⟨Z3684,(R Z7319 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3998 u8 8),(R Z7617 u104 104),(R u65 Z69 65)⟩,⟨(R Z1102 u30 30),Z4964,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2349,Z6019,Z2349,Z2349⟩,⟨(R u108 Z3114 108),(R Z6981 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z349,(R Z4296 u86 86),(R Z7819 u104 104),Z349⟩,⟨(R u84 Z1440 84),(R (R Z5175 u78 78) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2542 49),Z6272,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),(R Z7091 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4700,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5432,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2738 113),(R Z6648 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,(R (R Z7203 u28 28) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R Z810 u78 78),(R Z4837 u8 8),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z2083,Z5740,Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z6866 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3722,(R Z7402 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R Z4036 u8 8),(R (R Z7669 u28 28) u104 104),Z141⟩,⟨Z1191,Z5033,Z1191,Z1191⟩,⟨(R u38 Z2366 38),Z6088,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3164 127),Z7013,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4440,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5323 u86 86),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2574 113),Z6411,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3295 127),(R (R Z7111 u28 28) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4744 u8 8) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1891,(R Z5481 u106 106),Z1891,Z1891⟩,⟨(R Z2800 u102 102),Z6707,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3579,(R (R Z7231 u28 28) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R Z941 u20 20),(R Z4880 u8 8),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2141,Z5827,Z2141,Z2141⟩,⟨(R u26 Z2978 26),(R Z6894 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3767,Z7488,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R Z7530 u88 88),(R u65 Z24 65)⟩,⟨(R u84 Z1020 84),(R Z4902 u8 8),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2229,Z5859,Z2229,Z2229⟩,⟨(R u127 Z3050 127),(R Z6932 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4098,(R Z7752 u104 104),(R u65 Z226 65)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R Z5082 u78 78) u86 86),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R Z2475 u44 44),Z6147,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u94 Z3218 94),Z7044,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z4544,(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R Z1657 u88 88),(R Z5369 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2647,Z6563,Z2647,Z2647⟩,⟨Z3434,Z7150,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4787 u8 8) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1937 38),Z5600,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2852 127),Z6749,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3642,(R Z7277 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R Z7564 u88 88),(R u1 Z41 1)⟩,⟨Z1079,(R Z4947 u86 86),Z1079,Z1079⟩,⟨Z2319,Z5939,Z2319,Z2319⟩,⟨Z3099,(R Z6958 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z315 15),(R Z4168 u78 78),Z7796,(R u15 Z315 15)⟩,⟨Z1389,(R (R Z5120 u78 78) u106 106),Z1389,Z1389⟩,⟨(R u113 Z2529 113),Z6203,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3247 63),Z7072,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4658 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1782,(R Z5405 u86 86),Z1782,Z1782⟩,⟨(R u100 Z2690 100),Z6607,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3496,Z7175,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z759 15),(R Z4808 u8 8),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2019,Z5726,Z2019,Z2019⟩,⟨Z2884,(R (R Z6799 u88 88) u104 104),Z2884,Z2884⟩,⟨Z3690,Z7360,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4006 u8 8),Z7631,(R u1 Z89 1)⟩,⟨Z1155,Z4988,Z1155,Z1155⟩,⟨(R u38 Z2353 38),Z6032,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3119,Z6995,Z3119,Z3119⟩⟩,⟨⟨(R Z401 u104 104),(R Z4304 u86 86),(R Z7827 u104 104),(R Z401 u104 104)⟩,⟨(R Z1468 u30 30),(R Z5179 u78 78),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2546 49),Z6311,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),(R Z7095 u28 28),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z605,Z4716,Z605,Z605⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5441,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2745 113),Z6664,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3547,(R Z7211 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4846 u8 8),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2105,Z5748,Z2105,Z2105⟩,⟨(R u113 Z2947 113),Z6880,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3738,(R Z7410 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),(R Z4040 u8 8),(R Z7677 u28 28),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z5040 u106 106),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z2377,Z6096,Z2377,Z2377⟩,⟨Z3185,(R Z7018 u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z450 65),Z4468,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R Z5341 u86 86),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94)⟩,⟨Z2593,Z6440,Z2593,Z2593⟩,⟨(R u127 Z3299 127),(R Z7116 u28 28),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4750 u8 8),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1918 u102 102),(R Z5488 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6714,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3594,(R Z7250 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u84 Z951 84),(R (R Z4884 u8 8) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2145,(R Z5839 u106 106),Z2145,Z2145⟩,⟨(R u26 Z2985 26),Z6899,(R u26 Z2985 26),(R u26 Z2985 26)⟩,⟨Z3794,(R Z7498 u88 88),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R Z7542 u88 88),(R u65 Z28 65)⟩,⟨Z1025,(R Z4910 u78 78),Z1025,Z1025⟩,⟨(R u108 Z2275 108),Z5866,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3061 127),(R Z6939 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4108,Z7758,(R u65 Z237 65)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R Z5086 u78 78) u86 86),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R Z2479 u44 44),Z6159,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u94 Z3222 94),Z7050,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z518 15),Z4548,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5390 u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6572,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3454,(R Z7155 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4793 u8 8) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1941 38),Z5606,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2869,Z6756,Z2869,Z2869⟩,⟨Z3649,Z7290,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3978 u8 8) u78 78),(R Z7590 u104 104),(R u1 Z45 1)⟩,⟨Z1086,(R Z4951 u86 86),Z1086,Z1086⟩,⟨Z2331,Z5960,Z2331,Z2331⟩,⟨Z3106,Z6969,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z331 79),(R Z4188 u78 78),(R Z7801 u104 104),(R u79 Z331 79)⟩,⟨(R u84 Z1425 84),(R Z5144 u78 78),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2533 113),Z6223,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3251 127),Z7080,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z576,(R Z4672 u106 106),Z576,Z576⟩,⟨(R Z1788 u36 36),(R Z5410 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z6619,Z2700,Z2700⟩,⟨Z3506,Z7189,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z765 15),(R Z4812 u8 8),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2027 u104 104),Z5731,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2907 u88 88),Z6817,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3696,(R Z7382 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4020 u8 8),(R Z7646 u28 28),(R u1 Z104 1)⟩,⟨Z1174,(R Z5005 u106 106),Z1174,Z1174⟩,⟨Z2358,Z6063,Z2358,Z2358⟩,⟨(R u63 Z3139 63),Z7000,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4328,(R Z7831 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u94 Z1479 94),(R Z5187 u78 78),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2550 49),(R (R Z6356 u28 28) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3271 63),Z7101,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4732,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5456,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u38 Z2763 38),Z6691,(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3564,(R Z7215 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4853 u8 8),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2121,Z5752,Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z6884,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3758,(R Z7433 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4044 u8 8),(R Z7687 u28 28),(R u84 Z179 84)⟩,⟨(R u26 Z1239 26),Z5045,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z6104,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R Z3200 u30 30),Z7023,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u26 Z462 26),Z4500,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5348 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6480 u28 28),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,(R Z7130 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4756 u8 8) u78 78),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u38 Z1925 38),(R Z5492 u106 106),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2811 63),Z6728,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3614,Z7255,Z3614,Z3614⟩⟩,⟨⟨(R u84 Z999 84),(R (R Z4888 u8 8) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2155,(R Z5843 u106 106),Z2155,Z2155⟩,⟨(R Z3012 u106 106),(R Z6905 u28 28),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3823,(R (R (R Z7505 u28 28) u88 88) u104 104),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33359 ok33359)

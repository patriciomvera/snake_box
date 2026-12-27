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
private def s20389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080969471201902620) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 8707601867903835865096) (lf 1466419) (lf 1466419)) (node (lf 1621361844068098148) (lf 9002902918560800620594) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3490145)) (node (node (lf 11476787339) (lf 1080959575597432878) (lf 11476787339) (lf 11476787339)) (node (lf 17248559289) (lf 1062950676525318156) (lf 17248559289) (lf 17248559289)) (lf 132507124990184) (lf 13086588952)) (node (node (lf 3959660571) (lf 1004413776973873164) (lf 3959660571) (lf 3959660571)) (node (lf 1695823) (lf 9002920916466635718676) (lf 1695823) (lf 1695823)) (lf 17249050869) (lf 113259361976344)) (node (node (lf 11208532105) (lf 122609640030256) (lf 11208532105) (lf 11208532105)) (node (lf 778319) (lf 1062950678270148646) (lf 778319) (lf 778319)) (lf 3326245) (lf 138548129792120))) (node (node (node (lf 7158066364012550996100) (lf 864791188308672556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1499191) (lf 1062924286098538504) (lf 1499191) (lf 1499191)) (node (lf 16846250187) (lf 1062957276547874884) (lf 16846250187) (lf 16846250187)) (lf 3252619)) (node (node (lf 9731956871) (lf 1080963973644025910) (lf 9731956871) (lf 9731956871)) (node (lf 56630687948871) (lf 1098955282677628940) (lf 56630687948871) (lf 56630687948871)) (lf 16309182643) (lf 13087211548)) (node (node (lf 270363) (lf 122605479264276) (lf 270363) (lf 270363)) (node (lf 12470512451469747699730) (lf 9002776810074652622884) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2056431) (lf 95667175669804)) (node (node (lf 32438747504683) (lf 134155385372788) (lf 32438747504683) (lf 32438747504683)) (node (lf 1990885) (lf 8707664936990316838954) (lf 1990885) (lf 1990885)) (lf 3375413) (lf 138546786959384))) (node (node (node (lf 13221601413) (lf 1135012667535654956) (lf 13221601413) (lf 13221601413)) (node (lf 12953526455) (lf 738667310071709708) (lf 12953526455) (lf 12953526455)) (node (lf 1135039063399416036) (lf 891820483728162884) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3441023)) (node (node (lf 5570207763) (lf 113257751511118) (lf 5570207763) (lf 5570207763)) (node (lf 127556637982856) (lf 9002758786880050085908) (lf 127556637982856) (lf 127556637982856)) (lf 16577781943) (lf 138551552344108)) (node (node (lf 8191210140627507527822) (lf 1004418176631062564) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16443285653) (lf 9002812838871671652388) (lf 16443285653) (lf 16443285653)) (lf 8657838145) (lf 95667176079406)) (node (node (lf 24741897609229) (lf 1004423676739420234) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852630117) (lf 107764488110128) (lf 7852630117) (lf 7852630117)) (lf 3408193) (lf 1080969471201902616))) (node (node (node (lf 13355901063) (lf 1135039055815114796) (lf 13355901063) (lf 13355901063)) (node (lf 16913006778) (lf 801717702841729036) (lf 16913006778) (lf 16913006778)) (node (lf 16040911023) (lf 8707908146763358076998) (lf 16040911023) (lf 16040911023)) (lf 107215269789760)) (node (node (lf 1946329093) (lf 1004393985495842824) (lf 1946329093) (lf 1946329093)) (node (lf 7315480645) (lf 8560090972305744085012) (lf 7315480645) (lf 7315480645)) (lf 16846315739) (lf 1135014321366990912)) (node (node (lf 1466531) (lf 1062972118746890278) (lf 1466531) (lf 1466531)) (node (lf 6510321755) (lf 990882084149657636) (lf 6510321755) (lf 6510321755)) (lf 3424537) (lf 1080969473349779520)) (node (node (lf 131403384971407) (lf 1099008066416705644) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449944167) (lf 990902974870536240) (lf 7449944167) (lf 7449944167)) (lf 3457359) (lf 5771722780)))) (node (node (node (node (lf 1106053) (lf 131948912230428) (lf 1106053) (lf 1106053)) (node (lf 133603213631667) (lf 7453250292487068925960) (lf 133603213631667) (lf 133603213631667)) (node (lf 1908965) (lf 1062947375842721842) (lf 1908965) (lf 1908965)) (lf 3195235)) (node (node (lf 1155085) (lf 9298140893534214635566) (lf 1155085) (lf 1155085)) (node (lf 581699) (lf 8117450174931155845132) (lf 581699) (lf 581699)) (lf 1990771) (lf 119859854393368)) (node (node (lf 14698111123) (lf 1044957718492545036) (lf 14698111123) (lf 14698111123)) (node (lf 131405532717255) (lf 1098959680724140052) (lf 131405532717255) (lf 131405532717255)) (lf 16980549853) (lf 131951059927064)) (node (node (lf 15637733513) (lf 122607895986226) (lf 15637733513) (lf 15637733513)) (node (lf 12986944728738600452128) (lf 891803991053746214) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162411) (lf 6442680344))) (node (node (node (lf 4630585349) (lf 1080963973643681836) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544503480342) (lf 6051198665889813790732) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7584194667) (lf 111063023091786) (lf 7584194667) (lf 7584194667)) (lf 3449251)) (node (node (lf 13892706443) (lf 8043708263219759530048) (lf 13892706443) (lf 13892706443)) (node (lf 15503843527) (lf 9003074034455920082956) (lf 15503843527) (lf 15503843527)) (lf 8389599349) (lf 107215269134380)) (node (node (lf 188431) (lf 1062972117538930708) (lf 188431) (lf 188431)) (node (lf 1089990970752647314) (lf 891802890870849572) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1958079) (lf 113259361976364)) (node (node (lf 90068884478223274941366282) (lf 1004418178778546244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1990887) (lf 882798990822244394) (lf 1990887) (lf 1990887)) (lf 3359031) (lf 927837185984806936))) (node (node (node (lf 7231862348606289805445) (lf 119852807929900) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11584834533905444192282) (lf 828753600296828940) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 138554371817700) (lf 8707773037675025088580) (lf 138554371817700) (lf 138554371817700)) (lf 13087408152)) (node (node (lf 12013707411) (lf 1080983764853325914) (lf 12013707411) (lf 12013707411)) (node (lf 58829979607051) (lf 801722100888240148) (lf 58829979607051) (lf 58829979607051)) (lf 1693419988264583272) (lf 95668451344430)) (node (node (lf 6509830173) (lf 1099000915631702052) (lf 6509830173) (lf 6509830173)) (node (lf 51133398278219) (lf 990893084097871908) (lf 51133398278219) (lf 51133398278219)) (lf 3162371) (lf 864791193677463606)) (node (node (lf 59926672416805) (lf 122610311200848) (lf 59926672416805) (lf 59926672416805)) (node (lf 7852564517) (lf 129754720993328) (lf 7852564517) (lf 7852564517)) (lf 3547567) (lf 6443155480))) (node (node (node (lf 145137145552900) (lf 9297978763947629002798) (lf 145137145552900) (lf 145137145552900)) (node (lf 516155) (lf 990868890009862156) (lf 516155) (lf 516155)) (node (lf 62129856716849) (lf 1062970465587003472) (lf 62129856716849) (lf 62129856716849)) (lf 13087408214)) (node (node (lf 3691192343) (lf 1004413776705437704) (lf 3691192343) (lf 3691192343)) (node (lf 7315480589) (lf 101165002522644) (lf 7315480589) (lf 7315480589)) (lf 16846119099) (lf 13087014998)) (node (node (lf 10773348923200854310916) (lf 122607895920682) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6241869853) (lf 8560280132286187012132) (lf 6241869853) (lf 6241869853)) (lf 3440925) (lf 1080977169931173966)) (node (node (lf 1071961176664260750) (lf 630578719991365640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986798663) (lf 129749620490288) (lf 7986798663) (lf 7986798663)) (lf 3359063) (lf 138546786959388)))) (node (node (node (node (lf 1597573) (lf 131948912312348) (lf 1597573) (lf 1597573)) (node (lf 1089973376418857106) (lf 990866690986606600) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7315742763) (lf 9003001997752602951730) (lf 7315742763) (lf 7315742763)) (lf 3178857)) (node (node (lf 79174300680324) (lf 1080959576134516782) (lf 79174300680324) (lf 79174300680324)) (node (lf 1630403) (lf 8707754992490189996044) (lf 1630403) (lf 1630403)) (lf 16577896691) (lf 13087211544)) (node (node (lf 981886983751221386) (lf 1004393986301149204) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1071978770998018190) (lf 9003074038853966594068) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1056887) (lf 95667175669788)) (node (node (lf 15637880969) (lf 1062972119552196658) (lf 15637880969) (lf 15637880969)) (node (lf 843877) (lf 9003074048749571244070) (lf 843877) (lf 843877)) (lf 3408175) (lf 102258474057752))) (node (node (node (lf 2483200005) (lf 102261024309292) (lf 2483200005) (lf 2483200005)) (node (lf 135802102669479) (lf 7231790286609372577804) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389533805) (lf 127555697705040) (lf 8389533805) (lf 8389533805)) (lf 3219847)) (node (node (lf 79724190736521) (lf 1080969471202082880) (lf 79724190736521) (lf 79724190736521)) (node (lf 15637995717) (lf 7231862348601457147924) (lf 15637995717) (lf 15637995717)) (lf 138554908754148) (lf 119859854393388)) (node (node (lf 1319055) (lf 1004396186398179364) (lf 1319055) (lf 1319055)) (node (lf 1728661) (lf 1062939679261065252) (lf 1728661) (lf 1728661)) (lf 8658067569) (lf 131951059927084)) (node (node (lf 837765199679471754) (lf 1099000917779185732) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1990851) (lf 1062942977796210730) (lf 1990851) (lf 1990851)) (lf 3522871) (lf 95665565057048))) (node (node (node (lf 2617319431) (lf 119853210615852) (lf 2617319431) (lf 2617319431)) (node (lf 12550824091) (lf 9002758782482003574796) (lf 12550824091) (lf 12550824091)) (node (lf 7449731119) (lf 1098986069003206724) (lf 7449731119) (lf 7449731119)) (lf 95668451541038)) (node (node (lf 12013756563) (lf 131949449314400) (lf 12013756563) (lf 12013756563)) (node (lf 1053955576127045770) (lf 990873288056373268) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8389615675) (lf 927848738507571264)) (node (node (lf 12953329809) (lf 122607895887910) (lf 12953329809) (lf 12953329809)) (node (lf 104576584825608357357895706) (lf 882795692287361060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293443) (lf 1080963975791640630)) (node (node (lf 1433647) (lf 1004423677276291154) (lf 1433647) (lf 1433647)) (node (lf 15638241445) (lf 990899676335603760) (lf 15638241445) (lf 15638241445)) (lf 3342661) (lf 8053850136))) (node (node (node (lf 1138699) (lf 864786791738638382) (lf 1138699) (lf 1138699)) (node (lf 1564859) (lf 828760197366693900) (lf 1564859) (lf 1564859)) (node (lf 70926084186161) (lf 8707908158857985982556) (lf 70926084186161) (lf 70926084186161)) (lf 131952335257712)) (node (node (lf 13745439023113) (lf 1004384090159480844) (lf 13745439023113) (lf 13745439023113)) (node (lf 7315628113) (lf 1098979474081218580) (lf 7315628113) (lf 7315628113)) (lf 14020102025499227619436) (lf 13087211616)) (node (node (lf 10847144907794593103878) (lf 1004423674591936554) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 68725987057693) (lf 9003074047650059616292) (lf 68725987057693) (lf 68725987057693)) (lf 3359007) (lf 119856431890522)) (node (node (lf 62125695688749) (lf 6051198663690790535176) (lf 62125695688749) (lf 62125695688749)) (node (lf 15638257831) (lf 1098999263142838320) (lf 15638257831) (lf 15638257831)) (lf 3359067) (lf 95663954444316)))) (node (node (node (node (lf 1335435) (lf 95663283355692) (lf 1335435) (lf 1335435)) (node (lf 7852040213) (lf 101164197216264) (lf 7852040213) (lf 7852040213)) (node (lf 15906726091) (lf 909834889216999492) (lf 15906726091) (lf 15906726091)) (lf 3342701)) (node (node (lf 5301723147) (lf 8855301946572114755638) (lf 5301723147) (lf 5301723147)) (node (lf 1459221259480481796) (lf 8707773006888699510796) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577880275) (lf 107215269134364)) (node (node (lf 10478164982626875818004) (lf 122607895740436) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 62128917192783) (lf 765702099828031524) (lf 62128917192783) (lf 62128917192783)) (lf 2105591) (lf 113259361976348)) (node (node (lf 1044936279761125512) (lf 122608835559494) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 843811) (lf 93463857463338) (lf 843811) (lf 843811)) (lf 3244337) (lf 119852807585816))) (node (node (node (lf 10000343173) (lf 105558888153132) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925158) (lf 6272631652368769122316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389500973) (lf 1098999267706437724) (lf 8389500973) (lf 8389500973)) (lf 3539325)) (node (node (lf 87970662170764) (lf 1080969471739166784) (lf 87970662170764) (lf 87970662170764)) (node (lf 1908933) (lf 8560027921910960783380) (lf 1908933) (lf 1908933)) (lf 8121147479) (lf 131948912074796)) (node (node (lf 1826971) (lf 1004410480049553444) (lf 1826971) (lf 1826971)) (node (lf 2007237) (lf 7305712384087305895972) (lf 2007237) (lf 2007237)) (lf 8658034785) (lf 837765197866680366)) (node (node (lf 8633913991695749628042) (lf 1062972120894373958) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315726437) (lf 882803388063301680) (lf 7315726437) (lf 7315726437)) (lf 3506491) (lf 1080966172666970136))) (node (node (node (lf 13355786375) (lf 131948912312364) (lf 13355786375) (lf 13355786375)) (node (lf 138001260044443) (lf 765688907835981836) (lf 138001260044443) (lf 138001260044443)) (node (lf 16175194287) (lf 9003074065242245660740) (lf 16175194287) (lf 16175194287)) (lf 102265521307706)) (node (node (lf 1220629) (lf 122608834625599) (lf 1220629) (lf 1220629)) (node (lf 6241787979) (lf 828760197903564820) (lf 6241787979) (lf 6241787979)) (lf 16980599027) (lf 107215269396544)) (node (node (lf 417827) (lf 122606687223846) (lf 417827) (lf 417827)) (node (lf 9224371956933029675162) (lf 9002893903664964468772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293449) (lf 102264246042682)) (node (node (lf 91277957943850287122169870) (lf 1062972122370768988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443547813) (lf 108857020432432) (lf 16443547813) (lf 16443547813)) (lf 3457357) (lf 95660598984732))) (node (node (node (lf 9597722763) (lf 864786794020339758) (lf 9597722763) (lf 9597722763)) (node (lf 1441222253865320496) (lf 909828289194442764) (lf 1441222253865320496) (lf 1441222253865320496)) (lf 111225898279995991998988336) (lf 13087408248)) (node (node (lf 1261021641035644936) (lf 1004400582834143244) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 6241689613) (lf 8707745989688981749780) (lf 6241689613) (lf 6241689613)) (lf 16980599029) (lf 95667175669784)) (node (node (lf 15503581351) (lf 14966784048) (lf 15503581351) (lf 15503581351)) (node (lf 1826911) (lf 990883183661023270) (lf 1826911) (lf 1826911)) (lf 3178789) (lf 9664659552)) (node (node (lf 11216124835161333678124) (lf 738665108900970504) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16577781927) (lf 990893085037396018) (lf 16577781927) (lf 16577781927)) (lf 3375457) (lf 1080963973643681820))))) (node (node (node (node (node (lf 548869) (lf 105561169854492) (lf 548869) (lf 548869)) (node (lf 3959873587) (lf 9002749773083725561864) (lf 3959873587) (lf 3959873587)) (node (lf 1908967) (lf 9002920932959310135346) (lf 1908967) (lf 1908967)) (lf 3514795)) (node (node (lf 11476885643) (lf 981880382721572910) (lf 11476885643) (lf 11476885643)) (node (lf 1153027620231119008) (lf 1098979473544347660) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 140753663541484) (lf 105564055535640)) (node (node (lf 6107144219) (lf 122604942393356) (lf 6107144219) (lf 6107144219)) (node (lf 44535523139655) (lf 990873288056635412) (lf 44535523139655) (lf 44535523139655)) (lf 17249050861) (lf 9664380952)) (node (node (lf 15637733541) (lf 122610311200816) (lf 15637733541) (lf 15637733541)) (node (lf 1827035) (lf 882796791798988838) (lf 1827035) (lf 1827035)) (lf 3162407) (lf 2953019416))) (node (node (node (lf 872488965) (lf 927841584031383596) (lf 872488965) (lf 872488965)) (node (lf 11437260579116744491030) (lf 1098953083654373384) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16846250155) (lf 1098986073566904388) (lf 16846250155) (lf 16846250155)) (lf 3375481)) (node (node (lf 11745239183) (lf 1080963974181027894) (lf 11745239183) (lf 11745239183)) (node (lf 47834057990151) (lf 8707854071681992327180) (lf 47834057990151) (lf 47834057990151)) (lf 9224480056519836713138) (lf 138551552344092)) (node (node (lf 270359) (lf 1004418175557320724) (lf 270359) (lf 270359)) (node (lf 12470512453668770955282) (lf 801730896981262372) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2056415) (lf 100065222246444)) (node (node (lf 25841543503883) (lf 1004411581708681284) (lf 25841543503883) (lf 25841543503883)) (node (lf 1876163) (lf 1062950678538584106) (lf 1876163) (lf 1876163)) (lf 3391797) (lf 819750793317302296))) (node (node (node (lf 11074183301) (lf 113256140750892) (lf 11074183301) (lf 11074183301)) (node (lf 12886417590) (lf 8560027917512914272268) (lf 12886417590) (lf 12886417590)) (node (lf 1135039063399416036) (lf 909834882237677636) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 10939924547)) (node (node (lf 5570453523) (lf 1080977168320561230) (lf 5570453523) (lf 5570453523)) (node (lf 1663051) (lf 828755799856988180) (lf 1663051) (lf 1663051)) (lf 135805928259766) (lf 878307492130979886)) (node (node (lf 1318945) (lf 1004423674189283364) (lf 1318945) (lf 1318945)) (node (lf 1098999269451923604) (lf 882806693040783396) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 17249050865) (lf 1080959577745129518)) (node (node (lf 59926403964965) (lf 1044957722653294666) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315693637) (lf 12348686384) (lf 7315693637) (lf 7315693637)) (lf 3440961) (lf 105561169854488))) (node (node (node (lf 13356032135) (lf 138546787581996) (lf 13356032135) (lf 13356032135)) (node (lf 2064570) (lf 101164465389580) (lf 2064570) (lf 2064570)) (node (lf 16040714415) (lf 990902974870585418) (lf 16040714415) (lf 16040714415)) (lf 113260637585486)) (node (node (lf 10000416900) (lf 122604673695752) (lf 10000416900) (lf 10000416900)) (node (lf 5033730061) (lf 8707664924895688933396) (lf 5033730061) (lf 5033730061)) (lf 16846315707) (lf 113262784593998)) (node (node (lf 1351717) (lf 1099000915765919782) (lf 1351717) (lf 1351717)) (node (lf 68725987057755) (lf 1044925280483409956) (lf 68725987057755) (lf 68725987057755)) (lf 3490073) (lf 105562780926016)) (node (node (lf 131403384938639) (lf 5460866824533992112136) (lf 131403384938639) (lf 131403384938639)) (node (lf 7986815079) (lf 1062960569982206000) (lf 7986815079) (lf 7986815079)) (lf 3490127) (lf 6442811420)))) (node (node (node (node (lf 1138821) (lf 119853210615836) (lf 1138821) (lf 1138821)) (node (lf 837769598262853778) (lf 101164196954120) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1974505) (lf 1098976173398556722) (lf 1974505) (lf 1974505)) (lf 3260771)) (node (node (lf 3020136461) (lf 1080959575597514798) (lf 3020136461) (lf 3020136461)) (node (lf 614467) (lf 8560172032700990390284) (lf 614467) (lf 614467)) (lf 7852679251) (lf 10939531288)) (node (node (lf 12550627467) (lf 1062972117002059788) (lf 12550627467) (lf 12550627467)) (node (lf 1071978770998051014) (lf 8560280123490093989908) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16980484317) (lf 9664659480)) (node (node (lf 12416491657) (lf 1004410480989077554) (lf 12416491657) (lf 12416491657)) (node (lf 12987084341976450695200) (lf 1044926379995037734) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326251) (lf 131948911755288))) (node (node (node (lf 1409392645) (lf 100063611633708) (lf 1409392645) (lf 1409392645)) (node (lf 101717107957927) (lf 666609713886167052) (lf 101717107957927) (lf 101717107957927)) (node (lf 68726792478765) (lf 990902981044699210) (lf 68726792478765) (lf 68726792478765)) (lf 3506553)) (node (node (lf 11745222791) (lf 927847082797678656) (lf 11745222791) (lf 11745222791)) (node (lf 13893165191) (lf 6272631656766815633428) (lf 13893165191) (lf 13893165191)) (lf 8121131109) (lf 113260637044780)) (node (node (lf 86441664369572614215221262) (lf 1098983322371915796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1810643) (lf 90165322580004) (lf 1810643) (lf 1810643)) (lf 9445859000902036996286) (lf 9664380972)) (node (node (lf 90068884532266470469812234) (lf 1004423676336767044) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1892547) (lf 8560172049193664806954) (lf 1892547) (lf 1892547)) (lf 3408183) (lf 981880382318559256))) (node (node (node (lf 1105927) (lf 6443155500) (lf 1105927) (lf 1105927)) (node (lf 11585104751532957909018) (lf 7231871351402665394188) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138554573168868) (lf 990899676335702084) (lf 138554573168868) (lf 138554573168868)) (lf 10939924508)) (node (node (lf 14161191059) (lf 1135026961187078234) (lf 14161191059) (lf 14161191059)) (node (lf 129207314800843) (lf 101165002260500) (lf 129207314800843) (lf 129207314800843)) (lf 1693423836756623464) (lf 107214061633582)) (node (node (lf 4362346521) (lf 1004396186532397094) (lf 4362346521) (lf 4362346521)) (node (lf 51133398278171) (lf 1062950678135930916) (lf 51133398278171) (lf 51133398278171)) (lf 3187075) (lf 927841588460765238)) (node (node (lf 59926672416781) (lf 127558314950736) (lf 59926672416781) (lf 59926672416781)) (node (lf 6778560549) (lf 134152767569968) (lf 6778560549) (lf 6778560549)) (lf 3178821) (lf 131948912230424))) (node (node (node (lf 9731907717) (lf 837765194645454894) (lf 9731907717) (lf 9731907717)) (node (lf 516151) (lf 1044912086343614476) (lf 516151) (lf 516151)) (node (lf 70926084186217) (lf 1098999263142838352) (lf 70926084186217) (lf 70926084186217)) (lf 119857707352154)) (node (node (lf 5838675991) (lf 1004423672310235144) (lf 5838675991) (lf 5838675991)) (node (lf 6241787973) (lf 990893083024130068) (lf 6241787973) (lf 6241787973)) (lf 68727732019293) (lf 131954482479190)) (node (node (lf 15369281669) (lf 1004410480452206634) (lf 15369281669) (lf 15369281669)) (node (lf 68725718605853) (lf 8707854084876131860516) (lf 68725718605853) (lf 68725718605853)) (lf 3473693) (lf 113259362320462)) (node (node (lf 1071961176664227982) (lf 8559919828922833928200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6912794663) (lf 134148203872304) (lf 6912794663) (lf 6912794663)) (lf 3424599) (lf 819750793317302300)))) (node (node (node (node (lf 1138823) (lf 138546787385372) (lf 1138823) (lf 1138823)) (node (lf 3422855189) (lf 1062924286098276360) (lf 3422855189) (lf 3422855189)) (node (lf 7181262891) (lf 9003056040948131495986) (lf 7181262891) (lf 7181262891)) (lf 3211625)) (node (node (lf 9664831626) (lf 9298239972726016966702) (lf 9664831626) (lf 9664831626)) (node (lf 1663171) (lf 909804095912099852) (lf 1663171) (lf 1663171)) (lf 16846332147) (lf 138549404860440)) (node (node (lf 51129237069837) (lf 1004396185324437524) (lf 51129237069837) (lf 51129237069837)) (node (lf 8781650092016033906830) (lf 747687701318516772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1007735) (lf 100065222246428)) (node (node (lf 101166211170440) (lf 1098983324385181746) (lf 101166211170440) (lf 101166211170440)) (node (lf 876647) (lf 101166478655530) (lf 876647) (lf 876647)) (lf 3506479) (lf 105557411594264))) (node (node (node (lf 4630683653) (lf 1080966172666970156) (lf 4630683653) (lf 4630683653)) (node (lf 100617327796375) (lf 666609716033650700) (lf 100617327796375) (lf 100617327796375)) (node (lf 68727060930605) (lf 129754720993360) (lf 68727060930605) (lf 68727060930605)) (lf 3391869)) (node (node (lf 720655664502898824) (lf 981890278326222912) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 13356277897) (lf 7305649324896429572116) (lf 13356277897) (lf 13356277897)) (lf 2023543) (lf 10939531308)) (node (node (lf 1564833) (lf 105014366699556) (lf 1564833) (lf 1564833)) (node (lf 1810629) (lf 1098968476816900132) (lf 1810629) (lf 1810629)) (lf 8658067553) (lf 9664659500)) (node (node (lf 1053944579064422562) (lf 1004413780866187334) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1990819) (lf 8707908131370195288106) (lf 1990819) (lf 1990819)) (lf 3359035) (lf 1135002771930857496))) (node (node (node (lf 4764803079) (lf 1080983764853276716) (lf 4764803079) (lf 4764803079)) (node (lf 16845856947) (lf 765688905688498188) (lf 16845856947) (lf 16845856947)) (node (lf 16175194347) (lf 8707854102468317904964) (lf 16175194347) (lf 16175194347)) (lf 107214061830190)) (node (node (lf 14161240211) (lf 1135039055815114848) (lf 14161240211) (lf 14161240211)) (node (lf 1053962173196812426) (lf 1044916484390125588) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8255332443) (lf 105564055715904)) (node (node (lf 303139) (lf 1004410480183771174) (lf 303139) (lf 303139)) (node (lf 104576584825607806998102042) (lf 8117450188125295378468) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3350935) (lf 100065222787126)) (node (node (lf 26941189349415) (lf 1062972121699680338) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443613413) (lf 1044942872669356080) (lf 16443613413) (lf 16443613413)) (lf 3162439) (lf 138546787385368))) (node (node (node (lf 2885787659) (lf 8043645202929371578414) (lf 2885787659) (lf 2885787659)) (node (lf 1564855) (lf 8117369110137863028748) (lf 1564855) (lf 1564855)) (node (lf 62129722499121) (lf 9003074085033454960744) (lf 62129722499121) (lf 62129722499121)) (lf 131951059927107)) (node (node (lf 18143619751945) (lf 1004392886252634124) (lf 18143619751945) (lf 18143619751945)) (node (lf 6241787917) (lf 7453367392674450538516) (lf 6241787917) (lf 6241787917)) (lf 14020102025499227619420) (lf 138551552344184)) (node (node (lf 10847144912192639614982) (lf 1062972119015325738) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8389369885) (lf 101166210220070) (lf 8389369885) (lf 8389369885)) (lf 3440927) (lf 1080983767000940634)) (node (node (lf 62126769446959) (lf 6567707497755597504520) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040911047) (lf 1062977062656868400) (lf 16040911047) (lf 16040911047)) (lf 3391835) (lf 1080959575597105180)))) (node (node (node (node (lf 1597579) (lf 95663954444332) (lf 1597579) (lf 1597579)) (node (lf 169328146415636) (lf 882780299124572168) (lf 169328146415636) (lf 169328146415636)) (node (lf 15906726059) (lf 107764488208452) (lf 15906726059) (lf 15906726059)) (lf 3457393)) (node (node (lf 5301723143) (lf 864791192066850870) (lf 5301723143) (lf 5301723143)) (node (lf 1876165) (lf 990868890010124300) (lf 1876165) (lf 1876165)) (lf 16577880243) (lf 113262784528412)) (node (node (lf 10478164982626875817996) (lf 1004410478975811604) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7584096337) (lf 828755800930730020) (lf 7584096337) (lf 7584096337)) (lf 2105583) (lf 9664462876)) (node (node (lf 127555698213000) (lf 122609103994954) (lf 127555698213000) (lf 127555698213000)) (node (lf 106994141370981130044981282) (lf 1062942977795948586) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309873) (lf 6442811416))) (node (node (node (lf 11074084997) (lf 105559559241772) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361651925142) (lf 738667307924226060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 110016824881924623630630956) (lf 1062977067757174888) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359103)) (node (node (lf 87970662170760) (lf 9298239982621621616704) (lf 87970662170760) (lf 87970662170760)) (node (lf 1613961) (lf 8707601874500905631764) (lf 1613961) (lf 1613961)) (lf 8121147447) (lf 131954482479148)) (node (node (lf 1237135) (lf 1004411579561197604) (lf 1237135) (lf 1237135)) (node (lf 1613973) (lf 801730898994544676) (lf 1613973) (lf 1613973)) (lf 8658034753) (lf 864786795630952494)) (node (node (lf 26941055131685) (lf 1099000917913403462) (lf 26941055131685) (lf 26941055131685)) (node (lf 7852597349) (lf 97861903990832) (lf 7852597349) (lf 7852597349)) (lf 3522875) (lf 927847081589604376))) (node (node (node (lf 11208351879) (lf 8053850156) (lf 11208351879) (lf 11208351879)) (node (lf 9224227823600260169882) (lf 8560054939110678544396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943823) (lf 909835981749305414) (lf 16040943823) (lf 16040943823)) (lf 105562780467235)) (node (node (lf 1677893651) (lf 1004379691844468744) (lf 1677893651) (lf 1677893651)) (node (lf 7315529803) (lf 7231925398996240449556) (lf 7315529803) (lf 7315529803)) (lf 16980599019) (lf 1080969474624847936)) (node (node (lf 1351843) (lf 1004418176765280294) (lf 1351843) (lf 1351843)) (node (lf 9224371956933029609626) (lf 9002902910864219226148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326217) (lf 927847086018904128)) (node (node (lf 91277957943849737030778894) (lf 1099000919389798492) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15369543845) (lf 1062958370958917680) (lf 15369543845) (lf 15369543845)) (lf 3359055) (lf 100059182366748))) (node (node (node (lf 10403029131) (lf 9298023799943902789678) (lf 10403029131) (lf 10403029131)) (node (lf 1441222253865320480) (lf 101164465651724) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 132507192107241) (lf 138549405024380)) (node (node (lf 1261025489527685128) (lf 122607895674892) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 7315431437) (lf 9002893894868871446548) (lf 7315431437) (lf 7315431437)) (lf 16980599021) (lf 100065222246424)) (node (node (lf 12282290311) (lf 122608700391472) (lf 12282290311) (lf 12282290311)) (node (lf 794719) (lf 1062940778772693030) (lf 794719) (lf 794719)) (lf 3195173) (lf 138548129792096)) (node (node (lf 1369155862660497452) (lf 6567779555349635563528) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 15503777959) (lf 882803388868755506) (lf 15503777959) (lf 15503777959)) (lf 3408225) (lf 1080966172666970140))))) (node (node (node (node (node (lf 90119) (lf 113256140750876) (lf 90119) (lf 90119)) (node (lf 92487031319406406267060242) (lf 9002758780282980319240) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16175145189) (lf 990889780731052082) (lf 16175145189) (lf 16175145189)) (lf 3539297)) (node (node (lf 13624369291) (lf 8855419035764380090414) (lf 13624369291) (lf 13624369291)) (node (lf 1597507) (lf 7453367388276404027404) (lf 1597507) (lf 1597507)) (lf 140753663541480) (lf 10939449368)) (node (node (lf 6107389979) (lf 1004418175020449804) (lf 6107389979) (lf 6107389979)) (node (lf 100949364644900102929465358) (lf 1044916484390387732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17249050845) (lf 119856431841304)) (node (node (lf 12416508041) (lf 129757338239024) (lf 12416508041) (lf 12416508041)) (node (lf 1827023) (lf 8707745999584586399782) (lf 1827023) (lf 1827023)) (lf 3227943) (lf 95660598853656))) (node (node (node (lf 1409359877) (lf 100061329932332) (lf 1409359877) (lf 1409359877)) (node (lf 11437512784544503578662) (lf 8707908112678497615880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772246187) (lf 108863999836230) (lf 15772246187) (lf 15772246187)) (lf 3408249)) (node (node (lf 13892722831) (lf 1080966172667281466) (lf 13892722831) (lf 13892722831)) (node (lf 12027736546106338197510) (lf 8707908114877520871436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007157) (lf 100066497314860)) (node (node (lf 270351) (lf 1004423673115541524) (lf 270351) (lf 270351)) (node (lf 16309248211) (lf 101166076002340) (lf 16309248211) (lf 16309248211)) (lf 2023663) (lf 102264245534764)) (node (node (lf 58827026554891) (lf 1004413780731969604) (lf 58827026554891) (lf 58827026554891)) (node (lf 1876131) (lf 1098979475557613610) (lf 1876131) (lf 1876131)) (lf 3424565) (lf 837765192095219736))) (node (node (node (lf 13221666949) (lf 1080977167783411756) (lf 13221666949) (lf 13221666949)) (node (lf 1531963) (lf 8707601870102859120652) (lf 1531963) (lf 1531963)) (node (lf 131957302051044) (lf 8117477227315245695044) (lf 131957302051044) (lf 131957302051044)) (lf 13086933027)) (node (node (lf 10134659219) (lf 131948912312406) (lf 10134659219) (lf 10134659219)) (node (lf 6107553867) (lf 8707628896098669903892) (lf 6107553867) (lf 6107553867)) (lf 70926621122665) (lf 95668451147822)) (node (node (lf 2214830105) (lf 1044957720103157796) (lf 2214830105) (lf 2214830105)) (node (lf 12618104422856248672278) (lf 891813892295540772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249050817) (lf 95667176276014)) (node (node (lf 59926403964941) (lf 1062972121162809418) (lf 59926403964941) (lf 59926403964941)) (node (lf 7315693605) (lf 120958627840048) (lf 7315693605) (lf 7315693605)) (lf 3506497) (lf 113256140750872))) (node (node (node (lf 1122313) (lf 819750796135940142) (lf 1122313) (lf 1122313)) (node (lf 2064576) (lf 882782497342357516) (lf 2064576) (lf 2064576)) (node (lf 8855513644349823500462) (lf 1044946171204337738) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 113262785069134)) (node (node (lf 1237015) (lf 1004410478170505224) (lf 1237015) (lf 1237015)) (node (lf 7315628107) (lf 882806691967041556) (lf 7315628107) (lf 7315628107)) (lf 16846250203) (lf 113262784872526)) (node (node (lf 3020201989) (lf 105014769352746) (lf 3020201989) (lf 3020201989)) (node (lf 53332555816989) (lf 1062939679261327396) (lf 53332555816989) (lf 53332555816989)) (lf 3375389) (lf 1135012668878323776)) (node (node (lf 855780147877691534) (lf 6051162634893771505672) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7047274567) (lf 120952453726256) (lf 7047274567) (lf 7047274567)) (lf 3539279) (lf 131948911886364)))) (node (node (node (node (lf 1204357) (lf 1080983764853276700) (lf 1204357) (lf 1204357)) (node (lf 1089973376620322978) (lf 882780298319101960) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1925227) (lf 8560280139982768406578) (lf 1925227) (lf 1925227)) (lf 3309923)) (node (node (lf 79174300680324) (lf 95665565466670) (lf 79174300680324) (lf 79174300680324)) (node (lf 680003) (lf 8707745985290935238668) (lf 680003) (lf 680003)) (lf 7852679219) (lf 13087014936)) (node (node (lf 14698111115) (lf 1099000914021089292) (lf 14698111115) (lf 14698111115)) (node (lf 999912930287337614) (lf 8707854076080038838292) (lf 999912930287337614) (lf 999912930287337614)) (lf 9445872513900345131228) (lf 138548129792024)) (node (node (lf 15637880997) (lf 1004411580500721714) (lf 15637880997) (lf 15637880997)) (node (lf 106390194929471084095471648) (lf 1062940778772955174) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3391789) (lf 95660598984728))) (node (node (node (lf 2483134469) (lf 1135007169977434156) (lf 2483134469) (lf 2483134469)) (node (lf 101717107957911) (lf 6567707499954620760076) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315742765) (lf 1062960575082758218) (lf 7315742765) (lf 7315742765)) (lf 3539321)) (node (node (lf 13892706439) (lf 8855365002464456196160) (lf 13892706439) (lf 13892706439)) (node (lf 1035941177349128326) (lf 738671705970737172) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16980549875) (lf 113262784528428)) (node (node (lf 1319067) (lf 1099000914557960212) (lf 1319067) (lf 1319067)) (node (lf 1728709) (lf 990882084149395492) (lf 1728709) (lf 1728709)) (lf 2105473) (lf 119856431841324)) (node (node (lf 102816082649227) (lf 1044957722250641476) (lf 102816082649227) (lf 102816082649227)) (node (lf 1990891) (lf 9002893906963499352106) (lf 1990891) (lf 1990891)) (lf 3424567) (lf 95663954444312))) (node (node (node (lf 1006706695) (lf 131948912230444) (lf 1006706695) (lf 1006706695)) (node (lf 11585104751532957843482) (lf 747674509326467084) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1957999) (lf 1044942872669454404) (lf 1957999) (lf 1957999)) (lf 13087408156)) (node (node (lf 12013723795) (lf 1080983765390327898) (lf 12013723795) (lf 12013723795)) (node (lf 1053962173398212802) (lf 882786895388868628) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1693423836756607080) (lf 107214598504502)) (node (node (lf 6509830169) (lf 122606686961702) (lf 6509830169) (lf 6509830169)) (node (lf 50033349713947) (lf 1098979475154960420) (lf 50033349713947) (lf 50033349713947)) (lf 3219847) (lf 100065222508598)) (node (node (lf 59926403915789) (lf 129757338239056) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906709733) (lf 909834881834975280) (lf 15906709733) (lf 15906709733)) (lf 3195205) (lf 1080983764853276696))) (node (node (node (lf 1122437) (lf 837765196256067630) (lf 1122437) (lf 1122437)) (node (lf 516143) (lf 1062926485121531916) (lf 516143) (lf 516143)) (node (lf 62129722695761) (lf 1062977062656868432) (lf 62129722695761) (lf 62129722695761)) (lf 10939924576)) (node (node (lf 5838921751) (lf 1062972116733624328) (lf 5838921751) (lf 5838921751)) (node (lf 7315529797) (lf 1044936278552674324) (lf 7315529797) (lf 7315529797)) (lf 68727329366109) (lf 119859854639194)) (node (node (lf 125355399856260) (lf 1004411579963850794) (lf 125355399856260) (lf 125355399856260)) (node (lf 8389402717) (lf 8707908128071660404772) (lf 8389402717) (lf 8389402717)) (lf 3490077) (lf 1135020365459718222)) (node (node (lf 8781505959233624260750) (lf 8707493781512778776584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040927463) (lf 1044956066809086000) (lf 16040927463) (lf 16040927463)) (lf 3490135) (lf 864786790262095900)))) (node (node (node (node (lf 1204359) (lf 131949449314332) (lf 1204359) (lf 1204359)) (node (lf 7852154917) (lf 9002812823478508863496) (lf 7852154917) (lf 7852154917)) (node (lf 16040960235) (lf 9003074055346641010738) (lf 16040960235) (lf 16040960235)) (lf 3309929)) (node (node (lf 9463480452) (lf 1135002771931463726) (lf 9463480452) (lf 9463480452)) (node (lf 1728707) (lf 8117477196528920117260) (lf 1728707) (lf 1728707)) (lf 16443662547) (lf 138551552344088)) (node (node (lf 10477894764999764770828) (lf 122605479002132) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 6510223439) (lf 6567788577942053109796) (lf 6510223439) (lf 6510223439)) (lf 115457138689183988937637950) (lf 102264245534748)) (node (node (lf 127555698213028) (lf 1099000916571226162) (lf 127555698213028) (lf 127555698213028)) (node (lf 942183) (lf 882798990016774186) (lf 942183) (lf 942183)) (lf 3178801) (lf 113254932512792))) (node (node (node (lf 4630814725) (lf 102262634922028) (lf 4630814725) (lf 4630814725)) (node (lf 135801968418983) (lf 8707529812508821061644) (lf 135801968418983) (lf 135801968418983)) (node (lf 7584194605) (lf 134152767570000) (lf 7584194605) (lf 7584194605)) (lf 3416479)) (node (node (lf 720655664502898824) (lf 8855419045659984740416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1908935) (lf 738671708118220820) (lf 1908935) (lf 1908935)) (lf 8121147507) (lf 13087014956)) (node (node (lf 1826977) (lf 1004400584444756004) (lf 1826977) (lf 1826977)) (node (lf 2007261) (lf 828760198977306660) (lf 2007261) (lf 2007261)) (lf 8658067521) (lf 138548129792044)) (node (node (lf 1053937981793255562) (lf 1004418178912763974) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929278100447367282850) (lf 9003074050948594499626) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803) (lf 864791188308672536))) (node (node (node (lf 4765048839) (lf 119854821228588) (lf 4765048839) (lf 4765048839)) (node (lf 12550758555) (lf 6567806579146423091212) (lf 12550758555) (lf 12550758555)) (node (lf 16175194343) (lf 8707908145663846449220) (lf 16175194343) (lf 16175194343)) (lf 100066498052150)) (node (node (lf 14161436819) (lf 1135039055815180400) (lf 14161436819) (lf 14161436819)) (node (lf 8634058124478159274122) (lf 1062930883168043028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8255266907) (lf 981891934036115520)) (node (node (lf 319523) (lf 1004411579695415334) (lf 319523) (lf 319523)) (node (lf 9224371956933029675210) (lf 8560172045895129923620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178761) (lf 102264245846074)) (node (node (lf 26941189316623) (lf 1099000918718709842) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906676933) (lf 1062957271447273520) (lf 15906676933) (lf 15906676933)) (lf 3342663) (lf 131949449314328))) (node (node (node (lf 2885804043) (lf 864786792409727022) (lf 2885804043) (lf 2885804043)) (node (lf 1564847) (lf 9002812825677532119052) (lf 1564847) (lf 1564847)) (lf 62129454063665) (lf 131954482741360)) (node (node (lf 10330320810210796666888) (lf 1004393985764278284) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7315529741) (lf 882786896194338836) (lf 7315529741) (lf 7315529741)) (lf 14020102025499227553884) (lf 9663905816)) (node (node (lf 12282355879) (lf 1099000916034355242) (lf 12282355879) (lf 12282355879)) (node (lf 16980353243) (lf 882796790993518630) (lf 16980353243) (lf 16980353243)) (lf 3490079) (lf 1135026962529484890)) (node (node (lf 62126769446957) (lf 666607517010395144) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040911015) (lf 1099005860212703280) (lf 16040911015) (lf 16040911015)) (lf 3490139) (lf 95665565057052)))) (node (node (node (node (lf 1335443) (lf 1080959575597105196) (lf 1335443) (lf 1335443)) (node (lf 169332575715348) (lf 909801896888844296) (lf 169332575715348) (lf 169332575715348)) (node (lf 16040943819) (lf 990899682509815876) (lf 16040943819) (lf 16040943819)) (lf 3482023)) (node (node (lf 5301985295) (lf 927841585239539766) (lf 5301985295) (lf 5301985295)) (node (lf 1613957) (lf 1044912086343876620) (lf 1613957) (lf 1613957)) (lf 16846315731) (lf 13086933020)) (node (node (lf 10478164980977407000588) (lf 1004411578487455764) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1728595) (lf 765702101975515172) (lf 1728595) (lf 1728595)) (lf 2105567) (lf 131951059927068)) (node (node (lf 127555698196616) (lf 122610311954524) (lf 127555698196616) (lf 127555698196616)) (node (lf 1892581) (lf 1098971775351783466) (lf 1892581) (lf 1892581)) (lf 3326257) (lf 131948911886360))) (node (node (node (lf 10000375941) (lf 1080969471201902636) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651826838) (lf 828752500785184780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139104396091627) (lf 1099005864776204392) (lf 139104396091627) (lf 139104396091627)) (lf 3383707)) (node (node (lf 87970662154376) (lf 113256140816462) (lf 87970662154376) (lf 87970662154376)) (node (lf 15637979273) (lf 9002749779680795328532) (lf 15637979273) (lf 15637979273)) (lf 7986667575) (lf 10939727916)) (node (node (lf 1564815) (lf 1004413778584485924) (lf 1564815) (lf 1564815)) (node (lf 2007189) (lf 8560090981101837107236) (lf 2007189) (lf 2007189)) (lf 8657969249) (lf 927837190414254126)) (node (node (lf 26941055131661) (lf 122609103142986) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047258181) (lf 990889780730806320) (lf 7047258181) (lf 7047258181)) (lf 3350935) (lf 105558888153112))) (node (node (node (lf 13355835527) (lf 138546787385388) (lf 13355835527) (lf 13355835527)) (node (lf 16980123835) (lf 8707628891700623392780) (lf 16980123835) (lf 16980123835)) (node (lf 16040943791) (lf 1044943972181082182) (lf 16040943791) (lf 16040943791)) (lf 105564056191040)) (node (node (lf 1946329107) (lf 1004384089891045384) (lf 1946329107) (lf 1946329107)) (node (lf 5436432397) (lf 7305712375291212873748) (lf 5436432397) (lf 5436432397)) (lf 16980599003) (lf 1080971125838446656)) (node (node (lf 1368227) (lf 1004423674323501094) (lf 1368227) (lf 1368227)) (node (lf 9224371956382669815962) (lf 8117477209723059650596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375385) (lf 105562780647488)) (node (node (lf 96218744414351) (lf 1062977070374420584) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003074085041038983332) (lf 1098987168514752560) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408207) (lf 105557411594268))) (node (node (node (lf 11476770955) (lf 8855364992568851546158) (lf 11476770955) (lf 11476770955)) (node (lf 11806492703664705503264) (lf 990893082487259148) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 141303419347177) (lf 13086457880)) (node (node (lf 1261025489527668744) (lf 1004410478438940684) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 7315628045) (lf 9002902902068126203924) (lf 7315628045) (lf 7315628045)) (lf 16980599005) (lf 102264245534744)) (node (node (lf 8486322024707295297670) (lf 122608834625584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 778331) (lf 1098969576328527910) (lf 778331) (lf 778331)) (lf 3227941) (lf 131951059992688)) (node (node (lf 1369155863667154990) (lf 828752500516749320) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1908841) (lf 8707746006181656166450) (lf 1908841) (lf 1908841)) (lf 3440993) (lf 927847081589604380))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080977167783411740) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816619585683) (lf 765686706665242632) (lf 102816619585683) (lf 102816619585683)) (node (lf 16175145189) (lf 1044932977064804402) (lf 16175145189) (lf 16175145189)) (lf 3162467)) (node (node (lf 13624500363) (lf 981880384332185646) (lf 13624500363) (lf 13624500363)) (node (lf 565315) (lf 882782498147827724) (lf 565315) (lf 565315)) (lf 140753663525096) (lf 13086933016)) (node (node (lf 12550627475) (lf 1004423672578670604) (lf 12550627475) (lf 12550627475)) (node (lf 100949364644900102929432590) (lf 1062930883168305172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980549869) (lf 9664462872)) (node (node (lf 15637880999) (lf 134155384815664) (lf 15637880999) (lf 15637880999)) (node (lf 12987084341976450695248) (lf 9002893904764476096550) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3326247) (lf 105557411463192))) (node (node (node (lf 2483101701) (lf 100062001020972) (lf 2483101701) (lf 2483101701)) (node (lf 11437512784544503578646) (lf 9003074032256896827400) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1941613) (lf 1062958376059502662) (lf 1941613) (lf 1941613)) (lf 3424633)) (node (node (lf 11745222795) (lf 1080966173204283450) (lf 11745222795) (lf 11745222795)) (node (lf 12027736550504384708614) (lf 9003056020057410568204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8389566579) (lf 107214597963820)) (node (node (lf 221207) (lf 1044957719029415956) (lf 221207) (lf 221207)) (node (lf 14698569875) (lf 882795691481890852) (lf 14698569875) (lf 14698569875)) (lf 1958111) (lf 105562780467244)) (node (node (lf 90067113590792198824411146) (lf 122608700489796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1925351) (lf 7453367404769078444074) (lf 1925351) (lf 1925351)) (lf 3506485) (lf 864786790262095896))) (node (node (node (lf 13221798021) (lf 113257751363628) (lf 13221798021) (lf 13221798021)) (node (lf 32439015923739) (lf 9002749775282748817420) (lf 32439015923739) (lf 32439015923739)) (node (lf 138554573168874) (lf 8560199085085080240196) (lf 138554573168874) (lf 138554573168874)) (lf 10939924504)) (node (node (lf 10403094675) (lf 131949449314390) (lf 10403094675) (lf 10403094675)) (node (lf 50033081278475) (lf 9002776801278559600660) (lf 50033081278475) (lf 50033081278475)) (lf 1693423836756623476) (lf 107214061436974)) (node (node (lf 4362346525) (lf 1062972118612672548) (lf 4362346525) (lf 4362346525)) (node (lf 12618104422856248573974) (lf 101166076264484) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17248952513) (lf 1135002773273673774)) (node (node (lf 26941055082509) (lf 1099000918181838922) (lf 26941055082509) (lf 26941055082509)) (node (lf 7852564549) (lf 127555697705008) (lf 7852564549) (lf 7852564549)) (lf 3522881) (lf 1080977167783411736))) (node (node (node (lf 145136138895364) (lf 819750797746552878) (lf 145136138895364) (lf 145136138895364)) (node (lf 532543) (lf 76971183046668) (lf 532543) (lf 532543)) (node (lf 1974385) (lf 1062960569982255178) (lf 1974385) (lf 1974385)) (lf 10939924566)) (node (node (lf 1677910035) (lf 1004411577682149384) (lf 1677910035) (lf 1677910035)) (node (lf 6241738765) (lf 909828289731313684) (lf 6241738765) (lf 6241738765)) (lf 16846250171) (lf 119859854393430)) (node (node (lf 6778363941) (lf 122606955397162) (lf 6778363941) (lf 6778363941)) (node (lf 8389369947) (lf 1098968476817162276) (lf 8389369947) (lf 8389369947)) (lf 3391773) (lf 113259362123854)) (node (node (lf 1071961176664260774) (lf 828739306377019400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7047274535) (lf 127550328799280) (lf 7047274535) (lf 7047274535)) (lf 3162451) (lf 8053424156)))) (node (node (node (node (lf 1335429) (lf 1135026961187029020) (lf 1335429) (lf 1335429)) (node (lf 1089971177395601554) (lf 74772159791112) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7315742795) (lf 8707854092572713254962) (lf 7315742795) (lf 7315742795)) (lf 3342691)) (node (node (lf 79174300680324) (lf 1135002771931267118) (lf 79174300680324) (lf 79174300680324)) (node (lf 1614019) (lf 9002893890470824935436) (lf 1614019) (lf 1614019)) (lf 7718199347) (lf 10939727896)) (node (node (lf 14698373275) (lf 1004392886789505044) (lf 14698373275) (lf 14698373275)) (node (lf 1071978770998050958) (lf 9003056024455457079316) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1056891) (lf 9664036892)) (node (node (lf 15637717129) (lf 1004423675128807474) (lf 15637717129) (lf 15637717129)) (node (lf 12987084341976450596896) (lf 8707908129171172032550) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3440941) (lf 100059182366744))) (node (node (node (lf 4630618117) (lf 864793387331960876) (lf 4630618117) (lf 4630618117)) (node (lf 135802102669491) (lf 828743704692031500) (lf 135802102669491) (lf 135802102669491)) (node (lf 7584194661) (lf 120958627840080) (lf 7584194661) (lf 7584194661)) (lf 3187075)) (node (node (lf 13892968591) (lf 927847084408291392) (lf 13892968591) (lf 13892968591)) (node (lf 1630405) (lf 828752501322055700) (lf 1630405) (lf 1630405)) (lf 16980549861) (lf 13086933036)) (node (node (lf 1319063) (lf 1004393987374891044) (lf 1319063) (lf 1319063)) (node (lf 2007251) (lf 1044925280483147812) (lf 2007251) (lf 2007251)) (lf 8658067577) (lf 9664462892)) (node (node (lf 129205167055019) (lf 1062972120760156228) (lf 129205167055019) (lf 129205167055019)) (node (lf 1925315) (lf 1044928579018293290) (lf 1925315) (lf 1925315)) (lf 3506487) (lf 1080959575597105176))) (node (node (node (lf 1543577607) (lf 8053768236) (lf 1543577607) (lf 1543577607)) (node (lf 12550824107) (lf 8707610877302113878028) (lf 12550824107) (lf 12550824107)) (node (lf 7584211023) (lf 1062957271447371844) (lf 7584211023) (lf 7584211023)) (lf 10939924524)) (node (node (lf 14161207443) (lf 9298239996915272777818) (lf 14161207443) (lf 14161207443)) (node (lf 981897982089117834) (lf 81369229557780) (lf 981897982089117834) (lf 981897982089117834)) (lf 8389615707) (lf 878307492936286266)) (node (node (lf 6510092321) (lf 1004400584578973734) (lf 6510092321) (lf 6510092321)) (node (lf 67626072694811) (lf 7453367401470543560740) (lf 67626072694811) (lf 67626072694811)) (lf 3285391) (lf 100065222590518)) (node (node (lf 11068532857727317475340) (lf 134155384815696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16443580645) (lf 107757508788272) (lf 16443580645) (lf 16443580645)) (lf 3293509) (lf 131948912312344))) (node (node (node (lf 1187977) (lf 7600923345159537033262) (lf 1187977) (lf 1187977)) (node (lf 1581247) (lf 1098955282677366796) (lf 1581247) (lf 1581247)) (node (lf 62129722695729) (lf 1099008059235991632) (lf 62129722695729) (lf 62129722695729)) (lf 131951059927075)) (node (node (lf 100065692762246) (lf 1099000913752653832) (lf 100065692762246) (lf 100065692762246)) (node (lf 5436383245) (lf 1062950677062189076) (lf 5436383245) (lf 5436383245)) (lf 114852675792889672658419804) (lf 131954482479200)) (node (node (lf 1368103) (lf 1004413778987139114) (lf 1368103) (lf 1368103)) (node (lf 6510321693) (lf 9003056033251550101540) (lf 6510321693) (lf 6510321693)) (lf 3522845) (lf 131951059927126)) (node (node (lf 35737416622125) (lf 9002641686692668473352) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577798375) (lf 1062970465587003440) (lf 16577798375) (lf 16577798375)) (lf 3539287) (lf 927837185984806940)))) (node (node (node (node (lf 1204363) (lf 1135039055815114780) (lf 1204363) (lf 1204363)) (node (lf 7852154901) (lf 882806691161735176) (lf 7852154901) (lf 7852154901)) (node (lf 16846266603) (lf 891820490707484740) (lf 16846266603) (lf 16846266603)) (lf 3342697)) (node (node (lf 9664831620) (lf 7600923349557583544374) (lf 9664831620) (lf 9664831620)) (node (lf 1613893) (lf 8560199054298754662412) (lf 1613893) (lf 1613893)) (lf 16443662515) (lf 13086588956)) (node (node (lf 85837127537679366701088780) (lf 1004400583371014164) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7583965263) (lf 7305658340891777351716) (lf 7583965263) (lf 7583965263)) (lf 2105595) (lf 105562780467228)) (node (node (lf 127554490237064) (lf 122608701341764) (lf 127554490237064) (lf 127554490237064)) (node (lf 843843) (lf 891806189405732906) (lf 843843) (lf 843843)) (lf 3211569) (lf 5771722776))) (node (node (node (lf 9463472261) (lf 927847081589604396) (lf 9463472261) (lf 9463472261)) (node (lf 7010591510958326464662) (lf 9002677717688710758412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68726792429613) (lf 1062970470687408220) (lf 68726792429613) (lf 68726792429613)) (lf 3506557)) (node (node (lf 79724123619464) (lf 1080969471202164800) (lf 79724123619464) (lf 79724123619464)) (node (lf 1630345) (lf 8117306064141126238228) (lf 1630345) (lf 1630345)) (lf 8121147495) (lf 131952334995500)) (node (node (lf 1269903) (lf 122607895871524) (lf 1269903) (lf 1269903)) (node (lf 1810581) (lf 7231925407792333471780) (lf 1810581) (lf 1810581)) (lf 8658034801) (lf 819750799357165614)) (node (node (lf 1053944578863022218) (lf 1004423676470984774) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1876069) (lf 101167015542832) (lf 1876069) (lf 1876069)) (lf 3440955) (lf 1080963973643681816))) (node (node (node (lf 11208302727) (lf 1135026961187029036) (lf 11208302727) (lf 11208302727)) (node (lf 16845856939) (lf 828755799320117260) (lf 16845856939) (lf 16845856939)) (node (lf 16175194319) (lf 9003056050843736145988) (lf 16175194319) (lf 16175194319)) (lf 107214598701110)) (node (node (lf 7748434236364146507923) (lf 122606687084582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5436432453) (lf 1098959680723877908) (lf 5436432453) (lf 5436432453)) (lf 8255135803) (lf 105564055797824)) (node (node (lf 352291) (lf 1004413778718703654) (lf 352291) (lf 352291)) (node (lf 8191345281055680184474) (lf 8707745998485074772004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3211529) (lf 1080966174814896186)) (node (node (lf 61026184060943) (lf 1044957723861254236) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906676901) (lf 1098986069003108400) (lf 15906676901) (lf 15906676901)) (lf 3391821) (lf 1135039055815114776))) (node (node (node (lf 5033517067) (lf 8855301942174068244526) (lf 5033517067) (lf 5033517067)) (node (lf 1581121) (lf 882806691430170636) (lf 1581121) (lf 1581121)) (lf 111225898279995991999184976) (lf 10939924600)) (node (node (lf 1261025489527685140) (lf 105012756086796) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7315628101) (lf 8117450179329202356244) (lf 7315628101) (lf 7315628101)) (lf 14020102025498824900700) (lf 9664036888)) (node (node (lf 11745419399) (lf 122607492284464) (lf 11745419399) (lf 11745419399)) (node (lf 16913244378) (lf 91264834207782) (lf 16913244378) (lf 16913244378)) (lf 3522847) (lf 131951059927136)) (node (node (lf 1369129474381430828) (lf 9002677715489687502856) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16577781959) (lf 1099008059235991600) (lf 16577781959) (lf 16577781959)) (lf 3318163) (lf 864791188308672540)))) (node (node (node (node (lf 1597587) (lf 95665565057068) (lf 1597587) (lf 1597587)) (node (lf 169332575600660) (lf 1044909887320621064) (lf 169332575600660) (lf 169332575600660)) (node (lf 16040943787) (lf 1044942878038360132) (lf 16040943787) (lf 16040943787)) (lf 3539313)) (node (node (lf 9731956875) (lf 8855364996966898057270) (lf 9731956875) (lf 9731956875)) (node (lf 1630279) (lf 1062926485121794060) (lf 1630279) (lf 1630279)) (lf 16846315699) (lf 13087014940)) (node (node (lf 10478164982626875768844) (lf 1004413777510744084) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 50033618214931) (lf 8707628904894762926116) (lf 50033618214931) (lf 50033618214931)) (lf 2056439) (lf 9664659484)) (node (node (lf 1400875) (lf 129757338861676) (lf 1400875) (lf 1400875)) (node (lf 1925349) (lf 8117369126630537445418) (lf 1925349) (lf 1925349)) (lf 3277107) (lf 8053424152))) (node (node (node (lf 11074117765) (lf 105561169854508) (lf 11074117765) (lf 11074117765)) (node (lf 9076653868811560468630) (lf 7231862344203410636812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139104396091621) (lf 1099008063799459948) (lf 139104396091621) (lf 139104396091621)) (lf 3408255)) (node (node (lf 3422724115) (lf 1080977167783477326) (lf 3422724115) (lf 3422724115)) (node (lf 1908873) (lf 747678905225494548) (lf 1908873) (lf 1908873)) (lf 16577880247) (lf 13087211564)) (node (node (lf 1826959) (lf 122606553006116) (lf 1826959) (lf 1826959)) (node (lf 14832672917) (lf 8707664933691781955620) (lf 14832672917) (lf 14832672917)) (lf 8657969217) (lf 981880385942798382)) (node (node (lf 59926672416811) (lf 1004418179181199434) (lf 59926672416811) (lf 59926672416811)) (node (lf 7047258149) (lf 1098976173398310960) (lf 7047258149) (lf 7047258149)) (lf 3375425) (lf 105559559241752))) (node (node (node (lf 11208417415) (lf 131949449314348) (lf 11208417415) (lf 11208417415)) (node (lf 1573050) (lf 9002776796880513089548) (lf 1573050) (lf 1573050)) (node (lf 16040911055) (lf 1062958370958999622) (lf 16040911055) (lf 16040911055)) (lf 105562780491840)) (node (node (lf 1946361877) (lf 1004392885984198664) (lf 1946361877) (lf 1946361877)) (node (lf 6241738821) (lf 801722102901522452) (lf 6241738821) (lf 6241738821)) (lf 16980598971) (lf 105564055994432)) (node (node (lf 1400995) (lf 1044957720237375526) (lf 1400995) (lf 1400995)) (node (lf 1810525) (lf 8707773020082839044132) (lf 1810525) (lf 1810525)) (lf 3408153) (lf 105562780729408)) (node (node (lf 131403384971431) (lf 1099005867393450088) (lf 131403384971431) (lf 131403384971431)) (node (lf 1892455) (lf 111056043720752) (lf 1892455) (lf 1892455)) (lf 3440975) (lf 113254932512796))) (node (node (node (lf 13624254603) (lf 927837188803641390) (lf 13624254603) (lf 13624254603)) (node (lf 12953526433) (lf 1044936278015803404) (lf 12953526433) (lf 12953526433)) (lf 1153054011731837160) (lf 10939105304)) (node (node (lf 1269787) (lf 1004411577950584844) (lf 1269787) (lf 1269787)) (node (lf 12249124504285802479628) (lf 909808493958610964) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 141304224719085) (lf 105562780467224)) (node (node (lf 12416508069) (lf 122609103093808) (lf 12416508069) (lf 12416508069)) (node (lf 778327) (lf 101166210482214) (lf 778327) (lf 778327)) (lf 3309861) (lf 1135039057157390448)) (node (node (lf 1369155863667154988) (lf 738665111048454152) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1621357445551800420) (lf 9002893911361545863218) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3473761) (lf 105559559241756))))))
set_option maxRecDepth 524288 in
private def p20389 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x121231ec53306e2345231dcc89011a029c0f2463588b2079a319c24d0b7716ec30240d581aa128410846318c1613da0f1c27503c518be1bd8c948c5305246624621804e32921c5c539071518766598cb08c3700a4672460f82ba3362133c26719a901de20980768c070df465d45f78266323a2cfc2890b3d17d616d8cb8871b0efc64c41d984da07620d4c15703510a9e1bd838c84530a24153422584d608a20b9c15502e505c60aa8170844709ac112420584d6088a0edc26d03b5069e0ab81a682b3056410245c984ce31d213dc26704f509e6133827886430a3419042a585120a921a8c37d06a10c161c083048aa317242a845c78b92171a2ddc5c90b7516c62e485b08257180c095456d8c0615b22f1c6030bc516f630185f48ac7180c2b1459d8b7a16722c0c5bd0b01156e2de855a800f17dc003460d8c3a186a2f0c61d0bc1169631485a48bd718a42f5460b8c6a18ca2f9c6350be5175e31a85d68b6b18d42da45a38c6a168a2c6c6350b19181e31e860686ff18f41bf45f18c7a17c22f4c63d0bd1176e31e85da8b6718f42d945a98c7a16a22ccc6210b31165e31885968aeb18bc2ba42698c5e09a22f3c62f0bcd145631f85148c13190428a46078c7614521cdc60b073515de304839a8aeb181c1cd45738c1e0e6a2b8c60d073504ae2ba812a8aa315dc09545498ae604aa1bfc5710255001e2a8800684d31524003424984d20922126c26904990d4e1be8352868b0dfc1a2434786fe0d1a183c381060d0c8e14683229a2b0dec1c5438786f60e1a1c4c37b0711340e1c18d0299fb053c67e4a0187062802677c15f19dd335e0a88cd6998f0a4c6634ccb8942332a65bc293196d325e0b08c96849709a41254cc18526330265ac3831969323613a8c8c83cf09d40f341ed84ea07b2189c385062506c60af81b0836b057c0da41b382be06ca1aac38306a90b5614982d4859f0a4c16742cd85260b325cdc16117350c361c2830c86170e141854311870a0c4211cc273047108f6139823c847f09cc11f425b84e2096a0bec15d02f906de0af81b684170584105420f82c2083a194c295065108de1398236847709cc11d420d82c20832108c161042106e60af81b8855b0a4415642d185260b42169c29305a50d761c1835c86b30e0c1ac435787060d5a1adc38306b534061488d0099d7057c6754ca982c232a2689c3cf0961344607b8d0f8bfa158631485609a1b00cc14c4d0b875212c2684c5af0bdb180c2f645ad8c5216b2683c45908fd341621e843f0769340e0868a0083c714ac0f181409a03018c1fd82ac99ff02ac053802085330a1c14c4cfd86f615041c54cfb84ea028c6464cf98292181408c856f8b9215ba1c7c37b071d33de22a8453076933d62fe86278c52189a679c5190a3e1432678ccad04f933be14984250769162e2de858a87f30fe41fa852a99db18542acc5f70ab133ae2128087036d33a629784a909e507ae13a81ea82db056c1ec816c99cf118422e83b48357055c03981aa99cb0ef414c4ce382b605fc11d817c988b0bcc17782dd1889338602180e299bb056c66e45cf8bee173a66fc3d90961337601f816c99b70f4c28384b099b30f341f884da99af028c05c4cd58a6a09ea669c291070a0ab203bc077035102f621a843110b902de05e8131016d334605280b4999f333c1e483c518b1333e5ab83c116b133366668c4f078e31ba666c3c107863142665c0d50651089e13582269993155c2e6405d8522017405782ac998f01fc1674cc586f60e3408b8cc38bf6159e31a856689b7136c26c83b4812f054405180ba8127024c0058096998301fc1684cbf97d20b845ef4cbd997a313c65c8c42997b32f417182e1153d32f663382fb1525287650d8a2105c22872141c26f050532ee081835099730ba41708a86861f0e14057830e996f01fc1694cb589c20c941ac4cb39966313c17c8a9e99670bdc17e8a8699632a6c63482fb189532be1e68419088932b62e286018c061802125c4d7020a092a655c38304e213a42954ca9894203541074ca7814605440594ca582d2328e0338ca18af6155e3188556993f150c2864c9d8bd218f42ae4c9b8a16111a64cc1bb02d111f612a814088f711f423d852a992f127c2748210992b0524095838b0ae218f42fc4c93899632462b186030c55323e098812f03d6149411e4c8d88b207aa645c26b01d212ec11484cb0b5218f43114a0189ba0d624f2c9e50392071c4f649e593ca072c5004c8980fa023263fc29318fd121e2ec80e28903120428d848698ff109404382d08bb3031c06281408b0717642c1430f88c60c3a0f4c27503d1184e0b08c7e8b0f0e1418745538aa6161a2e9c3db0895152e2a585d28bb318bc308456b8ad618742ec45898c5e1622001c0030002167e1f282a48a9b1534309454f8a9e167a643c3d107b60f5c62a41e584ea0792642c62f0b05112e0ad816c888f112c1cf84468907120c1e6848484fb099c13e4b9b8192083a529ca5d14a607345cd4a5d8392071c0dd8a5c963328ec59881c51631320e5b88b330396291a640c47508e630ea63fc0c9092e083a63ecc7d185a0bec60c4c7d85d20b8c6104c7b8456090a0b4c15302d131e60ae83a9041205f263bc05b00be05024f1cc7713c6008c0138a2893c731dc4f8802d13c531de012802b0062279263ac14f04f5) (ReplayFast.packedGroup 6 0xeb41944ce38026338a733c383070a021c21282d49ccb392c4ee47c79ca60b844e1409b86361f1a04cc099013609a2731c627099539861ec8cdc9cbf0e0c47c4e5d849e097a72dc23f048539666ec850c928b37744a241d9813a076272bce5313853956293851d0909394e1c18385198e392c48482fb13b9145626b85151b09394629f82789c9b01f420d844704ba06da279cd4d09e5328665080689c8f074c0b8490581960ca2479c8f3121124060648ce091f30a5466548f39ca20ef47268e4b0b96174472385e70ab6241c19b88fb11e223e44868901043223ca480c18b02fe236c47a805100cd23e61c1838519b60cd41d68495092e241c48288f901860d24166890091ff23fc68088f49ca300d401988f311e2393e1eb8d569c9b392c7238907066e0a6401988f09c970e0c1c28e4988320b32723c2df05f22402722c53309ed390e1b684c719ea3452720c15d02b606524fdccf5098d02d609680b493e701540b849f193e6085410b89f093e727cc10c89fa9c7f093c6754e3d8572067270cc4191c3138ee26e83549c73106c2244e378836111271ac41905a138461dc8e111aaa05a2719c3e700a205c2718c3e71b2138be115820e9c5b05c40fd85858b321612715c017012938a671284c68187030c24783229c4f1064224427d8a76131c13e8e258b8e18b2711c5c704f9388629d827c8aa7154c2e84e1f990a05c270ec00d1c37005c0474e198a16112270bc0511c0d38560e681689c27014c0334e1187ca11b41ff4e0f87ca382a706c06719da0ffa705c47507fd38261f283fe9a8300d46a081689c0f00a414c8cc99992019a702c3a7089137b6138827304ea06cc6f681b088830eb42204e0381d6369c700cc9101ed37fe23383fe9bfb10646604dfb888237e61d684b09bef11bc1ff4df5882215d2650cca102d137ce1c0809d025537c63bb83150ed137be1fd806302f937b61d38deb802605f26f4c419196d379e009808e9bcb16bc2b180f69bc709c413a8dd69bc309c413a8d509bbf125c1064ddd87ae33726edc27104de097a6ecc04302d9375e03e81b084530f9402982289a1312f40768dbf1a120d1a6eac5a90b7d374e0af815d03cd126e24f849a844712ec101822289eb134427a4dd195d2373e61a8219168d373625684af19cd356604e8d589b9712e407583469b030d8c2678533029236046a94dc9897203ac29c814d01ee15742b185e90c560d1c265829f07fa0b026e3c10f09d20d626c1c5331b05371604f80a10041370e260823e9b830d84162831518c536fe25e80ed044936f607584b9068936ee2d685b68a2b16d428a4db987960a626dbcc9509ed16c61c78a6b0b6218126d8c07d012902f66d880bd10b134760a4810306ca347468a4633820205246a984d10c6529ae07484bb0449290e52181cd03962cba521ca6b0392290a6dacdb514c6072451e4db5839a072c5924db39502071c5a54bf396da2fcc0e38aa49b6302f421c88d29b5f16b41024dad886613da6d5c4cf193136a60a680fa9b4f12e42634da581d203ac41240d381d2368a067c0d3019e0502407c36d06de0d844074da38a7235260a68d489b43002400980949acf052c133476b8ef20c543b54c79815a115c6b3423398f208ca6cfc3171181230e46188d09b3b1df43bc83190ed5366e23180af062124ce0e089329afb03b46be4d9980fa365e20d81b4817306d4040807d0171230e18a88c29b2b1de418d877c9b2700dc0464d879b0e04241054d9180a205ca6bfc4631afd363e0f2813b047d361e6548d870419363621181b69b17133c27a4d8981f6158c2d746398c72047a6c3c49f06b117862f085fe9b0b080c1254d839a2a360664a84f2993314cc64c417782ee07aa67fccff03d535fe05781ea9afb12f41134d7b861e33ac6584cbb997604522f2c5510bc935de12082830a32146c6bb4d798ac215226bac17503ce07942928d749aef05d40f58d75827608f2658c0af196135ce032816f07fa066a6b8cc951a2935be09b80ba9adb0aac1864d19829e346265fccbf179d35ae01d8d6987ae112a6b3c2ab062135962f985fa9ac715b42e24d419a820a626b0c40b08ae353a6afc5e90bf20e3a6aec601054d08ce119820e9a1f0e3c68780fc9ab70b146acc4510609126e24d852a83b311440ec4d578086112a6aac54d0af5354e1b88533054d354620d81b294b3071c52c4d4f8a8e12126a6c60b0b81352e0d0824c9a930e3c68780fa9a8f01946a2c16f032d350e0f281eb08ba06da6a0c5810ba134fe13d8cb901f534f6274835c9a77116469cc40b090934de0378d2a9a6b01bc04b4d33948229640dd8a669a6300f404745bd886214c41b98103099e0b1427a85bd06a118e62b4856101ed15be2b786388c7f102c31f4d2f80de02da696c40b090134ae05280ba9a5306d412d4d278a660db421c8c9999320a9a31bc44f060902d609b80b48b7b16f431b4d25821e13a41ad4d1f9a3e348e2e28601071d348605181e89a3f150413e4d1d9986046a68dc0a3196534662a0827d195a0a9a68bc101023533965e882ef14d1336603f809499ab0bb45324cc599860a9a65dc5670abd32e62b185c4996711640f44cb188c607a264cc4f5192b182c2fd45718b9e15c22c5c58b0ae5323e5e48bc105f6298a63ac2ad0581001e00385708c83115c188463f88ae)) (q (ReplayFast.packedGroup 6 0x2582079c383052a332c4a7832f042e258a06dc033006a04e449740759292084c4ca4015802a0eec72b83bd01e5005603a801501e20c84157895480eb00540788349070a340406d834b00ea09121a5cddd1c9623c4171895680eb0e141a48d0101b60a1c03a88e10c3617342a680591bee25321a4c955002a03c4190c17f11e503c61c28e74802b005472b80f100ea238402c83fd0642091410a821910ae0d22190c027077e37dc0e4831f8c2e160473e4245870a39ea00ac3fd002a0cf414540f1870a25f4680894c802b00541098348802b01d447080f111ce0a341df8059070a125c19c80db0c3617342a68cdb002a34044be8df7137103ce19c80da802b125c66d83bf00b225344b08df71aaa0052078c0f1065e395a078c383052a332c10a834881b70e144d1401592aa01d44708027077e39f470a81c311e2252c03e824f036e08441d3801519a501d615b80da80b30f7c1f383e500ea238447980591225036e4aa818511e501d61f283e707fa01d472b80db035604e414588f10ae600f410a8e810691036e46c8e6500520e4414c85d10ab601a41f383e500ea395c10b83491cbe239c46c8e6500520e4414c85cb0bce0e5406d832301e60f941f388d91cca01d472b80db063e235c078837907c60e5401483910532172c2f382170692397c4738321068e17bc2a885eb0b9a15341f0834d069e39cc3048e4b098a0914235840086930e1447f431f87220134703407587ca0f9c46c8e650052235c1f18391072a0e5c1cc8379070a0cf44888335065e0a6472988e70b9603042f3832106460d241a58e731cce247c07980f1068e17bc2a8804d04d201d418f491f91b239940148391053217442ad806891b30f941f388f3123e0abc1f283e711b20ce472b48d987ca0f9c10c88d90ae5247e1fe891586760a2a46cc17f12a9235e1c288d91a02235a489c18512a923fe4c68d01129d239e1c2895b1a0226d2470c38511ce340447048f3870a2664680895091e30e1447f48cf990a155242bc28b0192215c444c03d01c5215e14581ab11e60cec47e45d5875a0e842244573870a39da247c07d03690e362ad85d4851704e43e3890f091e24a414583bf0672246c01a82990b9a15342e8858107a6233c489838d12290a2e4968573070606ac478848f125237a448f828b0f8e04e448783bf02a62444490885712360f5444485770a9a2454482c3bf1c15233e1df8911083637fc2224889891e24a4293851d081a12142224857870637a416b891e891f06ac4788383070a123c16d8920891f331c48f413989da123c09c8ddd125104e6276813910ae246a09cc3330271215e2768385091e0e0c66382e1123d15ce1c1848b091a248c47c89168a470e0c73644ed866e04e2247c13903560cdc478434182ae0ee46fa41398a4614741a0848f1cb2123c1a081ab0ae6215c27685270a4604fc09c8cdd02fe07ac1328263073e0e841208ce11736005c69444ed920e242c2768dd91219215e28e813505060992429c20f04b515ce24783410ae51ae607b8cb904f515ce293851d08fe1f1c2b989790d7211bc4cf46b9933a0e0c467836111a515ce0bf8d57076e0e7c1d083db031624142b9895d1356385c4754573827e149c0f58383070a0b342b986b910a60d8405e4853938a0d244e946b990ae233c0f888888ae725fc1728984891f0d040d58383070a23c44948925198e0b9448f43418356393c6ee88f08357272c72581ab068215cc199848e8ae706ac1a082fd1249123e17d891a868306ac19d82fb05ea269a18fc96d1a02252a0d5c9cb125206ac4a38383070a0b341cf8d568357272c3e383410d720c7c4948245035639a44e94245870a0f9c1f28e7a835709147338573077e054c1c183850356103416642459cce15cc01683bf0af205a20d5c28d0b1215d40d5848f091609144c889c313c10c7e18f8915063e0bf417d8983067e25ea35cc9cb1cce0c7c4b34573839a07044b943419c96272a18fc9cb1c961f1c73f857b0a9a0efc4e5831f122237dc494431f8a4e147423f87c7066e39fc2bc81c7005a054c1c183851cd20b3c1668071002610341d38cd3068211bc4268853108a1ae417e89d1063e26da1a0c581077e054c4ec89d313720be414683e5135e15cc1a0848b13c13a0606480e29cff00b41df81c702d1277618182a49397272c19b89dc9cfb0efc0b44e7b937234044b04e79883606da73bc3e707ca39d64978d01127527764e5891f06660b8c48d49cb93ba272a488c38507ce0f944888d01123927764ee82e705e626f2739c38507ce0f944ab8d01136517962f28304863f0c7c15182689ccb0e141f383e51347254c68089a29caf0e144b18d01137524161c1890493bb270419d89dc9ca70e141f383e513bf257468089b693bb0b8c4d549d78836110a4e5c91f05ce2492061c3490185270e24b80c9042126b61e985071c7125161ec89278076112a484c383070a331a3e3c7c7066a275c4e589ad05be395a152c05507d60a923e3c9cb135a394c4e182e312121f1c4ee89df1cca25144934e65939626b472989c305be0cdc4eb49cb939639cc48482dd05ea3992739c383070a331c4e182d90666275a732ce65138539c6075814d0a6639be6888d1480b301646694e05873a38124a2c219128939b628583769cd7011c2254e6987060e1416782cd002e) (q (ReplayFast.packedGroup 6 0x3ec0a287e4906712ec2ae85630b5218ac1138203106609744308d238a5e12a42634619907a217c03286190f39343e15b830c99c330f4670827f08fa1cc2686c539029a0e3a676c0091bcd338620481ff187a065c65cc39f073a14841218c7b02ea11943988c87814a02dc05d848f025a2c5612d825e96070c542384ae1842e2c522c2c03d15c111f61cf839d160501860308d4308fa07920b8c1710b0a07da61ec40903fe265260fc07b01292eb62048995975a26545b64bad88e611bc5b14aed8f2607cc3c64a4380a6381a21dc43b107d1f665358dd504f510ee0f9881e83ff0f641e881ff08761f64521885f0f3a1f9406f8c3d15da12a419b83df10c1290e1cf839d04fe062c58187308fb310ec0ff8a4307a20f641ed85210a3620f43ec885f0a7630f460f84a910c22164286814f0b920d7c2e282ed1ab91f6621d83d903161f643ce4b4f84f6398c2e147d999c21cc2238c14b197110ee21d8a4303fe0f442398c308877290c0ff843b0fb211c24e5c5290a4e083c1068251019a05023ecc27f031605ac0bf80b5969e02d2238c6f704821ccc23887d8904b01c416847d98fb218ac2b189cb104a369407b49cb81be1c3a412c1450e1d1f6626584b90976209221dc16b031605fc2928bad08761e4c0f98adf0f1910ee5d683d9148607fc0bf818b02d611c423983d1087607cc0a5827b0b8a15b405b85210a3602244e582650a1a0d7c64387d8975b290c23986f70e4e052c65c872e970f037c3ee4b5d9912079256fc9cb15bd282606f8a059a220e3a21dc5210a3609943ee850d01be0cdc58241ff948607fc1ec846f0876217a30cc53b029609ec2e1856116b910ee237879d0a3610ec41e8bf30e6110ee290851b0a76052c13d85c30b8a189c300843b09522184286835f1a2a216221dcda7109907fe521846f07b20f6c1cf83b70a42146c0bf818b19da09dc13f885f175a02d40ff859d0c2e18645c38a050952218421d850d04ba103c208837507c632dc5044a05940a2e9e1f383fe970f11bc13b81ff0b3a18642cd85cf073e0edc290851b170e12a430d88610876143412e840f08220dd41f18cb7174d2e1e237839f0c362e1a676ca4308de33b43ce4cfd829e32e2676ca4308de0f640c58bad19c302dc41e885f0a76052c13d85c50ada148428d808904ca14341af87e5190f037c08f4bad88de1cc25aecb5d01f92e1e5c383e700a238b40e881d3091e2eb2521c3d11486321c61d4ccb8a52149c2434c8787a2062c512817f171e014464383b71c0d290e5218ccb07b2146c42f8521187e12a4430850d066e1f9457780df0f39332e521818b0e62332c05b40b5816a334e09d80b29997290c398839d03160e7c665827f1607025c5814ccb8112290c398839d07b2062c0bf839f0a42146c292883d10be14ec6648465014a099405d850d02860d7c13d87e50f3a171406f856d023d332605185ff01760f8c127812f1cb532b667e8cad0b9132e62a08d230b9131ae676806696bb037c3f24a4394862d725f9c15105052d7623a8c32903320643ec8b5381be37225a7c39f073a272c581cd2b08c92b8670d80e295bf17fc05180b3048604bc72e823e95bb0b3465e4a43831605fc23a83db076e313c5c68e17144118e60a2863893a71c840f98726939736c42ff40cf819e0ca24e1cc59172225cc51340b5873e0e7429480b50166215c0518464937312ec265484190822d4c1728b4e90830b8417b8b5c8c1b20f421888408bff028c0f244778bfe183423b49b5917612a445c49a3933222e40f78890933307d40f88878932b11d45b2498d83be11924bfc2ed05ea28fa4becb5105f629024bac7d903e61f724b9c02900a238cc467806692db0144664496183be06ca0bbc14d1a1d02ae055817692bf0ee46fb495d86c636aa119c05f0465256e5218bf291cf14c46d643ed87da239a1ccc365073125660168e1492af0ef4686495584da37ca4a9c09d1ab50e2e1bd838a922714e464541c5838a244a4a7c547050525360138e7c929705246a9461b850e186a03bc15700ed17262a085c889db036427640db81b6257a494c04119b1247e1ed8cdc922701cc20881a892230fb41f7852a91ff12ec11348f583260f440cd48f380fa01e40f445e1854e178418348f18a4a14842518cf691cf10541e683b491c30f9c0b848d991b2084c10c8c0a91b32c2410a8ade91af235c10a821315f9235e56e8219180122a64548c1304322b82454c21504262c3a42bc385014a0502343c14b01ed1a16342868707691ff60a687788bdf17bc1b2880106321ff22f7c8a9063222d22b9c20304391546242819708aa05f2262cddd090111ae581844196c20864635440188b60ed21f1c07d036d0f8605880a71a610f7e28d85210a190e660818394872f052408c43958292046a1c8c1f50e5d0de64e38e6712e90d3e29c814d1abe36f21a6c219042e24d21a5c24f04750d266d385e90c450c861e98cdb0a0e1102122c5391a39036e1fe80db035604e414588f5125e00f419e8963042a3a044a740f38016112a06dc32112a60ff406d83bd053217342a68059048a257407989610a1637fc22340f381e6256c190895307fa036c1de82990b9609144ae833512c6122c1a482e112ad0d2600a828900b2399c725894b06822582190c33312ba09164ac82d912ae242447a8e4b05ea) (ReplayFast.packedGroup 6 0x65402b81df025e0a0c30c40058392071c00281630812256c52e82a500da0e7c1db839d0a52149c0c28a4f07ce0ffc3088c85061207442328619036a1c2413f80a9090e1c7406f8a348613071c0e489f3056e2a42152c39f073a065c0ce81df0c3206d41208dea838b004c04980050e6106a629c80fb1922131a039c073072606a20d3ca6b01d23622002c0050392071c204896080d3037c0304005800a10240348b1f08c6069c1808409076e06140e2847308de2e2c54e89590af2152c15282e918ba0c2463241c586020edc4b0802d02d215e42a581c508ea2e3c15282ef18c20acc62a41c586022e3415282b718bd069e2048163073a06740cb824102fa0aac6ae406988120e7c1db839d08ca074403481a708e611bc21481df153a25642bc8589038a2eba214c3b7153a25642bc8589190a07145c58baf13e631fc62e8c65056617d20d3c39f073a119400281d1081209dc1db8961005a10a2034c39f073a1194204800504ee0edc034846f0bca15f42cc81a680d30e7c1ce846503a209dc1db8069085305a42be859903ed091e5358822834f07440fb400582c600140e481c708122d72002c005057610244e9846303a20edc123802d02d215e42c481a708de071417482fb188e31fc5d541a7856e274c23187290812091c18b83b7005a07440d381690af2321462f8c6d16722e32123c40913a6118c0e8839f076e25842378825151615e42c4842905c2091c54b8c7f14b525864b08aa4904b05a44ac803515151c9670f8578800b058c0028a5d0c32077c2048196800b058c1cf83b713a6074423187290812065c0ef8317000a11bc21485e50af216241238bae8bcb05a44ac802713d5091e0e280770352209454b400593a6118c39481d10812058c0cb831702ea1c8c0b78381076e113403481690af215fc2c48559144200141234069804e00b44f64005800a01a22efc2030e49091e0cb81df176211d45d941a78812061458f400580ee03a413587270e52019c0a58005009a069c2f28305048e36bc2ef49f387d627ca2cbc5e3060d084606882108af7165c2bd8168992b171c2e44ba182a211f24f8cac5023f084c5d0411d82c627c44fb8213142903f608e8121023d03e607e812301f12d764ad896188ea2a7a473c127023107fe1b8894b192a239a030c3711296330c08f40138a3607fc030801316ba0a0c0978d0f1baa28e470a8057873e0e74292805703be25841a5c34b02f9343e28d828302622fcc1e88dd51bee0e7c1ce8b1f1aa6382c23281b5010e343a705c4631be1375628d8dd496bb004c03781ff16ba01840098e0b147218640ef8e1588120652705c06f07a218642318b1f1be2354e53d81cb18652d76009806f03fe01840098b5d0812354a6ffc77d1bcf07d43b14d538c3206540ef8b4b19c706fc58d4b5d80de060430c80371bce00dc5ae47658a762d6a009c06103fe0e7c1ce851b0a4a1d946a98283025e23d467183d11472077c4b081b5049e004c11d817c99c723d40ce8df7073e0e74294852503be25841278ce3036937de6fb8a81037a2e8a541ca83039630fa6fbc1cb037e295a6a9c0b70c3223d423181df14720f6c1e88d528ecb018428d87651bab2fcc0494c818e22037c37c476580c207fc20487648c3318640fa81f10e751d960ce83db11ea0b0428d83d90112148458f876508c6340258fcc81186611bc61848b5916e200412288b4947328e458f406180c201bc6ea4d3f887225725adc14b1a7d2ce602a88e095672d6c5598217167137a603d808c9bab01840c581ff1baa37a4030806d030a18ec1cf839d08ca0adc6fb80a9012137de1868df580fe02426f9cb57039628fa6f4c2bb1489379e05380909bab33846d68dc980fa364a522c97f16ae0bbc5224dad96ca072c5204061881201825d6c371195901865d68061032e0e7c1ce8521016e36b42328d5f891e029405d81511abd36b629080a303be025c05d8d5f825a357a6d5c8b7062a22b26afc25f18f6096a5afc10f04b521064208b5f16ae0b7c5b54d5b862a33f25d6c061175a07fa58fcb1f037a29125d6c409175a0e7412081971ab605f40318d5d85360b026adc4630536354e68082c08b070f9c719858307fd28e60e581bf1471280e4f88a02975b2eb430c84630812065c0ef8df119c11f6629d814b0fb133865b281bf16392b7e0a58b4e80c3354c6708d53016e02240ff806107b2148428d8adf0ecb30f413287650a1927ee25489fb071d354e03083db0e121ddc3be876f1b9234c606f871c842309441084ce184fe11f261ec8b703de222a3b2c35f195a22e4400824506ea22d205ac14d016918663b081ef0e8502d625d80e90a7230f2030c1ff02fe05ac3b2827f048202d40f883d107b20f6c290851b00c21d1437c87370e8214dc30c80e9029a1d1c286871106be037c7374c3d871e17f456ec5610b5a189c56e406187a20f6c1ce82c108c614a429382ad00ba004c0304add91fe03dc10b84c68ecb07fc0bf81f103ea0f441ec83db0eca2b7c4cc87a710e321d43f68b5310e11d961cf85210a361cec3b1875f08c618643ad8765063214341ba809315b9270e10188fe8c3310cc25489c30c312b7e0b5817f0a4a2b7a30cc433095231ca0ffc1ff187a18646708d2b80de1cc2670c4090339186661e8ce100ca1864120879d1052217c694c0e91066)))) (q (q (ReplayFast.packedGroup 6 0x1bdc290851b0a4a1cbc0a680b508fa1c8c2fc82410bb60a0c4a98d59025a04bc39682c304761c3c1ae80d5034e097439a4a73800a116439086f908b21d043a2814d08b21c44523c08b08830dbc22046fd86fa09aa314c865040621aa2b7c52f095213de21c837301fa15bc27b45158a7210e4254836d09ed11f629c838e871334441c4444181be14e43148a04834f0dbc06f8e710e55015e6b88e44800b069c23e80570e12069c23e844103e200141e681a700ae0f5c38586f908c6291c37d870107421c1c18c85150e1a097428586f501261bf4106836f0116080c539451583fe1bd2220c1a700ae00141eb83d30a2a0974285844091530dc46db894a88831e6c3c187910a7a052418d836f02020a9c2fd856708820e5a28ac447000907fe25481fe80af22a400280570a2a0f341eb8ab90efa1ddc3a880e90e3a14e40a680df01ee15842fe836f1a292c6e05a8828957327c454889ed016a27ac23a80651a8a244a28ac51511521ddc454805708c614543be8ab58ed21d44559c3150169295e03281968a2b118c454851514ae1d9c18b8515115200143bc853700ae1d3c38d81451565295e231851511521cba28ac005079a015c45483d70a7a145423a8d9d06321d2c4f58d471915145602b88a9000a109c0a68a56809f0534226804e84d709ac28a4ab3897603a438d80df07ae03dc2ae85630b5218ac47f84c7042a024c0458a4094af14f4226804f0e3e295c3a9422999f20a9a027c53d016a1c4c3a5838f009e037c2fc85fb140a05dc2ed85670252049c0758307022a008c1144a5781d2282202bc8a9034e00141eb83cd0a36295c120819d032a0a0c097805715660f5c398809314792ace54889ed0a6e01941eb83d30636373c0bb4a57800a0f340d383d7148f09040ba819494072c840de8a4691b30c6439448a9834e11f60a8806f08f921c6454887115662dba1c6c8d916ce2ad410b8b3a8453014c114838d00cd047608e8a0293871d443ab80e9138513c62788513098d28f655c8a3d0376295a55cc1c7037a2c6a419c85f10521f940748833028a2ae259cc8a1102222944acc08b12b12ae606f80f69567085c10c8b3c952f12a442e4a918e66296e0f8874493e31c8c39bc1f10e6d27b63a081f10e5d27ae074853701a636a423a89d38ac618ac4dc4959820220620d3c959034e01bc38489d3034e01bc30c846312b21df44f5806f00ca27b4075876e93db1ddc29d8df11a9127ae4ac81a700de1d824e9c9591a56069a4e5cc9d01f5266618c804f829a013a4b0c61913a525660d3896112b2379c0fa875f0c32118c3ad80650dfe0c640fa8da301d61d724b0c95913a6118c394872707220c6423886f692b301bc0d34629824e18a246bc0e911fd226644f88a1062a2262458c5390b6122664588898903303a406f881891631edc23888a08b6305342d848818a7a0e3a438c8a9157120be46b8ab29033051465d80f68f4f0a9c2fe85fb0b5a159c11281270729069e0d3800507ae0f34025436b90761e4c0a687931076208441b883f0a7a0c642d8414382861f8c428885d06d6099c6a68d8a855718644e98730834f0e7c1ce8465000a0f541eb83cd032e069c00982ab187a1e9c0f788910fe62d4c44047a7917222c45a98800855707c40fa88711331069e0d3879d10b21f944268b5310bd069e18482c1055605f421d87a70f2607cc0d347a78f4e07cc40c47a78fba2d4c41c463181be03f22bfc7930f1a07cc3ce4013802607c40fa87a6809720bc0cb40138f8207bc3d740058026012c0dd81c9000a058c1d0806f0812065c31880a303be05d452e895902a2272c2bf89f092b3004c0b1800500de10240cb8631105f05d4412c243033918c60098163000a01bc2048197033a0e7c1ce852108ca357c05b45f598d638222cbc5d901dd15fe01e8cca809f14f423b838e8097012c3ce800500de012c00981630812065c0ce804f04ee01bc65c404f800a01bc025885f0026058c204819d107a013c12085f4834f05d43c6404b800a01bc20483b70026012c4178959104a33f43cd404b904a052c0f9801302c600140378409032e05bc025895919fa216c40d8175034e209a025c013004e00141db81690afe15640338053009a209429f81f302c601bc204819702de1134025885b1036118c0ba8843104e29ac64585af08ea165a025c013004e00141db81690afe15640338053009a012c412814b0a7e058c0378409032e05bc0ce839d089a18c40be84630636091e1c785fd0bf216b42ed8307048e211a318c27700de0e7c1ce85210c612096002882500de2e843c9482f804e3282412c00500de10240278959105e20924acc47308ea2892412c0050026058c0378409032e0674027882502de216c413853714d612ec2d785a90ac6188c07c8219098d20be002801302c601bc2048197033a209429e8d4901d22e84410482580de0e7c1ce8521048218c60ba822b190e1192027c01302c600140378409033a065c1cf83b7073a148401381690afe15f42ac859900ce07dc025804d009e0744136846502fa0294120822b016e02ec41d848f028604b41bd825b0fba20bc06f81011af203da2facd291051179623a8c92885318c42e0439398fa2a0453b82e114f10c2641d82a583e6206a0e2c027129a014c65140058026058c28d80930812071452e82a5000a) (ReplayFast.packedGroup 6 0x17dc3ee467f870e09922f2c0e9034d165622985a6870f081402680050a4216543ce878d0cfe1a043cf879b08ae33dc29c8795070e1e0c0a4836f062a0a9c2fc85db12a635643cc82c302870dd40a143878b2a1e84102879d08ae1e543cd879f06da0c541c345ad827602ea2cac45f040a013400285951066146c037840b016e33742a845a7889234b22d0c6a70d4a33da2cac51b08c2117a2acc36f0ab115ce6b384a91c51034e0a6847d19ea034a22fc73308be1cba069c53901a5117e37b870f087714e42fb42238a5e10ea102c04d044608145764223809a117c102851b08c21e6c3c7878d0f061e7c29e81490ae61e8412e87910202088c18d838e8447080c2fe85f90b5a16cc11181d3049115ce29b843b82921652184c4ad0a190816026820506110e5e0a680e90a6e02d406f847513a603da102c43b08ce013400286b7103e216c3f3882b04da0dec0a680e901be1e5c12e88350202080c1cb85e5094a15cc2d385a1025616a40ea8204872f04041af8375072e21542b285b31b091e5e3f380df10b614f443183710b611ade22f81510876013435b881b0fc6209c0a280e901be1e5c12e88310202080c47f85af0ada158c4aa811501ea210c044806519a11e5e21d86b70fc6037c41384bb01d2051429b8a970add1cb620a84428d6f117c0a886b70e5314dc2fb46b78fb627ac05a8065063202ec05287de897b14dc2ca443b809a12f4184c43b0d6e0c2235dc41f091d1ae667a84c88d6f013429b89750bef037c1b785b08bcb11c41ef45b1828a34542fe85fb0ac2159c2cdc8e701ed16561b884a90e5915660a680df0232049c1c444bd88be128628d8460892b01bc0ce4471882a1112230c24117e5117e02686f70e5603ac54884b913da053429b870f01be117c2f280f688bf053406f872b01d62812200c45f08010136002804d08b2216422c879d08b2217c29c86b70d76339c2318845029a2134230882901da17f418a847c88c303ac29c845916ba20f40d387e48723004400d8094834f052c0d340ed8c4e03b42528da683ef03a40a68a08834f037c35c4143864a0d52026c1f70f36001402681f7107614fc1c8884b1076052c03780a308c6118422e83450d6a1acc22c85210a4a02ec05b812d025e0dac4138cc1034e12546e6835d017a050a1b5c175047e17fc10483e2834f03b40d34247814605d40cb8cdd089602cc005812f1a86082411f41f783ee0134123846306321e52123ccfd0f2507de29e804d08c6091c0fb8475063220dc42388231372325431641f7809a0dac0a688810bfa189c123804d08c607440fb436b99fa20fa0fbc4710a7a07dc410836b0b2a27ac4dc8c851c65091e0ba804d000a12846ba85f703c2091c037819319ba02ca250c175009a1174292824700de332405b424788c61ca418c8cfd029a14f441c80eb170e28120b8ccdd016d048e0b0829509420ed2026cb5308c616c45ae827703a214f4026884f0f3e211c41580eb029a12f41c785fd0bd616b41a382a3054205c46df404d8a7a118c2d88b5d04ee117423081d1000a11340fb85950b3632142ac804d0f2a1e3c51c87970246129407685fd110205243c1404d829a36946a48a05004a019c026805300a2091a5aec2411aee05d42fb45b18b622d4e69a872e8b630c6469a872881a716c40698d73137128e633f868107691ab635e86bf07691aae35586ad07690d1635986b5076903b625e80ed0a4214942f585ad068914460af815d0bfd13360a6847d0bfa17ac2b084b901d60d1c6d180f7054600940334345868a35f418e820109451326266851109910c1e25c84ca844b116422e80050889049651c8ce0824714e425d84c70c56188c30085e30b520e3c0928123060e27cc1124b3d87ae120259dc36d070f14e42548387164317f42fd86270c16131c2898ce89573022c68e4a73810206d22a8cbf30482154252ec0b50fb528e60e48a3890d3223c44a80b510d1291e0758b5a94732ec40dd8b648aa301bc05b8da10aa11db605d80a10aa11cf6313860b09e118c6045863089e312a4278440589521cf207ec0651a91001607e800508ae10143b683d707aa1e0603782c11a02065a02bc4a900ad1db620284808e7b14bc1b6814d0e5b360c2898e4280af14bc1b6814d00ad101e52e8a38834f170c13d40fd834e001422b8459080e1db407e872d03de1cf2396c3150eb503f622c876d0e5a11c40a680fd08fa1d8a07ec5fb0ace1c5c04580df06de03f23b6c75f03de1d02396c6f903de1bfa203c4570e4e1cbc28a8cfc834f001420381a7090210fc22b876b08ae1cb428a473d8e7a0c543a0472d8e1a1cb429784a909ee1c0418a87068e5b1db418a877a8e1b1c6c18a87188a2b1ca418a872e834f069c53985150ef21c2c3fe871f0116037c1b7806901fa1e042b2856704ba16cc2fd8759054e0684080850f04991c160a280df0adf380426344f78116037c27b4515834e29cc00284570a4215bc38087070dea0e5629c814901160dbc15385f90bf6176c2b3860b1ab2254c1ca851505861c1407f870d06ea0d6a2b7c1a714e6001422c839f0a361494049856f04820a0c097823b0e5a093c0d9472d947a0f5c6fb456f812611641d0839f0e5a1c6c3a7808b01be15bc3bd825d036608343aa81a104062952396c14d016a291c38941a7800a29cc39984570e52)) (q (ReplayFast.packedGroup 6 0x46426381a90b1e17f4304862300ca345427585a9016e29ac46b808903a6084c0e7440586ca040c31740ed81da013c02684050fe2051406f843310ca03a412e886b0c52040447f85af0b5615b42d18115038e086a219c04f080a146c2308740880b015c027843b0fe6115c3f7840515661faa202c04f0876146c23087108237046c555436b85a20d5208dc1bf157503b602780570496222c202889280af013c02b804d03e207d43f6804d03ea07c4027805710f21ca443a405780ae013c08d804d03e2146c12e80ed0fea21b4230810108ba219a076c057009e046c28d846102a201340f880ed0fe21fac4f580b500ca0c6405d80a50fdd03b628d846104ba01340f8872910d62194314810108a9015e027804d03e2015c076888c85930dcc06f808b0c7103b644a85310fea0c6c0764225976a06ec0de8b7119ba2aa20fbc41f0365015e027804d03e207d402b887510f60c6c59d40578a36046c29b804d03e2015c447846110ca12ec07484a90e0a1fc202bc51b023601340f8846100ae0c6c43440578866015a08dca9113da0c6c02681f108ce258408d8711029a146c29280b5110227c42fe82410b4a0a0c097825d04761ce410080df03ee06ec10d411b829a01340f88747097a1c42027c459009e046c3e7811b0592013c02681f50f7d046e1b58465044a0b240278459009a001446888b70a76052c28884590dde373413d85c50ada11c41ef881106be0dd4045811b020623221b5c22506d511ee2f685c488cb0894164804f08b2234446988b70a5e052c13d85c30b82182c05e86270a5e13c2112c47b0a22119402681f50592013c23186d9115608946e683df0ffe0d7c1ba81451166040c1628435062e022c08d856b05fd11ee02681f50592013c3af446584ca0b2669a82c9009e1c1a164cd350592013c3bc445f82021176101845581be03a40a280f71032157c0e385a304350b2622a825d009e1164164804d16ba2ce222ac04f08b20b24191c811009a0c8c469436b809e0daa1ccc1c9038e28d21b5c4590eed0c8e297832286bb2af40e48b10859334d41644323895213da164cb5d009e14dc3a7871b028a037c07484bb01ee04642ae84a90b521dec113825d04061d520fbc149020222042dd824881a700fc644404f88b2115402780a301a607dc3ea853906461f0403780bb016e04b4044878b1a3a32b43e6835f196907de069804f0146115422c845d08c6148419181f7117201bc05d80b7025a022440a85c90b8a15b41cc88cd064a33041ae41f7809e01bc0fb42479b6a36ca0fbc32301a6013c22a845908ba118c0028525059202dc1218cdd033a064c1fe816f12262262069c04f009a07d406981f71a6a1f0a0fbc04d03ea0c8c0698525089a001422a804f08c622bc123889b0632200c29e81f6848f01bc12383fd086a2662182c1c903762b12076c14d06de331431840d3809a11540fa830501a60c8c23187bb06321ed43c3804d03ea14f40a4838f0bfa03b43de434f82921e9a069c3050a7a01340fa804f0146115422c8463029a0c8c06984750632225c03789b9017618ac09686011a2a0d7c65a85ee81a701340fa83050646053423e85fb0ace090c06985590fed0c8e69a804e860b013c22a845d0a4a01bc164c0a3017602dc097836a81331d4406f82c90231013e22c804f0efa013c04c845908c62ad438442c98ea203a4254877f04ba1c744e180df1bc90a8e07484bb15b9013e04c845908c6013c6ce870b0ea614f40fb871e809f14f404c845508c6013c38083190df61c0c07685fd071e0a860a486f4809f118c02783190e960e5c38c404f829a14f4231847d016a17f43a686270972132c237804e813311640268b5d1bfe11545ae8463009a113404c845908c61d846f88cfc813314e424481f50dfe196c3ad865f029a0c6423e85fd0bf217ac31385db0eba12e4075834f099a0d1c6d38da3140a03042aa82a1054612ac01285e7013215d4134832305920c1222ac45500de00142888ce70036004404a80b688ab1164231804d000a11542328ce70cf2116423186750cae199422f864888cb19dc33886630caa191c22fc3190169115622c852516ba0e1c673867503ea19821d4c35f06850e1e0af815d02c2363a1bfccdd0ed90d4e0a3827a858705740ad81928497114c00285a6840b040c1bf417187520eb4232414381be051413d85c30b8a15842b6859a823303a425d856e809b08141c3804d0f3a1e6c3c984571ab61e52026c387040a0134002811910be1f9c40f8457108e216c41f8541029a1af435f8cf70a4205c4431836f062a34542fc85db1ab2254c161814310a905c642d8bad107d04661c38205009a001433f817110b220ec40d81190fc50416162810509ae092c22a835282331acc35a8cf70a76046222ac31d040223c208cc4571086052c06f827b0b8a15b42f1811901fe040c42883751969046608c811505e60b9c6ac41718a7219fc1c3845f040a115412186a50bca14e400285c9195a170c1af862702e2129425684c7097616820b8c0050a521484293852507be11ec0378171033917963f285e510511a9641e882108ae02d418a883688ab0e1c29c867f040a001435286b704be17242e185eb195a115422b84530f1a2c0c355478d8a421494256820909460c741928dbd10920d943f046b78fca1a9e1b78cac8d4b) (q (ReplayFast.packedGroup 6 0x31222d3ca8d05ae2a622d0c3cd0889162e16f8a9288270bcc17c8bce847b076c11e40778826162c03b44778a7a11dc15343f587ea26322cdcb190386294a2cac3d508e1001e02a80068b1f074c4b9458d878e2dba2b5c05100a62c5a1e1c3c3077a2db22acc3bf078a0f2c62a4551801a38aa2a4ca1313f2070c503453f97d2070c5cc453188b632dc1a7405783be015a27bc3c3199d13c60298051171113ae6d681c909d513be18a889e89d72a7c0e38dac89af2cac0e68a6689570b6c1768bcc88f32e540e18b26886b2ca40e18b96820b12ac08241f38a7e10d423c410583e60412266c00f00320252263c14f02961a2a0ccc15d02b6066225ec14f0a82347a23cc4791c46187a255c1f30296051c3c444a18636230a214c42906a512261718c2888bf117c133447d8a7227ea232c3750a190c261ba830888530dcc214445f9c4a348a0b9c05502e511760a581450e2d11560a7838e889b182c2774441857e064a135c4bb04d510ee29985e08173037c0d381270171023e0078019011d0c26290851b061110ce5858b690426303220ec23b030a08fa1cac47318e109ee29d827a87130fcc156437f9576085c59f437b86f611d42378a2086f7287c2398a2486d7125c107434f814a0c32191c5390a7622da18ec21515c50b2618b880484d714ec5a7425180a618820ffc53b15bd07ce0a781f283ef22dc3ec88a083e705240a6878683b704bc66941cf8f9e1efc0f987ac825704bc2d641058f7e05143ff40ff9b560c6c18b88aa81db12bc1ef40b9828e0d4c6b1811480f71074168406980f601e40a0406181a209441054057883e06d2027c0830281013628d80ff009a015c02781db002611840348005089a018412e81f701721ebc3d687850f4a1e8c29b837b0976080c13587ab06ea361c238843506de303a05cc44d03e21edc3e7878b0f7212ec101837b0a72068413587cd06ea361c1b78b9e80d31f540f887b080c300140ed872d0a3603fc0268057009e004c230806100d20eb420f84b101da11cc0f8812b09521eca030c0610f5e1ecc3d681ff0f0901860f887b70f9e1f5c030878a80d300140ed872d01fe013402b804f0026054405c806901da07c43d68d3706321ea2076c05703b61f3c3eb82230f1501861b684390a6605244a5808b1152018469385fb0432144c2c681cf03a60d3a04cc12d1add01a6082812480af076c026806903de015c04c88b9100210ec45b409981da076c02b80ff009a146c230809904ba2054451845f114d03b60ed804d00d207bc02b80ed117622e429789b509ee2002076c51b01fe11840ed8057009a03b446a8815114603a416441db88a603fc02780050a36102c08284810aa2076c224424b8196038a112cda102f90816229844883b7115c290852500de102c08280b7032e06743c0839102ba31ec67b84ad065a128a0eac6d9062a1b42082c44b19ba01ac05b406980ae013c03487f300ae013c0348891009a03b443b86a7187901a6027804d000a148422b845303aa081436586c910fe33dc034825d0fea21b40a280df0202022c08a85650b6617c42568105110e0dd40ed4069840a013c3fa8205009e2254026808b111a0514034420581da075602781d510f2223422b8b0310fd0756125804f03aa1fc410281d508ae2c0c3f742058fda07560268005028a075429d827b0b8a15b435386c50d8e33dc22984570a4218c41af83691106076e1928d0306d5075602688750116115c4378145062a1102034c45710fe0c5403440ff81fe1bd438380ff009a075438581f10e12115c3808521062a0e520eac04f01fe1be20d4c2050ab903fe027805701fe06a4076824b0ef906a6026824b0c3103fe0ed804d009e06a40ea8619000a1cec0a5853b0ca2194c67b827b0b8a15b438880df011618c408a835f06d203fc65a873e83b7013402781a903aa07bc3af804d03de10ec38b41d58e8a07bc3b141a9809e03b43a280ed009a013c02b877d0e3e037c0d4825d03ee1d640d081d483531c7c06f84570ef21ff4120875301d21dac1b783888257013400282248227037c0a2852f09520462076c04f01da146c0a8837f013103b604c8457035203b402781130ece0e0404e804d0e36051413680df04ba07dc3aa81a102020754120874f01d2080c09585b9049107560268005158616146ab8a3c8227026422b81a901da044c21d871315661c62089c14d08ae013428d844d0a4a09741208283025e08f40b7843b0e321c5404e81a103b6164c300870d08f902660d4804d01da015c28d809904ba044c40888a508c2068408088a10406235c6dd8248822714e40a6837b04ba1134250832309760a8c2db85fd1a2a0d7c08987fb0342080c13588d7049220342d780ff0bda280418e8dbd1011044e0a68539054617f468a835f0b1e03a425d837b04da037c22a80f7094a15741ef85a9084e29ac46b81d303aa08542a48113039d0c8e29c85f70ff102663bb85390e3a051428d852501be16c41af836501321dcc1208283025a04bc12e8a0101aa08ea0d4c323009e06a4219851b02a20dfe00284a100de102c1bf80b688ab037c0a284c70ade18ac31281270ada168c08a81c7043d10ce3bd804d095214bc27b871a864706a402b8322835310ec0768057000a1654026851b089a1c7429c814d06f609b440b84a908c21fe425d80e90546) (ReplayFast.packedGroup 6 0x1bcc34a83b1074612c42ee81d50a76050c351424d947a16f20accb93164a070c5e440e78bd6075423b85350746004422583b10962039c34886a10287007c1478011052a050c07183a881cf14d407381591a4618b42e383530cf905661d883a3075e0eac25c868481cf12a429a8285051e0a546b3814b0ae6170c2df82670a2612d425b84bb0ac216942d9842b09ee13cc1af834301b21a1c10f821d024e039c0a981c3073609342a7815888ef14d41d883a3075e0eac34086ad08ee15ca2f5c3b107460ebc1d585dd0d5a1a5c11183448bbb0e8c008844b00360ebc13b819f036a0e8c0088449012a166a2decb93164a070453144f581460d5a23bc4b90d5d113622685fa86330c64227847680ef074c03b44e5992e0d52202c533080913461e38e0682e70fac0b941d58cc20754174c29105260d3a0eac2e90dc21cf40ea86d10db2067c3618361058a254c2ee85db0be617e434c86030a1e1aaa174c69909a21b640a4853306e6067c3618293052a1b440ea82a70bf217ec2ed85670c16254c6ac86d509ca1b3c68b82e909e913461488293069e19821b8c28f05220a4c62d8c4105c2317a189c29105261c7a0cfc3130bd61cec39f86d10d321b840cf86dd0b7a1b3c2688431062e0dc436c45bd8e7617ac39f86e1033e1b7418986d10d320a4c14a84e50b7a1b520cfc5eb0e761cfc34c86d90292346c0cf86e105260a543a086330d9e139436a8d3f0d511d062f5873f0626075239fc39119ad1cee2f5873b04ba006c0518d430a8a2fcc0c28391194d1cee39d873d8daa1cb6392850b0e591cee396850b0db20c4c36882931b811cb600d828f00220a4c04a85a68bd719842f583a30022006c1d7844501220a3c14985a68e530b84631472585260a5471d431388c60a4414980af06251c7e22b830a8c3f12a430f471792fe25f22fac3d30e2d108e27d8e04845305241b2822886e30dc40a48c988373108c12b81b88af717d42bd4415882a105c295471b83ce097404047198796350235fc4590d7d1c5e67383b5083607a22acc4150836348203dcd7f00f6156238ac39f1bf11c4e2fb82810a551c361708c288ab331fc0f343c38ab20f0c5ab83b916a91c2e09881e88e0b2d1c0e48c328e0723cc6c947018efa379c39946fb9afe31fa37ac9051aaa39fa377c2f51495165e2cb8aa50b2e2a742cb82ed1515020620d80808d9304ec0f546c791e60242362c481009a112435fc54309091af647980948d6f14642928484810339e40d9808103d51ad607589cb1b950e2622b83888d67028c0f546ab82920d9415346a5977e084c56b457b8af62d6233fc67f05f60bd45fd467f85ea0bf41998c0486af05d40f5410982120c9c1ab406787d6019c4678d908137026c3e783170f89026e18a809a86a30a9c6b283508ce7085c599466f8a8a11822e0c051077a381a027c1b10102013a22dc45b0cad167e17982f11519165e2cb82ef05f631b22cbcc5505ea31322c6c41905a516062cb81408913122453b8a7b05ae29e2244c48918360b7460c448985de122205fc2ed017d15ee0b185f50af515561de858c83db0bbc17d8b648357057c0f6413999ee11fa05fc2970c3a0bbc1758aa2800302fc47581ab0f8e272400089430a4e04fc28e81351306121423a8181031601bc0f582830c321cc205fc001128606ac09c80250d4a019405f87c700b22724293813f0a3a04d41c183851306121405d84750ed219bc33980670ee615542ad82690c2e0b1c4af86ab138106ae0008943031a2672003c155000d00060d587c7077e00044e4847513050af618d884283570af415c89aa800306ac15e89ab121227042e0805907fe184430b854b0b0205a44a6800111d60acc4db859f0606272215ec38503560e0c15e8cc713810af616b89c88357241c33f88eb0d6626ac0d583390432276a0d5c2bd03551ace48382e313820bec355ce4b13b119fe33f89db0792241c352802d0b82329233fc9070cfe270416e89c88d4b0e14028805313bd19fe72589d905f60ce44d545c18b821a944d6867f0d4b25c40dd89828cff276c10c89251306071c483807d0ceb00f404a45c193b207244c140bf818202fc4c78e5f13a1099e29a82670b861cf42e046658e4a05a232dc54708fd04be0978282835306a407b463999ee1212086c10d0cb500de01b86388cbf141c22442cb89c20ed4165835a8cb7042401044e5821e34f2270c4e109ca0ed232bc0a50621194e01f808c8c930e9c222463980fe0082317c07900fe161a2e9c5811299011e02385d280ef055c03b462987a637ea312c1511a6d120e00284828c3f280c0e381bb14bd182663b817c8beb17d410c821515b517de12b8d8c8beb2ac410b8b368bdf126c106449d8742130a24cc49d093214aa2f6ce3518fe029c0f445eb8a8e34ea2bdcafb04262ffa0fcc57b03f1124e12084c28923124c248852a8bcb137c12d45e38816353a2f0c3f70a5507b60ae81ec89e714d42798d668b93148428b847e8b8b0d7c1c545bb80a611bc1dc85f484670334119459b880e166a1fac41f07e90f0e1e583c289ef109c27b43238a6e0c8a2d3ccbd0b4e0bb417a82db150916e62dc85bb05da0bd453b45bb94f60bec60d45b9986630841778a808b6f0b6c60c45b185f20bac53d45ad85d60b645e6459b9632166c52981c114d9169e2d382dd05de))))) (q (q (q (ReplayFast.packedGroup 6 0x94472428f8072038a144c18d09d909ae4d7846f12f5099e20d85070885040e1c1807511f2040c491421d8916123410e89408453103c208893d1cce24c210ece5f1269053e0a784b908bd007e075801e8343264410b89e08207275410c894080eb01d4496890f042a245a03ac34d00e903961d683a108890386070810301ca08720abc8bd062e2312081c2df01ca0b644d340e58572038407282d905be269c19c89150206038407282e705b2240c4e782191bba24fa070ce4b01c1039610e82bb01ca068420d896f02ae10343e3805911d20abc19c833b065a26cc4e3828b137e0a241dd848b004a15dc2ab8e1283430684072822787aa11120d0c1a11ca907660288053002906860d083850706076416682b9043b269417589bc83430b7c16c85270a3a06820ecc5270a3a076416c82df034306844d341d9820610644de82eb134a149c28e81a1857212120cfc3bb077e25220b2c9a91cbe262a081c0e101cb039417882e5137903964e282d9139903861c18385198e038417882fd1205038648582f3139903760a587d904d603a40b783fd14ae1d92064c37f04320c72047c4a908620872046c0c91111003e17e8bd4800f0234003800f011e3584121408f81ba003a046c007001e115c0b0815b02ba0234205863f0902065c29685190a86109c032841d02ca039409d8311053e023c36f8b5b0d1d023e04786d30d6a1a0a047cb5b04ce1a4a046c00f1ac2001a00ec21915b1003e08186710cee14dc0ad815d01c2003c32e801d032e01943338a470c8d007633880e1020619dc007865d1ca2170c313853707fa0c1c333400f84821954323800f0cf609743278659044e192a007c08f02c200740ad800f09520234599410385860afc72040e797762fac10a8b2a81c302bc33881f10c9d023e1d983a50962141c047864e81bb102c72040078cc6001c18a866c813b2b5c56482151559023607186a4800f0234057826d0c96198c321866d0cb205241c0809d08a2039c335810306ca193c0cf825d0cf6252c299895d099e10ec6c085f906a208a421b842b0c0e129c14782c701c203741f48006833f067c68c865c811b056c00c815f001e02341d880af0c96198c336864f029204040d081d90b26164430085b51a96143c1c743b1858a193a1d7c087084a06d20f9c44f03ea07ca1a8c10302920d421d5c05318d6383a12cc39b04b204421b1c89d04d62302061c4cf06c6181c2fc80c287530fcc2f04011802217d21d1c01119fd00de008803685970044165439b8022138209cc01102710436008810c8723004431c4387802210021b8c01107d90d7e0088dc4868b004468243198022183a189c01109b50086008802085ff00441da42278202037c0a284bb01d2080c11385af0b5615b42d185b5022a086c0e0824885d3296c3be42c5858a06ec52c42c5963a06f452042938526320a14ac1c703922a32149c1c703922aa2148c67316450a3e0b0815b02ba086457042858a421212094c4dd08c9041e083812884730f2c2aa423780fa17da10fc52f1641087629a8428840f14c432b41d5889e26620d5c53f165506a60528586833f02bc0f7865c82cb131c36b814d0d0502be0b281a90a2202bc0cf8670835306a40b285111ba614941c386550c8e02d433b41a982ca1444336419f82ba057c31a41678bca097a057c165015e0c5c33140af815e118c0d5408f82b6057c047859a82cb13346978650828733cc11f412f847208dc28c812e81cf043c0734129840e096a07ec0fd0b5a2f8416b8bd081fb2f7c5f282df179d039e0b0815f09d2096a061c5331a290046008867900221bc407380c30d9633f40cf40c380220ec41d183af07561ab407380110d22053406181d50a8211540f78cf081cf00441488293069e0c5437240c380221a440a6826d05d21b9404e80e70a8a0044348872d0dda0df423086cd01d21a8406f81a8803f05345024011803e0044073872d07620e8c1d7828f07560a4434286e7029a030c37580fd05820ff418d83611a1a17ec2eb81290dc6050c213831882870a3c18d829302521b8c1628c430b4e0dc450e808900a6050c2178e0682870d8417f82c50dc604a6174866881fb019400880c30dd6007c1d783ab07460ec434280e70e5a1b9c148829301fa1b8c1a7866881fb0c6c68685f90bb60b1431b81291b45030e00f83af075600441d183b10d0a0534073872d0dce191429c8285051e0a4414980c306261b8c1b08dc1062a0b1468a8c5b188617e434e82bf066e17c43018c6515fe135426983bd12ae0f942b840c3851e0a4420582c0803f0044374401b8a8a2fca008c0e70036007c147801105260a5407183430722141c2d3401b8036039c1d883a3075e0eac1ba867d0d1a1a2429c8ab91471006e07584b901ce007c00880e3003603f406181450d3d030e25c80eb0022007c07180fd051e0a5407b855d0abe158c2f485670b4618ac6de8dcb02860d0c39284a51c06132429b834501861a5c1b486b08187087c0b38165043a0a3c1498e090c2218542f385cf01860a64579434587ca0e8c008844b051e2bdc55b83bd006a0a642e6854d07fd050e1d883a3075e0eac1af83450c621a7a07ec28f052a14e40a6856f01ee12942b083430bfa171200dc0df0d3e14e406f80eb0c9a006c00882e90d36025405b831501f9039e07386c101ce) (ReplayFast.packedGroup 6 0x74405782bb0486099412f824f035e08fc6e184bf05fe12bc1ee4351809a012c0bb8702852b29ac2d4862306460a544dc835111610a563bb81f50ebd05de037817683ef309c0e48b4483ab0a546f9406b80d602520e0c3ad098505de04b804a81f70e6451481cb157503e63e781f711a1021e26180708023004415d8086810302040f340838bda1222008c1c1010e01bc036806503a202bc13a804d01f206540bc817501f6093420d81dd0106004422384fb0a06142c12e8e7919d6005c1ad80e3068604fc19440fb82de1c041bb834d0e9203a453585af0ac6117407d40f9809a021c0c281e7010203e412e844681f30134043818503ce020412781eb027635fc037870106ee090c11f84bf19b603e4213838d03aa37c207cc37700ca036422e80f9064615842e1827b01fe05dc3af41c1810e01bc036804d0d8d021e04383b1038107560fa84750ebe07543ad41c186c6065c0ba819d04ea013422384fb0a06142c03884b307b632c40f48137048609742f6835b038236746f8853708d20c6c3a787550dfa1dc21edc3d51c6d0d360fa834c810f0674025819702ea05e404343b5835a098a043c04d05820174160827503d234041878d7b010e09740a9849d13ad0ece12a825e810709540418e788763012c02680931c9a34821d4c4fb0a0601c21d2c17504850e1600281ea827b38dc0f34133826604f405d43838892136417f4381967a112a1bfc03f0c7500a64b981f1005102160428e3486f30f5c4eb43778dfe07d438443659bb6038411a816505fd0d8e2ac822686a311d43b0401184ea004218ec16f0ede05d4684875080230f4c008831d08850d363ec875086830f54224431d89fe04d216ac55908890b460378618805301441f38029077a3832166c22b1bdd0b1602883e71c190b0e1e68e36857b03040be429190f207c445c426b84d60a42146c36311550a2e27584d717d10a26086835884d708643524269886a2f6a11ec2471b6a2f220d5c0170745049609281aa838334cc04482c5165607045cc422981c2083a10ec39b06b5080606a8d2511f1078e65f81d989562f8c16b8bd480bf1184120819311ea146466e823c80b7017c02d8058834b0c5c15e41a3807201da0d0c2d1059e10841ac400180020ea20cfc0010bdd0596000841482a70004389414180021602027c001009d01a60008068827f000424c413580021242081c0010c1103c6000891081c3000424d40cf8002078a060c00107f101de000848680eb00042ec4071800214aa02cc001028100960008499019d00562508d9e80030d4401281a100020a241b2831d00ea149c09f8383031a062c02387c70586016400a816f02aa07ac03b898712ee2614471897b077623e40ec861b050e26042e580c1091615d41a08269081a259c03881b480ef147429381a10002063423f87c7008e062c09f813501e209ac4d780770166038447e4077863a000402389b100ea0594245828d034206343e383bb00b200fc1008cd912d626940df807681e3149c0d08001031a1f1c144818b008e0b0c28e847f059a23b4078803f19b20b8447440f1834200040c687c708de062c09f81350166236c070c1cb0e61036e58d879c804b00943e38001031a0682012c3fd053e0684000818b008e0b02000c0e100020cdc18e810301b6243c0608949043a03c41468383070a009415f82bb069a1f1c49c893f125e01640cf803312ae055402a85cb04d215d42a58071081a277416a893c804b036c48788df004a03c418e894901c200041998939078e0a642e8855b1c25036e06d821905160ae41bf83c9057e054c07840db81c2000419980f106fe0f2c06d82bf02a7290c1c040db863a0dfc3e380f1125a255c2e585d10ab606944778c850a9600c408180c102a60a3438c834d06ee036c4ee805513e60de40d18268834b03c418e892d0062384a078c38501e20e9468082b5056e036c3e3828b070200c415782cd06fd03c618e8103051a252410e893b01e2243c15a82b701821f1c46f819f03b200940d285cb0c360abc49c41a582aa09a4038805902aa32142ba826911c208a40d281d1128e365c49843a5863a247410c89ba87030c74477821911b90dfe18e89b10432246a1bbc921063a273c10c893e869b06140d0426787a6099a166c96d0c35080601f81a10a4e04fc225839f02fe07ac24741a181c2000418e89a1059a068403a89890a4e04fc1e88201049e112c0c1800b03d606c2100c1a107a233744b488fb031e149c09f8135030625440f589790166074c0de872083430e0c1c281a1040224dc66e88fb069a267c724899b008e0b8c4cb434d81c2000417d8333132d080618e89a101c2080400042cd926e080610c83371231068618e89a101c200040d0850b040224dc1ee8219067e2462100c0e10002142c4cf839f07b6265c1c18385059a0b844cd41a1870603841bb800080eb0d3403a8217063a268203ac34d01b20804070800100ea062c1a680e100020cd41bf87c7042e0804477817f12c6261c0d08cdd121a0e0402389b08703163c171837883430edc1eb83db034226c4237858303a60b841bc437f831a036410080e100ea00021a6c20101c200041a6891906ca01d619a807486cb0634145435181c2148c000434d81c20cdc000431d81c20cd400042c780723a02161c2c3006600a446e42c39236)) (q (ReplayFast.packedGroup 6 0x22e0378005800a1204002808b087a10fc362408b800a022c0028265087a02441eb86c4818b10642444091832e067413281410485022e2a38d4f09060812014c517050900263ab81f10e7100160048005002200a40b582410122022c2a2825d020201a402380751c9e010c6ab8dd901c60e4c1cf801702520b4a045c005005200440b580910012111c131824100d2031409e4029802205ac002802904ba01a4063805f01161c744ac8756820306c40d9800b073e112a045c1f10e221ce40a2808b0202080c08a85690aca16942d9821b035b06ec124405f8e6e1d42014c0110052067402381ad033500a6008816b03aa098c2238009000a09bc13f8281037a0134174804702fe017c254802883ab1dfc0f8874682d7002405b40c78e1207c437c406980d20752062c0431aae2404071839f002e031406381b502d6096a0eacd310e1106f6004800504de00440cb840704aa095c087406983e2320202fc13519bd00260498009000a09bc0088151037a00fc66e846100be0e7c28b8545091e307c04a826300d208cc12d41bd800a0024048c24103390026002826f037a01040ea891f032e067413f8009012107560028151037a0104266855106be02ea0dec093000a07540de41df91161fcc44282451121075601f815104de072e095805b80d20252004c0091bd2016a0dec011036f065c0d6cdef0581047e0fa81f1023e0a4443a824510e500160088619000a02da0a0c4fb0a0606da087c0c102050016087803f19ba00141ce891f1b420254160862f0559047e0fa81f10fd9043e0088619032e067413281bd1bb606b441282310456013412f814109be096c083812d0216043c60f88891a6e0b3c020811b108206ec0e4811e837f22d414841bd9bb6004427d8503018208940dbcddb0462013403841ad802218640d680b6828313f40a041ab9bda04c40d541ad8022099403e81b1046e1aec6f1848f073e33740cb819d0c32090c11880710a02093c1d781a901060254438838d008203fc23a857b03de0bac656888a835729cc1d3810282ef0094038416b8a3e094c11d415589520a4a0a1cb4d166a085c55740e180820b02041c5511111012e0ee823e8023004422c8d4f0096004435f826080970044025863502f232cc09b845903a202bc13a82650a86179468380e10689012e02586bf0021012e00884591a9e012c008808300760e0209fcbfd04262be2055c3ad036d020e0088481009601b4037813f032a07740558c890022116415b8641010504fe025801108b209841278185191a04ec2428519083a090a025c0110d7e0044240804b07ae38e2025c01108b2353c02540ab87aa38e202ecd7b1a01012609f83428023004402e80ab009104465d281bf187d04360df8ac2815700ec0c081e7000a112a024c05d0092004408681110286074402681e9014e194c02380aa8287348428d8bf2821b01740868d75033605bc0268d2102ed0436008804700ba01240bf85ff03ca0dfc053807a81af139c17f4029821a00a40e581ab18e500a65478aa7005227ba02ec0490022011c0b5805d033600ec0ea844b0286028c1db83d9049e034c54180d703962e046108c3b07ce00bc14c85cd0a9a2c7c1ff40d7949229c453b8a7f150205541f3848d050e11bc1ff8611085a15d2055c27701ae29dc53f89e71502186c23780aa80bb0174008816b008e012406bc1cb18420bbc619405d8022035c0c081df00ba034c0b58047009229dc54082ed14f50176653803f0d79000613a800100b906ae5c88c590052289a0b5c0d7002205fc0268047031609d40f580a702a605ac1fb82c082d701340f5805d058101ee03d85a682870744057844b073e00140d581b681af004412f824f035e035c01d816b0286066c12181d1015e009402686c9047d050e0fe825881af00440fe80d304be09540d6824f0092096406b807b0379035e008844b000a0f6412c81eb0276074405783a304ca01240cd814301ae090c11f832b19e5050e0f5813b04ca0cdc0a1824284b305bc0ba817683fb004405181d503fa00fc05b41fd8022028c0ea844b016e001435e41d5807606041c2844a837b0aec2d3417786ee1c041a682950e9105062828070827b28bc0e58aee821b2e440e58a508093012400883d70896002c08684470a060444026870b050504460bf804d03cd04361bc825d1cf101d651781bd158501260088d6b00220f5c13a8049009a066c0ba844b001a01d40f4813704be099428182290bc901d61eb8e36809300440bf83d7009a04f2012c4c1097e0bfa008c02500220c141234025802205dc1a88025030a01240e8895b04ee0aec27583c3021a075414c803500661c5c03a8aba821b11d4055c5d10b3a07f203ac1d509d60cdc05f4049809a37240f3402580220c144f2895b032e05dc012833906760a4c27589e3077611d41d5831c804b00440bb8351060a065c20381dd13ca05e402680ab04fe2d741e181d5148601d407d8049004a0cd41498219132a0c72012c27f05022d7413a8025026a130c0a9807109f20ed2012c1d1015e09d41a183dd027e0094677839b021a0d6a03ac1d1015e09d419e8077066e050403a833107ba002c12a811104b233ac1aa430582ee024a08dc305023503be18d8df08123387404880ef00d10d460088351048e012c026818503d604ec0088351080e) (q (ReplayFast.packedGroup 6 0x19220e6c3bf039907a6002826883bb0c5c0f941ab83ba06aa0f2c00503f504d624f813483bf052431e41db806a36e20eac511000d073600281f8839312a410f41c7800a38b20e0cacb164a08645e541bf95ea086462841bd964e2f540e68a6483130624176870c831330b416b8c3282cf06240b341bb959a2c9c1098bb883672f5c5938219159906be17b8be4822303d46318a9b05c6312a07ac11101e9068e0d18a6d19aa299a0d1c1a3179e06b617d8be883470bd41778bd482d705ac5e1418983120bac1788c20833f2d1c38c8c1a831330cc60d82f7185d05ae5e482ed17810566086815905e629da0b3cc37183a0bb4617410b802e042c4294159821a30720aaca7d05ba30aa0a9cdef032d046e299844d054d03d608d8c4501e905060ca8d6b033504f606c826a826b094c10641218a7609e208fc16704c903066ed80c08237312c6228a88822b08645fa411185e60b641758a84806700cc514410d8b6230bc1778a7c8207298c5e082ef178503ee5938bd7042a2ee202cc27100b103e6002853e818f00140438bd4816700142a440a787de130a027cde1009d01a621e843f062605da004cd2f0012004e20584c4801301bc69780091a36102c0ce81971bb6026424080291b42029c2a180c1002601a41158b14814f376c702806904c9021e002847880eb00140ac406982a20904081405f8a8610fc1c8404f800a259449988f68027376c0be8423057900266968d2f1b3233ec0ba806f0012025c12140099a5e34b4037840b1bba0672002c115000a013c1e6804d01f20024009818703ce020412e89d6802703e4004804d014e07a409882830a8a0454223804e801303e41378005009a01d408a804f079a004c06382e9016603ec140824100be01a4043810d04ba00240cf820311ae16ac2d1821b0376071c52a410d822a004c0278005079a02cc17486290c3e075207dc013009e00141e68115016601d451e8013009e00141e68115016616140348ac303762aba059c0b313ad03e6002804d00ea04540098619014e079c0c381408167354412e82aa80eb04540278013000a06340c18e4f014e01340f3816b00d201d2053c04f000a0454161407b81d237945354077879a1122027c087009a013c0028077030e07ac05382b900f502be127820d075a0f8a012c1af049e009411f407780ee021c1234077800a013c026818303d6029c03b804700f501de002818f0306022a027c04f057e0012027c013022a0aac1378005015e02cc0c6827f0502101c07c825d009e06c409d800b00ee01a407d40f980260ba402682ab04de00140ea811102a902ce0578247022a02bc00283d11aae004c034813c815f004c08a8005015e06342c280b300d2046a059c0130b0a0ba4155848f1bae0e7c1d6825d096201a40ea84a906b902be08a80050116060c090801305d20aac644848f1bae00f41cf83ad04ba01a40ea84b109522bc2045c19311ea3372024c1350091021e04980138026043405780048027004c5f98519003605444a78005009a04340458087080601bc0ed80b3088e028407c8263080e0d2c0c9410d8106021a057c191016d021e0438d2e8117329c0c486b2810f021c0098005022a022c20183cd04820a04137844501ca130c0b2408780260134002808b04820a040c8818d04de0434131819f08060ad415c80870af602bc08ec3c7079613dc5b84087826a13e4043410d8026022c0028241009a061c359810d050206441378403081202642a884cd0452035e12d84e301ad04461e7813509610436140804d04de001411b807d02a6123c07881c0811700140458013009a1acc0c48096811701bc0b58013003605444a7808b1bae111c090408b8026006c0a8894f088e004c0b5819317e614640a8826f000a0264095808b0476093c09040f987a2355a057c82f0af6290c08e408b87e2040a009c06f016e004c00283cd022a0b5403781150026022400283cd015e013420182b50132195c6fe84470a160874045401380de02dc0378005002601343598175030e060c0b78d21022a041415a8d9b18fe03e404d870481f300141fe870503ee03fc07c81f50942150464584ee80270454086816b009a0014095811f030e0ad432b811113460c8c0868013000a0ff40928d0d1bae17f41278627099612cc72d411f82421c141d78315063606a408f411181fe0c5418d811082d70014097c3d119b903e607c828d08e60c0c616411f822222b208ac40b000903d616b8a94815f02bc0f880f4822307bc43e410d987a07d40f8887481eb02bc0f786da81c713a45af408b823e077c0f781be800b01340718111000a00462a1847e800b0444002806d01c6022c00882d104ba01a407a8241021a04f411e82c7030204ba086c58519120434577411181c61204002806d01c6022c00881d505d204542548111047a2514541411199120444730812182422e8c0dd8b4a824307246714115800a0044168826f01160ba40ea806d01c6062c13f84a900d204542cd829301f61c5453981a2822b1614644811a81c70014071808b0022048408a825d1ad635440a0c0930499048602680e30a06022c08a825d0482121407ac00500ca004406382e900d2017c07480090406235c2d785ab0ac6168c2da80f5043604840d64115809a038c281808b0022121430c40e3888e0134048cd4f04c9) (ReplayFast.packedGroup 6 0x92055c0ab0fc505de05581771a1a1c3c00d87e906da07220bbc24114ba1e0a055c31b0fca0024387403d807a00e405b40178416083400b80aa82e32e0c3778b84805f07cc017416987920f2c6114123989e310c1728c4a823b0bdc394402d805a05a2089c23103c1010602086bc81af14e406b4025804a02da087c07104620af2012c0830049035e29e885e80f31f8c3cd885b0226209a02bc00510760a9442c4025816e009431282810482015c0c68009012e08a42a88170804b015c2018409030e0634132812b0132090c00484cd04be009410482ff0572043c12f824f056a116c08e8009034a03540df812316a215ac0bb402584be133400480d7047e0094292825280af02dc03c8197013200240db8241045605d408f807d00ae094e1d781a903e106de03c824302a2025c095805b008206da0e5c46d058905ce19982c080f302dc6ee807882170dbc0b9409588ea0e5203cc079016e00fc1328151039501e605b8cdd073e247c01f817f00f20f7c359848f0256042c04c8343023e025403f82008217054402d4079816e33741d0891f007e336428284fd012a307c03c807d0176054412f811f0216094c02681e284730014004857e821f140c0f7810e845300240f8c09d000a03541c641e99b860ab200ac015118503260648c1516e2084c588411d823a333a0b8c171041d07861fa807083b70b2440841a5818e02cc52181e882ef333470389fe82e305c41144173850e214206ac1a501aa2162091ca2313fe08644fa411596d62c341098c0e81f7051438340cb80ba34b2040c2eb17a9017e002873280bb000415b80fb0a0e03ec02e850b0126093202ec00101f6017c02680050a06142c0c5818503de039413880cb04860aac040827304a601746bf85ed071a0f8407a40cb84de0c7202fc001032203ec0c58185000e119c02f843d087e12b4362850b0196090c11082d30229032e07d80010322062c014800700be12b421f843d0d8a142c35b82410196095a07dc44705a203ea08ac2390366098c08a86110c2a32142e7817303b62ca207dc2650baa00040c581910472119c0c282411a9e024c02680fb03e20a642e6854d022a0cdc126411584c62e9c08a400183c20c84000410f9c6e111408780d680bb01341ab82aa8003017412182e909f6140c0f08001080610240c3818d02ee048c2c282478a160932091c1e105d2140c27d824302ee142c1a1809d021e048a0bbc007009a0aac0bb841b03cd000602e82e90a1613ec28181e105820004169824305d2142c0f08343048e0f5c163844a8003013415583a50001017617481e104ba0904137805d06220c5a12bc25706850c5e18b819680bb05fc0c382c100ba06da188c40906210c7624983a8858f003428180e508e238dc19482c704bd0c5e1eb831183de039423884c307510c165158a6f042e2982174c1e1088d096e5208aa1043228ca0f0c1e1087e102c174804d04b60c140cb8cdd04990c1620582e90582018c1c4425b8a160782114c25b04510ba60f082e78a8634e20f0c265000e17542a3840b05820e441eb81e085ab013412642d38b0a0932000c00103d50b461e985d509610a5614a8bf0858f038c1178caa81970b1c065416582ca203c409836710150b3e19c82c0854f0a9c3b883670ef50a9e1b683610ee907866a7845902a506f600281bc80d309cc034403799da00da0b2c36f02c902b60568d6c835704dc0d5415f883e0782061c37d018501a62a18068804b057c01242a182c20d9202fc05f090102d605a87a0852b2b4410b8bbc85271cc446c872e850b0a141c74291800a1cd2147c2b7051902d6431882d016a2172146c2b503390a1e1b487e28103013404082aa84c7098c5be4285829a0a82067c4c3019d09e637d83ae83c3078453942718e5e0c6c398419588820652135c2b90576067212ccb0105ba28da0b2c37304b1043e139822f02c9018609a8061021d09a625c80eb06920d1a131cabf04322c4a11dc2bb032d08e611d823916b20eec5aa41bf8e3206fa129c22f04a601c2130c77b06361dfa12dc271041500de0038e1d006d03ee0d98b9b01f509661b488ca82a709040a9425799520272101c2030581091e0cb8c7b013903be077824684ab05d40cb424d849a33945f2424d882629941758a668493154c71842478ece0c5c6f842458e322d82054c3110152163211ecc0305c629d211dc23907920efc62b423788f6372a119c79b0f3e1e0c1228798844b102c0cd421f843e382208dc36d0235087e2e986168313062461085b7183505560aa8c2e843b014c268421b800a2f0a0eec1dd118104662528118840b0e1c0d44159814629ca086c159021a306a0fccc0704262d8a088c61d017f02fc2cf8c5305ea2a2207ac0f5022208140fc41ed948a07b2102c2f90b15080e1878d0083fb0e7468540d5862a2112068c009088d033669280d480b30dac24b80d1019a016410641fb95962f2c10b8bb6801f07ec532800f17a107ee0fd82f705f229b20fdcbef05f629a20f6cb5103da2902065c0cb094507e654382e71885045608a8b2e83ef086456740cb81960a3a09ecacf04322faa08ac11515a5027609e809c806700cc1d741f3806a07ca0bbc27302ed07d618a88be83e300d40f840339b3631fa017c02f006507ce01680311461013e02783a883e300bc51d41ef873a)))) (q (q (ReplayFast.packedGroup 6 0x102c0ff81128017002c690415d804a064a0a9c0e90e45048e399872301d21cba052c00517ee070c5ce40758b0a0a2a01bc0a50245003600680371cc201d40a9822f046a065203ac5090a0e0ce40268080801b003401bc5090a0e0ce4088400d892e083c0068ddf02da0974127850902ee184c28380890126090c03a80ab001208cc06f8ae915962bbc239885f006e20f20acc0930221054e28084f900e102060a98be901022fba0a9c153179e0bc45e8415385da06ba0a1cbd705da2faa09ac09d04560702098c0471ba1024661c8b49042a2fe203bc41900ee024420c8135006a04c422483d7001201740268337038104d620c8457198200d416a413187a6197a074c6f7029a03a409881350bfa050c39a80ab01be03dc2ae85a904ba177c46b414383be02aa09ac539029a0a8a098c539029a0a8c393814d0b8609ea03dc16f00f503c60788170824b014c03641138b92327a000c2130432000202dc05b0175043e0c1806f031a022c05b401d8286007400182130001007610a801c81f708ac09a40f181e20bbc17d8b8c81e3293c1768a4c81cb376c0e440259bb60092030cddb00c103866ed810e8093376c02440dd9bb6215a038cddb00e1031e1eb83d500ba0672060c40b0d7d02ce0758541034d02c66ed80f10182066a052c0fb18ce0b7c63440a39b360ebc0ee40a180de0acc02e4067814202c4052812f123e33741ce8c7480b7016c0338183123e02c416080a51a01027e0c78bc080cf016c01f816d016204bc6ed81c90335016e051809f00b606c41278ddb0166016c0ac80a3016202940af809f037203740c98025018e0ff41d681b1000a028409d8d1304ba1404082824300e208840f484b301ca283c2788bd916ee009c03340dd8166016c0518187075e001413581e2818f02cc0028b31000a2cac17682b9164d02ce02d80b1032e376c0ac80a3013e06e40528009035606740ae81130a021c5202dc0b101660494002805b01ba031c1768b310796381c03a8051030e2dea06ec2b900b7376c05880a3027604c409b805b01c206740cb80dd059a047a09cc04d0cb5047601f8db081ab0354004851481f70bb408e402f852e00ba079c14901f5002e004800a81bb054c0ce404f809e166a061c533018501f62e48009000e150c28684ad027101ae2298009037d01a61e6841908161112032c1db06360c54403406384aa090a005c00b04ea099c20d8d2f00fa377403580250b420672005c06f04ce106c0da82c3001635a46f0815c806f0374414403587aa389a001cb09006a2c4400182ed15f500d6584803500062bec01b820a806b00d403280630339019649581a500060172031c3d700062bec01b8ddd146e0b8c22284191601000e15c8002807732d4165400380060aec4fb400395ae2c3c01d8a3700c62c44001803708de0014398400396122c3c01d8a3700c62c4423783b900ca02641578afd0b76382416d86111602152c03f8003065a05cc18081a080c7018c1578afc80c700140e28ddd157900ee044822700762c4401b814680770bd4584403780762bec15c8037090100ee01b8b1105da2c2201bc40b161e2b5c002803513ee00242338037157a06741068afd055e017201bc0371bba28da01bc40b006e2af401d817f15e100ee56b83d7161e00d44fb8467158201441f381c703a2074c56380f31b2d00de01a89f708162c3c10e816300460024003846715ae00140268e7f041a15f457e819d0b320fec03181cd03ca07440be806904c900d656b81810c22152c15f8b0f006a2bec1598afd07ca2c24037803b157a1bd40f08a3700060c0c01b4181857e2c3c01a8afb05662bf41f28b0900762af44828ad6806b0afc587803b157a00d415b8b0915fa0f9410b4037806e2c0201dc1810076087c13c822700de3222113c2591611087e0c08ad7009a2b1c0f38d6b15ae060456081d3000a0afc5878b1108de120440e421d804e2c2456083e7042f078456b420b85ae32bc58041ff887a10fc10581ff08161b14123420b853a10fc205844b0576065c14e843f08960ce4196820b0a86102c004800704d60e4401486b70d7e128c1158c7b04fe0182105c52905cd07fe00480928217042c055418f831e282c1e381831c2e2dca0f8cbb9159a085c5eb41dd8616057c18641338e3227f45a2821d1699029e03780b71bba029c037813302bb00940ce40a78a0601bc05b80a700de04ca072c00903b9029e053806f004a022a053c00901ca0c646ed815d06e201c405383cd02ba0fc417f8419040a0dc4150818300de002405b808303e1077604d80ff03fe03fc46184a103b9051e20c8226828b05140a38792815302a47244209882e0e0a0e6c27702a607440e641e1800a0c7c482406d800a1882000c1e117fe000450a806f00da302c17782d714ea37d460140018412082c0f08bff132601940ce8025000230541768c0a83c3078415d8a1483c308245a08bbf0416304c00281c503c1082e5df82bf142a082c1048b41000a0f2c15a8251180108361df821e84170ae45ff4209808e2ffc1048a75007e377460a82e119b2300a104c089008e2ffc17d82f9047a305460883d71c310346049850b01a107861578c008393062c01241bf868201720dbc6b91a1905de6548dc71b0d032e00480ca81571e0c3f380ab0fba05dc3f140ab815633f43f141a580de) (q (ReplayFast.packedGroup 6 0x28645a380e10c42014c61282b5018a031e03a804b163d031600480e100f101de15c80268077102c0098480806b00ec53d8035031606340bf89e9153a1704526403b94f600ec12d805d006a0a5c19a81108077017401a829701a500d65438339150e00d40238a40806b058c543833b04b500a622380138012024c01a801300ba00ec01481028077001406a4035818a115c38f840b090a150c03b4013802635ac00982bb00ba00ea009c0c700ea0ccc002800900ba102c0ce81ff006a004c397873506da0552063c40b0582031615b805d055e0ad40738009018e067422480130189039e2a1863f00ba340415b822481b707e458240d981b2065a02cc22d00b1035e23184f481a301a401240cb8676009a02fc99500e9009e01380d1189e017460d4027804e061c60d402780ea00145c180d701962d4402f81d1183601740348191199a286c02880270cca0fac15a8c4080bf035c065844100ea035c20580cb01b20aac120805e81b301bc034815c81af0344627805d0281032e20583d101ae032c71b8c4e81af0f445c18075009a2ea40f381d319ba01d40028d2f0e41032e0688183084e04bc06540d1884e01d4626848100f5032e13c85a6816b090405a40c381860bd41798c3681872a041788a7c818300240e740ad87aa39ac15d805d1c79029e03f865280d30cd403482b9014e0562034c2b9009600dc19a8166806f00dc034406b81be01f202ec05d015a030403585e281830994056c1ff00bb012c02e80750083010404240a19a4a097a02ec05d0096011c0a383d5000e03bc22381ef0b2a082406180ad061e0ac405080d1032d010600280ab04820102053c40b064102060a582371c4100de15a8191013202dc01280a7057201740408335006d020615a80050102029e03f804d0cae0cd419781a081030d3c06a406985720afc0348081014e0cd406040a78572029a060c02502d5029e03480810126068a040c40b193501a6040806901f90176025805c80f711bc002807880970024025844680f3216405581490e621e74053807b107a01e4120853900de20a401280df0231029e39880a700f2006c1118860814f20f403dccad06de02aa038c09301e9016e05d82c0805f369c67a838a803f016c00f402b805e00aa02dc00b0471012e28380a6808b17f42fd85610ace03dc09381168087016c05b403d805201d201ac03503fe051a01cc13b00950046022840b002200f41558043007201ec0ba8071032501ee0028011008a102c01e8701003e02ac0a280430072036412180c100f6064a022c043007206740228063867a0092022c0110072010c0ce806305560114065408580e20aaa008c04300720114008819d056a0cf40424011808a00f4008840b00ba04e2008c011048200f4002827100bf017c00280db13da00140a940d3866e0442015c1f3147e00ac55840798012217a008c0710482002c002801101a6035c399800501b602d403c878f104e05340db847d08de144c08d4079800a02d400580e7000a01e2073c00501d1036e42c80db10bd035e00280b5001612a439940d3800a002c138407180161c04005807100220a42060c0050e4501c600580d3000a1c9c0a7872a803f001437b4011818201c46bf80110016001414980d301ae02ac14286050b8e0d4c41c879301be007a069c0050e5d01c61d28011800a02ac005804d0482004403881870cb60102038c04d0022097400581e719d601c404982b90b4d01c612e8ceb00e2169c0698dc9032d01c6023823a8023013438d800b00ba0f542a2824103aa01340bc831300e2142c261805d07aa0eb400884448083001439986f70e621cbc1cb8722801734d402684f5048601bc05b804d1a42002c020811d03120a3c01940e59cc20392070c00500e9028e08484e480eb01d45f5833901460cd41268ddd0101028e03a8beb067a0ce4079407581462cac03a833b03ed01d60518b2b094a04f403a8bc3179e1294073808d14ce02dc02e81ac8147028c03a80eb01d9028e03a833317860384051407580ea2f0c0c58b2b057604f4079c335179e2cac5678be504262eec24b8cdb05ee2fa203ac06f05762f3c0798b2b1786017403a871881e7062c5e140ed97ce06345e140eb979e283c5e1817f0b822dda054c2490c35028e023824c812b0b041018dee8047008c1dc81ca810b00140998a171686305c0b481248077086c0cf4029812a0ccc19682af05720a7414d80290c821c7c22b8137007602a4240403b98f200240038289140200ec70285c880530abc1968333012a0ae401480950572120405d83390666021404a8113001239241538a6905ba2f8204ac2af012a03bc06180bb04e2028c023859a8187051c2ca830a812b02ec15d80b6810b0ae4199832d055e02540148005017603b2014c48100520d541ac81370c82021204ac005055e057c04a8481009a035401a830a812b057c0b2833301760abc15d80b71b2a03bc13084471b36025438e870901e61dcc3b787770e8603ac25c826d080a075c061415f800a0ccc19c80bb022603b615d80b704e102ee15d80e10572247c0ce406780ce02ea070c339004a024a068c50301c101f657480d100fa2b92068c0d105da2bba068c2ef145e0bac0688aea80fb2ba41998aeb05e60b64517892915cd01ce0028e4703a601ca008c40b03fe0044076807c8227) (ReplayFast.packedGroup 6 0x162402a8072801f003c014800b000a00ba018c33d002100be01e81a2801f003c00285090047002c01e824c803b00c400e803d1419007600e8031005e002c02e804d00ea05fc01e8b750046299200ec031003a00ba018c05d00be0132017c02f00620174026807508da0092018c05d009a01d401e8057032e00c40dd81bd010e08ac057403180ba0bb4026402f807a0174026807505da2f4a010c03b0041009601d80788037058c0ce401988da0132008c03b001e00a40088013009a006403c8025086200ec00d80b4804b00ec00d80290026013405e84bd0076183200cc03b001e00a40088013009a009421c8018804b0044009807480230044012833b00220094005800f00520142012c00f005207040238037191d004601d800500360044098803b0022001400d8025006e3742012c00f005216e2008c00f0052020c069803b000a006c063400f801e009401780050022004c0858e810062011c19f80908063001c02d402f80a6009601280470062009402380070016004c2dc4025804a0ccc0178031800e0122017c03b000a006c0098dd0804b00ec0078025000a042c00d846a804b001c005804d004a00f41a14025801e23e418282fd0529004e01d802e801f001c01d8013025215140128021001d0096094854500260094002801f0156010403540258026003e198800e802713741ba8dc706b2097c096854505060174094400f86ea003c012800702520f7c67985450142004c1d98038804b027471f8042801f00940038031001d009601d8375008e02740e0817700860174117892907be013c025400f86ea0d0c0d981f1000e0804012800e80630dd4094854504be371c19383250062038c6548221007e0bdc026403f95a208645e28b2d031a062c717804717da28445bc80a917a100e60fd811f007e090c0bf803903d5018e018818d013d00c65e5805d009a00c40a1405f85da01d2018c2b9008e070402e804d00062ccc018809d17ea0abc15d8bdd00ea0bd47088a6f032e029409a80ae80b7002c06940538016001c029405780ba020c029c33b00a30cdc007404d809a014404181a280a30134005833f14da01d41798bee809b01240238b3115aa086419c8bf68093002c0d1401d808e2f4a00bc21900f9004e127801702022d7412f40078026326c0058007015a0932003c005015a001c009800b1936006c01a802705f20912003c0470052142c727850300a2013402484fb07ae017449380b1000e106400e40518016091c014404b803601d2022c0131935010e06680a28083004412540098012048a017c0090081009600480a680430024042401d801201c200dc00904e100660048260802b002437b4007800e0bfa005c0090125001e003800980320054312806f004a002c00484af04c9002e00a8625003201bc01284ad04c9002600a80190042189403780d11a5e016c14f80090086035c02b8051003a1334072802500ba002c2588205001a24a419a801b086611b408a401b8032017400582f105d604fc5ab40158012002c00d80ff1a5e01940178089002a0c8c05c404384860062017c0210012002c04d87cf0c4a1efc03780190f1200943e88045005e00840378019004a0024005809b0f9e1f4431287bf0f1212bc0214045895a010e04787d2805f0084004800b013601bc00c80d11a5e016c3e484b90c4a1efc08282a90d160094252820519de32c4060827c804301bc00c8025094a002c004802100860c6c3c5862502920dbc3e087cb0a8200bc3ea4043808a010c00580090636231a022c04300420114312800b00120c6c05988b8808b002c004831b1029010e0378019004a1294068800b0012011418d82cf053e010c4044045829a34bc044836f0716037c02240438a7209a2010c01900de0344697805f053e0024005809b004a129400a853904d20c6c0fa401d803201bc031401b80de054400c805d0086189406a800a8033008469780190096006c037801d00a6016c103865708120e1c184826480a701bc146401d8096006c005800901fe03540328015000a048435385c30c4e007424a82b102d50076004801b001600541918d2f00de016c1fe830702ad0066025800b0032007433a85b9067e030a00ec06f0332056c03481610039006e005806f02a2006c014812b0132010c06e80d4807f0ebc08f4037812600860378021016e00fc072810f008e014c0454021806e19bc010405f80de016a010c06f0132012c05b80e5007e00dc005815b19ba247c045825f073e05d40bd84df091e047c083808d004201fc02f81a9009a076202fc00b00120194035809a80a7336404a40518012014201bc03704c9014646287cf116e0204468403780de05440338d2e8017002c03b805d018a01bc068805f00ee01bc07280b6801701441e28d2f006e058c03b805d018a01bc0048083012e01d4005837b00f601b40298c5d059a036a04bc16300de0362028c07700ba025c0288b8c812f01dc02e8d2f01062c1c10c8c6f04263024006803718da01bc51080970456317c05780f90389014603b805d006e31b41df806f144201440368074812f01dc03782cd012e099201bc03700ed031e14b80ca80ef01dc0258c3307820ee461a8069186101de070806f1432031c618818316fe01447038076818f03141fe80c681c32d1c07083bf079601dc61840e180de))) (q (ReplayFast.packedGroup 3 0x85417d8a2c801b003419c8010801b00c400b801b00d200b413f8029050200340fe84970422009c0b18197048203ec0678060805b0034132401b802e01a4013801a802f003c38c8163002e004c0d94017802e003c38c4017802e308a015c03100f9007615c80630381001e00380748033009c00e4007800e006200ac00f002900a609d8058803311d400c402785760afc0058027005206140c5805d017e165c078802f03da0f9c0f08337005500a600582bb021a01142dc4027800e0aec00582b7057e009c0f6818b0b71009e03a8597004e00d417d8c5f077a169c0198bb1001e00b42bc8029171a06142dc4029990a) (q (ReplayFast.packedGroup 2 0x60018007031a0ae402e8000800f0064001c0070062000a003c00f004a001c5e3400380d20072000c04d00be2c9c0b1802700060674034800d000200aa001c003002600c400583350045002e02e800b0021000e018805d01760ce40b1800d0002032400182150cfe28b2008c00d0002058c06480030af6) (ReplayFast.packedGroup 0 0x4007801500120904001400180020084000801f000a000e01580df0155))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20389 : (runProg 6 (evenMask 217) (s20389,get4 s20389 0) p20389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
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
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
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
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5145 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,Z6762,Z1235,Z1235⟩,⟨(R (R Z2673 u20 20) u36 36),Z7604,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3762⟩,⟨⟨(R u65 Z232 65),(R Z5496 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1645 94),(R Z6980 u28 28),(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R (R Z2908 u88 88) u104 104),(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u15 Z621 15),Z6072,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1977,Z7151,Z1977,Z1977⟩,(R u94 Z3216 94),(R (R Z4743 u8 8) u76 76)⟩,⟨⟨(R u84 Z999 84),(R Z6380 u88 88),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7341 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3496,(R (R Z4903 u8 8) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5341 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1341,(R Z6867 u104 104),Z1341,Z1341⟩,⟨(R u113 Z2743 113),(R Z7650 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3854⟩,⟨⟨(R u79 Z331 79),(R Z5647 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1782,(R Z7021 u104 104),Z1782,Z1782⟩,(R u113 Z2958 113),(R (R Z4184 u78 78) u124 124)⟩,⟨⟨(R u15 Z726 15),(R Z6144 u104 104),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2107 u42 42),Z7201,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3254 127),(R (R Z4784 u8 8) u86 86)⟩,⟨⟨Z1025,(R Z6492 u28 28),Z1025,Z1025⟩,⟨(R u113 Z2527 113),Z7421,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3563,(R (R Z4951 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5372 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1425 84),(R Z6910 u104 104),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2800 u102 102),(R Z7734 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3883⟩,⟨⟨(R u1 Z415 1),(R (R Z5833 u112 112) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u100 Z1867 100) u104 104),Z7067,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u127 Z3062 127),(R Z4312 u86 86)⟩,⟨⟨(R u79 Z757 79),Z6212,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2182 106),Z7226,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u63 Z3274 63),(R (R Z4809 u8 8) u112 112)⟩,⟨⟨Z1082,Z6616,Z1082,Z1082⟩,⟨(R u49 Z2546 49),(R (R Z7502 u28 28) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3615,(R Z5009 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5416 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z6946 u88 88),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u127 Z2850 127),Z7794,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4008 u8 8)⟩,⟨⟨(R u26 Z476 26),Z5968,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u38 Z1930 38),Z7104,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u127 Z3162 127),Z4552⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6288,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2350 38),(R Z7274 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3434,(R Z4856 u8 8)⟩,⟨⟨Z1171,Z6712,Z1171,Z1171⟩,⟨(R u49 Z2595 49),(R Z7542 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3684,(R (R (R Z5082 u78 78) u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5180 u78 78) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1274,Z6785,Z1274,Z1274⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z7616 u104 104),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3767⟩,⟨⟨Z247,Z5502,Z247,Z247⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6997,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2912,(R Z4104 u76 76)⟩,⟨⟨(R u79 Z657 79),Z6092,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2015,(R Z7157 u104 104),Z2015,Z2015⟩,(R u94 Z3222 94),(R (R Z4748 u8 8) u76 76)⟩,⟨⟨(R u84 Z1006 84),(R Z6404 u28 28),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2476 u44 44),(R Z7363 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3517,(R (R (R Z4917 u76 76) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5349 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1366 u28 28),Z6884,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u38 Z2756 38),(R (R Z7660 u28 28) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3861⟩,⟨⟨(R u79 Z341 79),Z5727,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u100 Z1797 100),Z7036,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u26 Z2978 26),(R Z4272 u86 86)⟩,⟨⟨(R u15 Z735 15),Z6164,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2135 u107 107),(R Z7206 u88 88),(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R u127 Z3261 127),(R (R Z4791 u8 8) u86 86)⟩,⟨⟨Z1046,Z6548,Z1046,Z1046⟩,⟨(R u113 Z2531 113),(R Z7446 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3572,(R Z4958 u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z5403 u86 86) u107 107),Z87,Z87⟩,⟨(R Z1468 u30 30),(R Z6920 u28 28),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7746,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,(R (R Z3976 u8 8) u76 76)⟩,⟨⟨(R u65 Z440 65),(R Z5863 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1891,(R Z7082 u88 88),Z1891,Z1891⟩,(R (R Z3095 u28 28) u44 44),(R Z4362 u124 124)⟩,⟨⟨(R u15 Z762 15),Z6232,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2300,(R Z7234 u28 28),Z2300,Z2300⟩,Z3317,(R Z4827 u8 8)⟩,⟨⟨Z1089,(R Z6640 u104 104),Z1089,Z1089⟩,⟨(R u49 Z2550 49),(R (R Z7510 u28 28) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3620,(R (R (R Z5043 u76 76) u107 107) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z5442,(R (R (R Z167 u8 8) u20 20) u36 36),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6955 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2869,(R Z7828 u104 104),Z2869,Z2869⟩,(R (R Z4028 u8 8) u107 107)⟩,⟨⟨(R u15 Z518 15),Z6000,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u38 Z1934 38),(R (R Z7111 u28 28) u104 104),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3166 127),(R (R Z4680 u107 107) u112 112)⟩,⟨⟨(R Z887 u20 20),(R Z6304 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z2357 38),Z7287,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3454,(R Z4880 u8 8)⟩,⟨⟨(R Z1179 u88 88),(R Z6724 u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2608 49),(R (R Z7550 u88 88) u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3716,(R (R Z5087 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5187 u78 78) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1286 u90 90),(R Z6802 u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2707 49),Z7629,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3793⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5506 u124 124),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7007,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2940 113),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R Z669 u78 78),Z6108,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z2028 u104 104),Z7172,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3233 63),(R (R Z4753 u8 8) u78 78)⟩,⟨⟨(R u84 Z1016 84),Z6444,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 Z2509 49),Z7397,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3538,(R (R Z4940 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5359 u86 86) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1376,Z6891,Z1376,Z1376⟩,⟨(R u38 Z2767 38),(R (R Z7670 u28 28) u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3868⟩,⟨⟨Z380,(R Z5740 u107 107),Z380,Z380⟩,⟨(R u100 Z1847 100),Z7043,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R Z3013 u90 90) u124 124),(R Z4296 u86 86)⟩,⟨⟨(R u79 Z744 79),Z6176,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7213 u88 88),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u63 Z3266 63),(R (R Z4796 u8 8) u86 86)⟩,⟨⟨(R Z1070 u86 86),Z6568,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u113 Z2537 113),(R Z7472 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3579,(R (R Z4964 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5408 u86 86) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1479 94),Z6931,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u63 Z2826 63),(R Z7753 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z3990 u8 8)⟩,⟨⟨(R u65 Z449 65),(R (R Z5869 u112 112) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1920 u102 102),(R Z7091 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u63 Z3128 63),Z4524⟩,⟨⟨(R u79 Z792 79),(R Z6248 u28 28),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2319,(R Z7250 u104 104),Z2319,Z2319⟩,Z3325,(R Z4835 u8 8)⟩,⟨⟨Z1129,Z6660,Z1129,Z1129⟩,⟨(R u113 Z2571 113),(R Z7527 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3641,(R (R (R Z5052 u76 76) u112 112) u124 124)⟩⟩,⟨⟨⟨Z194,(R Z5458 u107 107),Z194,Z194⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6959 u28 28),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2874,Z7849,Z2874,Z2874⟩,(R Z4038 u8 8)⟩,⟨⟨Z567,Z6032,Z567,Z567⟩,⟨(R u38 Z1938 38),(R Z7117 u28 28),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R Z3199 u30 30),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨(R Z940 u20 20),Z6336,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2364,Z7292,Z2364,Z2364⟩,Z3460,(R (R Z4894 u8 8) u112 112)⟩,⟨⟨Z1186,Z6731,Z1186,Z1186⟩,⟨(R u113 Z2624 113),(R Z7563 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3733,(R (R Z5098 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5321 u86 86) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1308 26),(R (R Z6822 u28 28) u104 104),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2732 113),(R Z7644 u28 28),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3817⟩,⟨⟨(R u15 Z315 15),Z5605,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z7014,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u113 Z2952 113),(R Z4148 u78 78)⟩,⟨⟨(R Z694 u30 30),(R Z6124 u28 28),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2038,(R Z7188 u88 88),Z2038,Z2038⟩,(R u127 Z3249 127),(R (R Z4760 u8 8) u78 78)⟩,⟨⟨(R u84 Z1020 84),(R Z6460 u28 28),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 Z2517 49),(R (R Z7404 u88 88) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3547,(R (R Z4947 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5367 u86 86) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1389,Z6902,Z1389,Z1389⟩,⟨(R u38 Z2773 38),(R Z7684 u28 28),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3879⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5750 u124 124),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z7050,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u63 Z3024 63),(R Z4303 u86 86)⟩,⟨⟨(R u79 Z750 79),Z6196,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z7218,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u63 Z3270 63),(R Z4801 u8 8)⟩,⟨⟨Z1075,Z6596,Z1075,Z1075⟩,⟨(R u49 Z2542 49),(R Z7491 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3595,(R Z4999 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5412 u86 86) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1493,(R Z6939 u104 104),Z1493,Z1493⟩,⟨(R u127 Z2841 127),Z7768,(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4002 u8 8)⟩,⟨⟨Z459,Z5918,Z459,Z459⟩,⟨(R u38 Z1926 38),(R Z7095 u28 28),(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u127 Z3151 127),(R Z4540 u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6268 u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2344,Z7256,Z2344,Z2344⟩,Z3357,(R (R Z4847 u8 8) u124 124)⟩,⟨⟨Z1153,Z6696,Z1153,Z1153⟩,⟨(R u113 Z2576 113),(R (R Z7532 u88 88) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3675,(R (R Z5073 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5462 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1628 u28 28) u30 30),(R Z6974 u28 28),(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,Z2883,(R (R Z4044 u8 8) u124 124)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z6052,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u38 Z1942 38),Z7135,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u94 Z3210 94),(R (R Z4736 u8 8) u76 76)⟩,⟨⟨(R u84 Z950 84),(R (R Z6356 u28 28) u88 88),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2401,(R Z7316 u88 88),Z2401,Z2401⟩,Z3488,(R (R (R Z4899 u8 8) u112 112) u124 124)⟩,⟨⟨(R Z1204 u20 20),(R Z6750 u88 88),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u113 Z2635 113),(R Z7574 u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3758,(R Z5124 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5146 u78 78) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z1236 26),Z6763,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z7611,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3763⟩,⟨⟨(R u65 Z237 65),(R Z5499 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1657 u88 88),(R Z6981 u28 28),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R (R Z2909 u88 88) u104 104),(R Z4078 u76 76)⟩,⟨⟨(R u15 Z622 15),(R Z6076 u104 104),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1978,(R Z7154 u104 104),Z1978,Z1978⟩,(R u94 Z3218 94),(R (R (R Z4745 u8 8) u76 76) u107 107)⟩,⟨⟨(R u84 Z1000 84),(R Z6388 u88 88),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7355 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3498,(R (R (R Z4905 u76 76) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5344 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1362 u28 28),(R Z6868 u104 104),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2744 113),(R Z7651 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3858⟩,⟨⟨(R u79 Z334 79),(R Z5650 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1783,Z7032,Z1783,Z1783⟩,Z2961,(R Z4188 u78 78)⟩,⟨⟨(R u15 Z727 15),Z6148,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2108 u42 42),(R Z7202 u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3255 127),(R (R Z4786 u8 8) u86 86)⟩,⟨⟨Z1026,Z6536,Z1026,Z1026⟩,⟨(R u113 Z2528 113),(R Z7432 u28 28),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3564,(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5393 u86 86) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6914,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2801 u86 86),(R Z7741 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,(R Z3895 u8 8)⟩,⟨⟨(R u1 Z426 1),(R Z5835 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1871,(R Z7070 u28 28),Z1871,Z1871⟩,(R (R Z3068 u107 107) u124 124),Z4328⟩,⟨⟨Z758,Z6220,Z758,Z758⟩,⟨(R u106 Z2187 106),(R Z7228 u28 28),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u127 Z3292 127),(R Z4810 u8 8)⟩,⟨⟨Z1083,Z6620,Z1083,Z1083⟩,⟨(R u49 Z2547 49),(R (R (R Z7505 u28 28) u88 88) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3616,(R (R Z5010 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5417 u86 86) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R (R Z6947 u28 28) u88 88),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94)⟩,⟨(R u127 Z2852 127),(R Z7799 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4018 u8 8)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z5976 u88 88),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u38 Z1931 38),Z7105,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u127 Z3163 127),(R Z4628 u107 107)⟩,⟨⟨Z864,Z6292,Z864,Z864⟩,⟨Z2351,(R Z7275 u104 104),Z2351,Z2351⟩,Z3437,(R (R Z4857 u8 8) u124 124)⟩,⟨⟨Z1174,Z6713,Z1174,Z1174⟩,⟨(R u49 Z2596 49),(R Z7544 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3686,(R (R (R Z5084 u78 78) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5183 u78 78) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1282 u90 90),(R (R Z6794 u28 28) u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R Z7617 u104 104),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,Z3771⟩,⟨⟨(R u38 Z267 38),(R Z5503 u112 112),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6998,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2920 49),(R (R Z4106 u76 76) u112 112)⟩,⟨⟨(R u79 Z658 79),Z6096,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z2024 u104 104),Z7167,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u94 Z3223 94),(R (R (R Z4749 u8 8) u76 76) u124 124)⟩,⟨⟨(R u84 Z1010 84),Z6412,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2477 u44 44),(R Z7380 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3525,(R (R Z4918 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5350 u86 86) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1369,(R Z6887 u88 88),Z1369,Z1369⟩,⟨Z2762,(R Z7663 u28 28),Z2762,Z2762⟩,Z3863⟩,⟨⟨(R u79 Z343 79),(R Z5728 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u100 Z1798 100),Z7038,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u26 Z2980 26),(R Z4282 u86 86)⟩,⟨⟨(R u15 Z741 15),Z6166,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z7208 u88 88) u104 104),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u127 Z3263 127),(R (R (R Z4793 u8 8) u86 86) u107 107)⟩,⟨⟨Z1048,Z6556,Z1048,Z1048⟩,⟨(R u113 Z2532 113),Z7450,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3574,(R Z4961 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5404 u86 86) u107 107) u112 112),Z88,Z88⟩,⟨(R Z1470 u30 30),Z6922,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7750 u104 104),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,(R (R Z3978 u8 8) u78 78)⟩,⟨⟨(R u65 Z441 65),(R Z5865 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1911,(R (R Z7083 u28 28) u88 88),Z1911,Z1911⟩,(R (R Z3096 u28 28) u44 44),(R Z4364 u124 124)⟩,⟨⟨(R u15 Z764 15),Z6236,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2302,(R Z7236 u28 28),Z2302,Z2302⟩,Z3318,(R Z4830 u8 8)⟩,⟨⟨Z1092,(R Z6644 u104 104),Z1092,Z1092⟩,⟨(R u49 Z2551 49),(R (R Z7511 u28 28) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3632,(R (R Z5044 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5450 u112 112),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6956 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2870,(R Z7829 u104 104),Z2870,Z2870⟩,(R Z4030 u8 8)⟩,⟨⟨(R u15 Z519 15),Z6016,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u38 Z1935 38),(R Z7114 u28 28),(R u38 Z1935 38),(R u38 Z1935 38)⟩,Z3185,(R Z4684 u107 107)⟩,⟨⟨(R u84 Z906 84),Z6312,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2358,Z7288,Z2358,Z2358⟩,Z3455,(R (R Z4881 u8 8) u124 124)⟩,⟨⟨(R Z1180 u88 88),Z6728,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2610 49),(R (R Z7551 u88 88) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3719,(R Z5089 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5189 u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1296 26),(R Z6804 u88 88),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2719 49),Z7631,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3794⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z5507,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7009 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2943 113),(R Z4118 u76 76)⟩,⟨⟨Z680,Z6112,Z680,Z680⟩,⟨Z2029,(R Z7174 u88 88),Z2029,Z2029⟩,(R u63 Z3237 63),(R (R Z4755 u8 8) u78 78)⟩,⟨⟨(R (R u84 Z1017 84) u88 88),Z6446,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u49 Z2514 49),(R (R Z7399 u28 28) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3542,(R (R Z4941 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5360 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1381,(R Z6894 u104 104),Z1381,Z1381⟩,⟨Z2768,(R (R Z7671 u28 28) u104 104),Z2768,Z2768⟩,Z3874⟩,⟨⟨(R Z400 u88 88),(R Z5743 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u100 Z1848 100),Z7044,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3018,(R (R Z4298 u86 86) u112 112)⟩,⟨⟨(R u79 Z745 79),(R Z6178 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z7214 u88 88),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u63 Z3267 63),(R (R (R Z4797 u8 8) u86 86) u124 124)⟩,⟨⟨(R Z1071 u86 86),Z6572,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u113 Z2538 113),Z7486,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3589,(R Z4965 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5409 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1480 94),(R Z6932 u88 88),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 Z2834 127),Z7764,(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z3992 u8 8)⟩,⟨⟨(R u65 Z450 65),(R Z5870 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1922 u102 102),(R Z7092 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u63 Z3136 63),(R Z4530 u107 107)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6256,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2321,Z7253,Z2321,Z2321⟩,Z3328,(R (R Z4836 u8 8) u124 124)⟩,⟨⟨Z1130,Z6668,Z1130,Z1130⟩,⟨(R u113 Z2572 113),(R Z7528 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3642,(R (R Z5053 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5459,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6967,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2875,Z7852,Z2875,Z2875⟩,(R Z4039 u8 8)⟩,⟨⟨Z576,Z6036,Z576,Z576⟩,⟨(R u38 Z1939 38),Z7129,(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R Z3200 u30 30),(R Z4732 u124 124)⟩,⟨⟨(R Z941 u20 20),Z6344,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 Z2368 38),(R (R Z7308 u28 28) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3463,(R Z4895 u8 8)⟩,⟨⟨Z1191,Z6735,Z1191,Z1191⟩,⟨(R u113 Z2632 113),(R Z7564 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3735,(R Z5099 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5323 u86 86) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R Z6841 u104 104),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u113 Z2733 113),(R (R Z7645 u28 28) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3829⟩,⟨⟨(R u15 Z318 15),(R Z5606 u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z7018 u104 104),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,(R u113 Z2953 113),(R Z4160 u78 78)⟩,⟨⟨(R Z695 u30 30),Z6132,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u38 Z2044 38),(R Z7190 u28 28),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u127 Z3250 127),(R (R (R Z4764 u8 8) u78 78) u112 112)⟩,⟨⟨(R (R u84 Z1021 84) u88 88),(R Z6464 u28 28),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u49 Z2524 49),(R Z7409 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3550,(R (R (R Z4948 u76 76) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5369 u86 86) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1390,(R Z6903 u88 88),Z1390,Z1390⟩,⟨Z2775,(R Z7685 u28 28),Z2775,Z2775⟩,Z3880⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5751,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7051,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u63 Z3025 63),(R Z4304 u86 86)⟩,⟨⟨(R u79 Z751 79),Z6200,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7220 u104 104),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u63 Z3271 63),(R Z4802 u8 8)⟩,⟨⟨Z1077,Z6600,Z1077,Z1077⟩,⟨(R u49 Z2543 49),(R (R Z7494 u88 88) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3596,(R Z5004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5413 u86 86) u112 112) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1499,Z6943,Z1499,Z1499⟩,⟨(R u127 Z2846 127),(R Z7769 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4005 u8 8)⟩,⟨⟨(R u26 Z462 26),Z5956,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u38 Z1927 38),Z7097,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u127 Z3152 127),Z4542⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6272,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2345,Z7264,Z2345,Z2345⟩,Z3359,(R Z4851 u8 8)⟩,⟨⟨Z1155,Z6700,Z1155,Z1155⟩,⟨(R u113 Z2577 113),(R Z7537 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3680,(R (R Z5075 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5463,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z6975 u28 28) u104 104),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,Z2886,(R Z4046 u8 8)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z6056 u28 28),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u38 Z1943 38),Z7136,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u94 Z3212 94),(R (R Z4738 u8 8) u76 76)⟩,⟨⟨(R u84 Z951 84),(R Z6364 u88 88),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7318 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3489,(R (R Z4900 u8 8) u112 112)⟩,⟨⟨(R (R Z1205 u8 8) u20 20),Z6751,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R u113 Z2636 113),(R Z7590 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3759,(R Z5135 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5168 u78 78) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1261,Z6778,Z1261,Z1261⟩,⟨(R u100 Z2685 100),(R Z7614 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3764⟩,⟨⟨(R u65 Z238 65),Z5500,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1659,Z6993,Z1659,Z1659⟩,(R (R Z2910 u88 88) u104 104),(R (R Z4098 u76 76) u107 107)⟩,⟨⟨(R u15 Z634 15),Z6080,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2001,(R Z7155 u104 104),Z2001,Z2001⟩,(R u94 Z3219 94),(R (R Z4746 u8 8) u76 76)⟩,⟨⟨(R u84 Z1004 84),(R Z6396 u88 88),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7360,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3501,(R (R Z4906 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5346 u86 86) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1363 u28 28),Z6881,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2745 113),(R (R Z7653 u28 28) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3859⟩,⟨⟨(R u79 Z335 79),(R Z5702 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1788 u36 36),Z7034,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2965,(R Z4262 u86 86)⟩,⟨⟨(R u15 Z728 15),Z6156,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z2115 106),(R (R Z7203 u28 28) u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3257 127),(R (R Z4787 u8 8) u86 86)⟩,⟨⟨Z1039,Z6540,Z1039,Z1039⟩,⟨(R u113 Z2529 113),(R Z7433 u28 28),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3566,(R Z4954 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5394 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1447,Z6915,Z1447,Z1447⟩,⟨(R (R Z2802 u86 86) u102 102),Z7744,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,(R Z3950 u107 107)⟩,⟨⟨(R u65 Z434 65),(R (R Z5857 u107 107) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u38 Z1873 38),Z7080,(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3082,(R Z4354 u112 112)⟩,⟨⟨(R u15 Z759 15),Z6224,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2212 u44 44),(R Z7229 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3294 127),(R (R Z4811 u8 8) u124 124)⟩,⟨⟨Z1086,Z6624,Z1086,Z1086⟩,⟨(R u49 Z2548 49),(R (R Z7508 u28 28) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3618,(R (R Z5032 u76 76) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5439 u112 112),Z141,Z141⟩,⟨(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R Z6949 u88 88),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94)⟩,⟨Z2855,(R Z7800 u104 104),Z2855,Z2855⟩,(R Z4020 u8 8)⟩,⟨⟨Z512,Z5992,Z512,Z512⟩,⟨(R u38 Z1932 38),(R Z7108 u28 28),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u127 Z3164 127),(R Z4644 u124 124)⟩,⟨⟨(R u26 Z881 26),(R Z6294 u88 88),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z2352,(R Z7276 u104 104),Z2352,Z2352⟩,Z3451,(R Z4858 u8 8)⟩,⟨⟨(R Z1176 u88 88),Z6714,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2597 49),(R (R Z7548 u88 88) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3688,(R (R Z5085 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5184 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1283 u90 90),(R Z6796 u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2700,Z7627,Z2700,Z2700⟩,Z3773⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5504 u112 112) u124 124),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6999,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2921 49),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u79 Z659 79),Z6100,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2025 u104 104),Z7168,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3224,(R (R Z4750 u8 8) u76 76)⟩,⟨⟨(R u84 Z1011 84),Z6416,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2478,(R Z7381 u104 104),Z2478,Z2478⟩,Z3528,(R (R Z4937 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5351 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1370,Z6888,Z1370,Z1370⟩,⟨(R u38 Z2763 38),(R Z7665 u28 28),(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3864⟩,⟨⟨(R u79 Z344 79),Z5729,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1817 u107 107),(R Z7039 u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u106 Z2997 106),(R Z4284 u86 86)⟩,⟨⟨(R u79 Z742 79),Z6168,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7211 u88 88),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3264,(R (R Z4794 u8 8) u86 86)⟩,⟨⟨Z1063,Z6560,Z1063,Z1063⟩,⟨(R u113 Z2534 113),Z7452,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3575,(R (R Z4962 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5405 u86 86) u107 107),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1471 u30 30),(R Z6925 u104 104),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2806,(R Z7751 u104 104),Z2806,Z2806⟩,(R (R Z3980 u8 8) u78 78)⟩,⟨⟨(R u65 Z446 65),(R Z5866 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1918 u102 102),(R Z7085 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R (R Z3097 u28 28) u44 44),(R Z4464 u124 124)⟩,⟨⟨(R u15 Z765 15),(R Z6240 u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2313,(R Z7237 u28 28),Z2313,Z2313⟩,Z3320,(R (R Z4832 u8 8) u107 107)⟩,⟨⟨Z1095,(R Z6648 u104 104),Z1095,Z1095⟩,⟨(R u113 Z2568 113),(R Z7523 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3633,(R Z5048 u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5452 u124 124),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6957 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2871,(R Z7830 u104 104),Z2871,Z2871⟩,(R (R Z4034 u8 8) u112 112)⟩,⟨⟨(R u15 Z531 15),Z6024,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u38 Z1936 38),(R Z7115 u28 28),(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3194,(R Z4704 u124 124)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6316,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u38 Z2362 38),Z7290,(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3456,(R Z4882 u8 8)⟩,⟨⟨Z1181,Z6729,Z1181,Z1181⟩,⟨(R u113 Z2621 113),(R Z7561 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3722,(R Z5091 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5190 u78 78) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1297 26),Z6817,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2727 113),Z7632,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3799⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z5508 u124 124),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7012,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2946 113),(R Z4120 u76 76)⟩,⟨⟨(R Z692 u30 30),(R Z6116 u88 88),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u38 Z2032 38),Z7175,(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u63 Z3247 63),(R (R Z4756 u8 8) u78 78)⟩,⟨⟨(R (R u84 Z1018 84) u88 88),Z6448,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u49 Z2515 49),(R Z7401 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3545,(R (R Z4944 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5361 u86 86) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1382,Z6899,Z1382,Z1382⟩,⟨(R u38 Z2769 38),(R (R Z7672 u28 28) u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3875⟩,⟨⟨(R Z401 u104 104),Z5744,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z7046 u104 104),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u63 Z3019 63),(R (R Z4300 u86 86) u112 112)⟩,⟨⟨(R u79 Z746 79),Z6184,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z7215 u28 28),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u63 Z3268 63),(R (R Z4798 u8 8) u86 86)⟩,⟨⟨(R Z1072 u86 86),Z6580,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u113 Z2540 113),Z7488,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3591,(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5410 u86 86) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1481 94),Z6933,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u127 Z2837 127),Z7766,(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z3998 u8 8)⟩,⟨⟨(R u65 Z452 65),(R Z5872 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1923,(R Z7093 u88 88),Z1923,Z1923⟩,(R u63 Z3138 63),Z4536⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6260,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2342,Z7254,Z2342,Z2342⟩,Z3351,(R (R Z4845 u8 8) u112 112)⟩,⟨⟨Z1135,Z6672,Z1135,Z1135⟩,⟨(R u113 Z2573 113),(R Z7529 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3651,(R (R Z5054 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5460 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6970,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2878,(R Z4040 u8 8)⟩,⟨⟨(R Z586 u28 28),Z6040,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u38 Z1940 38),(R Z7130 u104 104),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R Z3201 u30 30),(R (R (R Z4733 u8 8) u76 76) u78 78)⟩,⟨⟨(R u84 Z948 84),Z6348,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 Z2380 106),(R Z7310 u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3465,(R Z4897 u8 8)⟩,⟨⟨Z1197,(R Z6741 u104 104),Z1197,Z1197⟩,⟨(R u113 Z2633 113),(R Z7565 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3739,(R (R Z5100 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5324 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z6856 u104 104),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u113 Z2738 113),(R Z7648 u28 28),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3830⟩,⟨⟨(R u15 Z320 15),(R Z5628 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z7019 u104 104),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,(R u113 Z2955 113),(R (R Z4168 u78 78) u107 107)⟩,⟨⟨(R Z696 u30 30),Z6136,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2083,(R Z7195 u104 104),Z2083,Z2083⟩,(R u127 Z3251 127),(R (R Z4765 u8 8) u78 78)⟩,⟨⟨(R (R u84 Z1022 84) u88 88),(R Z6480 u28 28),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u113 Z2525 113),(R Z7410 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3551,(R (R Z4949 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5370 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1392,(R Z6905 u28 28),Z1392,Z1392⟩,⟨Z2781,(R Z7686 u28 28),Z2781,Z2781⟩,Z3881⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5824 u107 107) u112 112),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u100 Z1860 100),Z7052,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u63 Z3037 63),(R (R Z4306 u86 86) u124 124)⟩,⟨⟨(R u79 Z754 79),Z6204,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z7224,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u63 Z3272 63),(R Z4805 u8 8)⟩,⟨⟨Z1079,(R Z6604 u104 104),Z1079,Z1079⟩,⟨(R u49 Z2544 49),(R Z7497 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3613,(R (R Z5006 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5414 u86 86) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1530 94),Z6944,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u127 Z2847 127),(R Z7779 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4006 u8 8)⟩,⟨⟨(R u26 Z465 26),Z5960,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u38 Z1928 38),Z7098,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u127 Z3153 127),Z4544⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6280,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2347,Z7268,Z2347,Z2347⟩,Z3432,(R (R Z4853 u8 8) u107 107)⟩,⟨⟨Z1167,Z6704,Z1167,Z1167⟩,⟨Z2593,(R Z7538 u88 88),Z2593,Z2593⟩,Z3682,(R (R Z5077 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5485,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1630 u30 30),(R Z6978 u28 28),(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2896,(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z6064,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u38 Z1944 38),Z7144,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u94 Z3213 94),(R (R Z4739 u8 8) u76 76)⟩,⟨⟨Z969,(R Z6368 u88 88),Z969,Z969⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7319 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3491,(R (R Z4901 u8 8) u124 124)⟩,⟨⟨(R (R Z1207 u8 8) u20 20),(R Z6752 u28 28),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z2647,Z7595,Z2647,Z2647⟩,Z3760,(R Z5140 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5169 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1273,(R Z6779 u88 88),Z1273,Z1273⟩,⟨(R u84 Z2686 84),(R Z7615 u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3765⟩,⟨⟨(R u65 Z239 65),(R Z5501 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6994 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2911 u88 88) u104 104),(R (R Z4100 u76 76) u107 107)⟩,⟨⟨(R u79 Z656 79),Z6088,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2002,(R Z7156 u104 104),Z2002,Z2002⟩,(R u94 Z3221 94),(R (R (R Z4747 u8 8) u76 76) u112 112)⟩,⟨⟨(R u84 Z1005 84),(R Z6400 u88 88),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2475 u44 44),Z7361,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3506,(R (R Z4910 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5348 u86 86) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1364 u28 28),Z6883,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2753,(R Z7658 u28 28),Z2753,Z2753⟩,Z3860⟩,⟨⟨(R u79 Z340 79),(R Z5705 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1789 u36 36),Z7035,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u26 Z2972 26),(R Z4264 u86 86)⟩,⟨⟨(R u15 Z731 15),Z6160,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z2116 106),(R Z7205 u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3260 127),(R (R Z4788 u8 8) u86 86)⟩,⟨⟨Z1044,(R Z6544 u104 104),Z1044,Z1044⟩,⟨(R u113 Z2530 113),Z7445,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3569,(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5395 u86 86) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1464,Z6916,Z1464,Z1464⟩,⟨(R (R Z2803 u86 86) u102 102),Z7745,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,(R (R Z3974 u8 8) u76 76)⟩,⟨⟨(R u65 Z437 65),(R (R Z5860 u107 107) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1886,Z7081,Z1886,Z1886⟩,(R (R Z3094 u28 28) u44 44),(R Z4356 u112 112)⟩,⟨⟨(R u15 Z761 15),Z6228,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2214 u44 44),(R (R Z7231 u28 28) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3299 127),(R Z4812 u8 8)⟩,⟨⟨Z1088,Z6628,Z1088,Z1088⟩,⟨(R u49 Z2549 49),(R (R Z7509 u28 28) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3619,(R Z5033 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R Z5441 u124 124),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6952 u88 88) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2859,(R Z7801 u104 104),Z2859,Z2859⟩,(R (R Z4026 u8 8) u107 107)⟩,⟨⟨(R u15 Z513 15),Z5996,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u38 Z1933 38),(R Z7110 u28 28),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u127 Z3165 127),(R Z4676 u107 107)⟩,⟨⟨(R u26 Z882 26),(R Z6296 u88 88),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z2356 38),(R Z7277 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3452,(R (R Z4879 u8 8) u112 112)⟩,⟨⟨(R Z1177 u88 88),(R Z6719 u28 28),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2598 49),(R (R Z7549 u88 88) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3697,(R (R (R Z5086 u78 78) u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5186 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1285 u90 90),(R (R Z6799 u88 88) u104 104),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2706 49),Z7628,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3774⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z5505 u112 112),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7000,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2932 49),(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u79 Z660 79),Z6104,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2027 u104 104),Z7171,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3232 63),(R (R (R Z4752 u8 8) u78 78) u86 86)⟩,⟨⟨(R u84 Z1012 84),Z6436,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2479 u44 44),Z7395,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3530,(R (R Z4939 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5352 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1371,(R Z6889 u28 28),Z1371,Z1371⟩,⟨(R u38 Z2765 38),(R (R Z7669 u28 28) u104 104),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3866⟩,⟨⟨(R u79 Z346 79),(R Z5730 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z7041 u28 28),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u106 Z3008 106),(R (R Z4292 u86 86) u107 107)⟩,⟨⟨(R u79 Z743 79),Z6172,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z7212 u88 88),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u63 Z3265 63),(R (R (R Z4795 u8 8) u86 86) u112 112)⟩,⟨⟨Z1064,Z6564,Z1064,Z1064⟩,⟨(R u113 Z2535 113),(R Z7471 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3578,(R Z4963 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5406 u86 86) u107 107) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 Z1478 94),Z6930,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u63 Z2814 63),(R Z7752 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R (R Z3986 u8 8) u86 86)⟩,⟨⟨(R u65 Z447 65),Z5867,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1919 u102 102),(R (R Z7088 u88 88) u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u63 Z3127 63),Z4472⟩,⟨⟨(R u15 Z768 15),Z6244,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2314,Z7249,Z2314,Z2314⟩,Z3324,(R (R Z4834 u8 8) u112 112)⟩,⟨⟨(R Z1101 u30 30),(R Z6652 u104 104),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u113 Z2569 113),(R (R Z7524 u88 88) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3639,(R (R Z5051 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z5456,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6958 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2872,(R Z7832 u104 104),Z2872,Z2872⟩,(R Z4037 u8 8)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z6028,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u38 Z1937 38),(R Z7116 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3198,(R Z4712 u112 112)⟩,⟨⟨Z917,Z6320,Z917,Z917⟩,⟨(R u38 Z2363 38),Z7291,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3458,(R (R Z4891 u8 8) u107 107)⟩,⟨⟨Z1184,Z6730,Z1184,Z1184⟩,⟨(R u113 Z2622 113),(R Z7562 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3724,(R Z5094 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5191 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1298 26),(R Z6819 u28 28),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2731 113),(R Z7643 u28 28),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3800⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z5600,(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1712,Z7013,Z1712,Z1712⟩,(R u113 Z2947 113),(R (R Z4128 u78 78) u86 86)⟩,⟨⟨Z693,Z6120,Z693,Z693⟩,⟨(R u38 Z2033 38),Z7179,(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u127 Z3248 127),(R (R Z4757 u8 8) u78 78)⟩,⟨⟨(R (R u84 Z1019 84) u88 88),(R Z6456 u28 28),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u49 Z2516 49),(R Z7402 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3546,(R (R (R Z4946 u76 76) u86 86) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5365 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1388,Z6900,Z1388,Z1388⟩,⟨Z2771,(R Z7683 u28 28),Z2771,Z2771⟩,Z3878⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5747 u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7049,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u63 Z3023 63),(R Z4302 u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z6188 u28 28),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7217,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u63 Z3269 63),(R Z4800 u8 8)⟩,⟨⟨(R Z1074 u86 86),Z6588,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2541,(R (R Z7489 u28 28) u88 88),Z2541,Z2541⟩,Z3593,(R Z4988 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5411 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1482 94),(R Z6934 u28 28),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u127 Z2840 127),Z7767,(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4000 u8 8)⟩,⟨⟨Z455,Z5890,Z455,Z455⟩,⟨(R u38 Z1925 38),(R Z7094 u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u63 Z3140 63),(R Z4538 u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6264,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2343,Z7255,Z2343,Z2343⟩,Z3352,(R Z4846 u8 8)⟩,⟨⟨Z1139,Z6692,Z1139,Z1139⟩,⟨(R u113 Z2574 113),(R Z7530 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3672,(R Z5055 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5461,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1606,(R Z6972 u28 28),Z1606,Z1606⟩,Z2880,(R (R Z4042 u8 8) u124 124)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z6046 u88 88),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u38 Z1941 38),Z7133,(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R Z3203 u30 30),(R (R (R Z4735 u8 8) u76 76) u86 86)⟩,⟨⟨(R u84 Z949 84),(R Z6352 u88 88),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R Z7313 u88 88) u104 104),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,Z3467,(R (R Z4898 u8 8) u112 112)⟩,⟨⟨(R (R Z1203 u8 8) u20 20),Z6747,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u113 Z2634 113),(R Z7566 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3756,(R Z5116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5325 u86 86) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R Z6866 u104 104),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u113 Z2739 113),(R Z7649 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3832⟩,⟨⟨(R u79 Z328 79),Z5629,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1765,(R Z7020 u104 104),Z1765,Z1765⟩,(R u113 Z2956 113),(R (R Z4176 u78 78) u112 112)⟩,⟨⟨(R Z697 u30 30),Z6140,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2096,Z7200,Z2096,Z2096⟩,(R u127 Z3253 127),(R (R (R Z4766 u8 8) u78 78) u124 124)⟩,⟨⟨Z1023,(R Z6488 u28 28),Z1023,Z1023⟩,⟨(R u113 Z2526 113),Z7419,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3559,(R (R (R Z4950 u76 76) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5371 u86 86) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1393,Z6907,Z1393,Z1393⟩,⟨Z2790,(R Z7687 u28 28),Z2790,Z2790⟩,Z3882⟩,⟨⟨(R u1 Z414 1),(R Z5825 u107 107),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z7054 u88 88),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u127 Z3057 127),(R (R Z4308 u86 86) u124 124)⟩,⟨⟨(R u79 Z755 79),(R Z6208 u104 104),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z2180 106),Z7225,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u63 Z3273 63),(R Z4808 u8 8)⟩,⟨⟨Z1080,Z6608,Z1080,Z1080⟩,⟨(R u49 Z2545 49),(R Z7500 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3614,(R (R Z5008 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5415 u86 86) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),Z6945,(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94)⟩,⟨(R u127 Z2849 127),(R Z7780 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4007 u8 8)⟩,⟨⟨(R u26 Z471 26),Z5964,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u38 Z1929 38),(R Z7100 u104 104),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u127 Z3154 127),(R Z4546 u124 124)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6284,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2348,Z7270,Z2348,Z2348⟩,Z3433,(R (R Z4855 u8 8) u112 112)⟩,⟨⟨Z1168,Z6708,Z1168,Z1168⟩,⟨Z2594,(R (R Z7539 u88 88) u104 104),Z2594,Z2594⟩,Z3683,(R (R Z5080 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5486 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1644 94),(R Z6979 u28 28),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R Z2907 u88 88),(R (R Z4058 u76 76) u86 86)⟩,⟨⟨Z618,Z6068,Z618,Z618⟩,⟨(R u38 Z1948 38),(R Z7145 u104 104),(R u38 Z1948 38),(R u38 Z1948 38)⟩,Z3214,(R (R Z4740 u8 8) u76 76)⟩,⟨⟨(R u84 Z998 84),(R Z6372 u88 88),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7336 u28 28) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3495,(R Z4902 u8 8)⟩,⟨⟨(R (R Z1208 u8 8) u20 20),(R Z6757 u104 104),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7596,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3761,(R (R Z5144 u78 78) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20389 ok20389)

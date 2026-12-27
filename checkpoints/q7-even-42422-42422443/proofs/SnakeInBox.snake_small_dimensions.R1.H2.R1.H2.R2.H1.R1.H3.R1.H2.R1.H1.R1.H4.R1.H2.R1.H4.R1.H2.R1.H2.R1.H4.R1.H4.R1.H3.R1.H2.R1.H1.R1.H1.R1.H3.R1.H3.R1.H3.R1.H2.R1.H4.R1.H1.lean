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
private def s28826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 909835982286176326) (lf 57349)) (node (lf 855780147877691534) (lf 9297942731852075089960) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843418185) (lf 981897974504865868) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727597867061) (lf 801717706734059532) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 42333143932939) (lf 900827139535339566) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339772813353) (lf 927837185984856110) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882121) (lf 945832893937762316) (lf 66526426882121) (lf 66526426882121)) (node (lf 114852675792886373586534460) (lf 846777889042399252) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107144219) (lf 963880284506996808) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 5100798004) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 7248535640) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457287) (lf 909830483788398628) (lf 3457287) (lf 3457287))) (node (node (lf 1843361) (lf 85767007666204) (lf 1843361) (lf 1843361)) (node (lf 99740291179273090748661770) (lf 900822185156345914) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711753897) (lf 936849882931986440) (lf 16711753897) (lf 16711753897)) (node (lf 3342661) (lf 9002902918560800620594) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 3539321) (lf 990902975944425546) (lf 1204363)) (node (lf 32439284441139) (lf 8855256902879259574312) (lf 32439284441139) (lf 32439284441139)) (node (lf 131956429430990) (lf 1135039055815114828) (lf 131956429430990) (lf 131956429430990)) (node (lf 7986798647) (lf 7674737324360576057356) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 13086851124) (lf 13892706439) (lf 13892706439)) (node (lf 16711622825) (lf 927837185984954414) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139083) (lf 93464864047140) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 1098986069003108372) (lf 1056879) (lf 1056879))) (node (node (lf 85837127537679366701088780) (lf 131952334995532) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13490495621) (lf 123151745384500) (lf 13490495621) (lf 13490495621)) (node (lf 1990885) (lf 93461307097096) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 1098987168514752548) (lf 3490077) (lf 3490077))) (node (node (lf 56628003266567) (lf 963856087936139292) (lf 56628003266567) (lf 56628003266567)) (node (lf 42336231399437) (lf 113254932774976) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 107759387836424) (lf 15772246187) (lf 15772246187)) (node (lf 3457357) (lf 7674728341350577111096) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 878297595318222876) (lf 13221601413) (lf 13221601413)) (node (lf 29140480991253) (lf 900812289551695912) (lf 29140480991253) (lf 29140480991253)) (node (lf 133605361377491) (lf 8855446079352376918102) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950812216) (lf 76973062422540) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161240211) (lf 1008906383028650038) (lf 14161240211) (lf 14161240211)) (node (lf 138001260044443) (lf 1008901980485681198) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555702301) (lf 882808887433527356) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023615) (lf 1098999263142838292) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 1135024766928781398) (lf 270359) (lf 270359)) (node (lf 127007486189767) (lf 1117024657037197364) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852564549) (lf 107756703219720) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 6936777503711955402790) (lf 3326247) (lf 3326247))) (node (node (lf 1384489) (lf 1080949679992700956) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 1117010363385823296) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 115454627168264) (lf 16175194343) (lf 16175194343)) (node (lf 3490135) (lf 9002893916859104002108) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205152082650513412) (lf 900827139132686376) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93696104730989123407855654) (lf 8855401018067335692328) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106587159) (lf 111057050353672) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599019) (lf 134148203511828) (lf 16980599019) (lf 16980599019))) (node (node (lf 1761431) (lf 117658683621440) (lf 1761431) (lf 1761431)) (node (lf 68723570810909) (lf 9150593962542034059310) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 122608834773062) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 882803388063301668) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 8043537106642709839900) (lf 1564827) (lf 1564827)) (node (lf 48933703852101) (lf 963870381587398710) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 93464394285064) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 7748461271151486107698) (lf 3440955) (lf 3440955))) (node (node (lf 15772016811) (lf 9150593952646429409308) (lf 15772016811) (lf 15772016811)) (node (lf 8191291231262545068174) (lf 1117002666804346952) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 846753699786424332) (lf 1990771) (lf 1990771)) (node (lf 3318163) (lf 7748542345840383574084) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 9002947965552190685254) (lf 155659)) (node (lf 8781505959233624260750) (lf 900812289283096616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965261) (lf 1008923970718318668) (lf 7583965261) (lf 7583965261)) (node (lf 13724936103172250566708) (lf 7674692288364302270476) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537246853) (lf 981880387217866798) (lf 10537246853) (lf 10537246853)) (node (lf 66524279136297) (lf 1116988373152989230) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549304248486510664) (lf 1098955282677751820) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 141304224719069) (lf 909830483788398612) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550643867) (lf 1080973874818842696) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 123151745286196) (lf 680003) (lf 680003)) (node (lf 9445746397716005126304) (lf 76968229961736) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3293453) (lf 1098981670956531748) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 1008892084880834588) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 1116994970222952506) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117019166727536808) (lf 891816085010481160) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3260743) (lf 7748569357542543196210) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 1098992666073038928) (lf 7158066364012550996100)) (node (lf 133603213631667) (lf 8264979106917989695528) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033618214931) (lf 8855401038958056620110) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130775) (lf 7674755338759085572108) (lf 16712130775) (lf 16712130775))) (node (node (lf 663565) (lf 131948911951907) (lf 663565) (lf 663565)) (node (lf 33539064487963) (lf 1080959575597252654) (lf 33539064487963) (lf 33539064487963)) (node (lf 8191345281055680184474) (lf 115455096930340) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 1098987168514752532) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186381) (lf 963883583041880142) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834058006599) (lf 963883575726948404) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 107756703088648) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 111057922768932) (lf 3440927) (lf 3440927))) (node (node (lf 100617059377319) (lf 1116978477548437532) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132727140421) (lf 131948912148544) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429788193594314408036) (lf 108857557303304) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457359) (lf 7674737348549831868472) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764803079) (lf 927848736091652124) (lf 4764803079) (lf 4764803079)) (node (lf 33538930286613) (lf 927833887450169384) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482323) (lf 9150593986731289870426) (lf 16443482323) (lf 16443482323)) (node (lf 16712130805) (lf 91262015537172) (lf 16712130805) (lf 16712130805))) (node (node (lf 1243008891726479364) (lf 1116992774085738550) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9224227824150619963546) (lf 8043708253324154880046) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839366271999406604316) (lf 891820484734795844) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105473) (lf 891803990382395428) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 1080987066810892384) (lf 221199) (lf 221199)) (node (lf 8486466157489772093634) (lf 900819985864589366) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876165) (lf 5905874952) (lf 1876165) (lf 1876165)) (node (lf 3326251) (lf 9002857875967457067046) (lf 3326251) (lf 3326251))) (node (node (lf 31338833174537) (lf 8043708243428550230044) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 1117012562409111616) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 134148204101640) (lf 16040943791) (lf 16040943791)) (node (lf 3277145) (lf 909830484728037436) (lf 3277145) (lf 3277145)))) (node (node (node (lf 5033517067) (lf 1008898686447255592) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957911) (lf 9150566937645734903848) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 6376062984) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 945849385739436052) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 123156241842240) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021021) (lf 100059853537332) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 111057050468426) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 945853783786012708) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826967) (lf 9297915703657241051164) (lf 1826967) (lf 1826967)) (node (lf 12101460473106039095364) (lf 8043744286519220420662) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16711999689) (lf 882803388063301640) (lf 16711999689) (lf 16711999689)) (node (lf 3350935) (lf 846774592386596914) (lf 3350935) (lf 3350935))) (node (node (lf 102816082649227) (lf 783718697629237288) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 8265069196502723313736) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 936825693676011532) (lf 16577896691) (lf 16577896691)) (node (lf 3473761) (lf 9002920942854914785348) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 1098987168514900038) (lf 1138821)) (node (lf 7583834159) (lf 981877083783725096) (lf 7583834159) (lf 7583834159)) (node (lf 7584096337) (lf 1008926169741606988) (lf 7584096337) (lf 7584096337)) (node (lf 16712114405) (lf 7453367388276404027404) (lf 16712114405) (lf 16712114405))) (node (node (lf 647183) (lf 1116988376039227438) (lf 647183) (lf 647183)) (node (lf 66524816023593) (lf 8855256906177794457646) (lf 66524816023593) (lf 66524816023593)) (node (lf 67626206978123) (lf 107758515421204) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606975708) (lf 103361341259796) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627467) (lf 113262784528460) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 109956263641140) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 909804095508938760) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 945863679390810148) (lf 3178773) (lf 3178773))) (node (node (lf 10773132748219717271556) (lf 837755296893321244) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1053955576127045770) (lf 109956263641152) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255283307) (lf 103359999082504) (lf 8255283307) (lf 8255283307)) (node (lf 3424585) (lf 9002956961756329164850) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 120953527566424) (lf 2483101701)) (node (lf 1089973376418857106) (lf 92364077531176) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12470512453668770955282) (lf 8855446074954330406990) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781975) (lf 909804097791148044) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 136350381572148) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 7600959373956556062766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 882796792805621798) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 945870276460675092) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682637) (lf 1080977171206242382) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630151012359) (lf 981902372551442484) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925315) (lf 5905743880) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 114356457701412) (lf 3195173) (lf 3195173))) (node (node (lf 127005875314855) (lf 7896107269240841109532) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132727140365) (lf 981897974504865856) (lf 51132727140365) (lf 51132727140365)) (node (lf 13429788193594314358860) (lf 111056580591624) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3211601) (lf 7748569360841078079544) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355835527) (lf 1080971123422527516) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 1080956277062467624) (lf 64325255864341) (lf 64325255864341)) (node (lf 14765670596) (lf 105015977697340) (lf 14765670596) (lf 14765670596)) (node (lf 17249018041) (lf 103358119837716) (lf 17249018041) (lf 17249018041))) (node (node (lf 1243022086335799300) (lf 963877535123947578) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 35738222026781) (lf 9298086850338686091310) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353243) (lf 107758515585092) (lf 16980353243) (lf 16980353243)) (node (lf 8658067521) (lf 801734195516096548) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 1117024662070427760) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 981884780365217846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958119) (lf 846767993437601800) (lf 1958119) (lf 1958119)) (node (lf 3359031) (lf 7674647268860702900266) (lf 3359031) (lf 3359031))) (node (node (lf 12416524455) (lf 8043744272225569259548) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 1117024657037197376) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855513644349823500462) (lf 882782497342128140) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391835) (lf 936852083834486844) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11476787339) (lf 1116999921246863400) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 9298167911833444024360) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 134148203995144) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 882803388063301652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12349341846) (lf 136350381572160) (lf 12349341846) (lf 12349341846)) (node (lf 516155) (lf 900822184887795764) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 114355585351760) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 1098976173398310948) (lf 3219847) (lf 3219847))) (node (node (lf 270365) (lf 783712102170083356) (lf 270365) (lf 270365)) (node (lf 13490512069) (lf 9150666024534118629430) (lf 13490512069) (lf 13490512069)) (node (lf 16175112393) (lf 945853783786012680) (lf 16175112393) (lf 16175112393)) (node (lf 3506497) (lf 7748515314347014651954) (lf 3506497) (lf 3506497))) (node (node (lf 1540266) (lf 7379481348182792060968) (lf 1540266) (lf 1540266)) (node (lf 5436465229) (lf 8855401035659521736776) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 76973061996556) (lf 16577880275) (lf 16577880275)) (node (lf 3162467) (lf 9002947964452679057476) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 9002947967751213940810) (lf 1138823)) (node (lf 925737) (lf 1134999473396023336) (lf 925737) (lf 925737)) (node (lf 132506252353743) (lf 1080987063388209228) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147495) (lf 8117450174931155845132) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301985295) (lf 10939269172) (lf 5301985295) (lf 5301985295)) (node (lf 11511308769138242388008) (lf 7379535394676855488558) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 104576584825608357357961242) (lf 115455096930324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054572732) (lf 936856480001851412) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1286173) (lf 119857706909772) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 1008916274136809524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942115) (lf 76973061799944) (lf 942115) (lf 942115)) (node (lf 3375389) (lf 1098986069003108388) (lf 3375389) (lf 3375389))) (node (node (lf 10773348927598900822020) (lf 8855274910680699322396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162635) (lf 1008916274136809536) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943819) (lf 891820483057057800) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 9003001997752602951730) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864371) (lf 1008898681950699560) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 8265123247394833252438) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 8117504218126684389388) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 107214598045750) (lf 5570453523) (lf 5570453523)) (node (lf 103916399583387) (lf 8855337970971087274030) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605901) (lf 882803389875388466) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056439) (lf 1098992666072973332) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489084556) (lf 1008923977362178134) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217785703672605851654) (lf 1080983764853276724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 93461307228168) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 134148203937828) (lf 3326245) (lf 3326245))) (node (node (lf 8486322024707362447522) (lf 9298059818845317169180) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551661581) (lf 1135020364117164096) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927759) (lf 114355115524104) (lf 7449927759) (lf 7449927759)) (node (lf 3277139) (lf 7674728343549600366652) (lf 3277139) (lf 3277139)))) (node (node (node (lf 891803995751956615) (lf 107213658423336) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 64324987297813) (lf 8265069178910537269288) (lf 64324987297813) (lf 64324987297813)) (node (lf 16376365252) (lf 14965440520) (lf 16376365252) (lf 16376365252)) (node (lf 8389615707) (lf 114354578292756) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 10939367488) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 9298122879135705120814) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304989) (lf 909835982755938374) (lf 15101304989) (lf 15101304989)) (node (lf 8657969249) (lf 93465736462372) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 6862945485923151052828) (lf 1564833) (lf 1564833)) (node (lf 40136939708425) (lf 1135007169977516086) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 990883183660941320) (lf 16040911047) (lf 16040911047)) (node (lf 3522871) (lf 936842186887659562) (lf 3522871) (lf 3522871))) (node (node (lf 10994736874783047434250) (lf 8265123215508996046876) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 963880277192048712) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242064) (lf 945832893064839180) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3178845) (lf 7674737355146901635140) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13624500363) (lf 837765199141748782) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 819750793317351470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 882782499154460684) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366077) (lf 945853783786012692) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269787) (lf 109962102145096) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 1080966172666970164) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537184) (lf 115455096979538) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3318163) (lf 101160975794212) (lf 3318163) (lf 3318163))) (node (node (lf 794657) (lf 9297942725255005323292) (lf 794657) (lf 794657)) (node (lf 1663051) (lf 963872580610555962) (lf 1663051) (lf 1663051)) (node (lf 15369576617) (lf 1098976173398310920) (lf 15369576617) (lf 15369576617)) (node (lf 3195205) (lf 7453376416366379712562) (lf 3195205) (lf 3195205))) (node (node (lf 1433647) (lf 8043564134837543878696) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 8855446071655795523656) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 7231925394598193938444) (lf 16309182643) (lf 16309182643)) (node (lf 3178861) (lf 107759388000324) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 909835983628353606) (lf 155653)) (node (lf 1071961176664260774) (lf 819747494782468136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448841) (lf 1008919572671742028) (lf 5436448841) (lf 5436448841)) (node (lf 13724936103172250681396) (lf 9002812825677532119052) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5167620109) (lf 95668450983982) (lf 5167620109) (lf 5167620109)) (node (lf 66524279136309) (lf 963865983540690990) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 76972190007308) (lf 66526963769417) (lf 66526963769417)) (node (lf 139105067245789) (lf 1098979471933243412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 981894683016511560) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 113254932676660) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 134148203995224) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211529) (lf 936852081955274788) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 927827290380206108) (lf 303139) (lf 303139)) (node (lf 99740291233316286277107722) (lf 8855337977568157040698) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664420122824) (lf 101160975794184) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3162439) (lf 7748542335944778924082) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3187075) (lf 1098989367538319434) (lf 1335435)) (node (lf 92487031301390908245950482) (lf 9150404808059149271080) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1080987069898670280) (lf 1135043453861691468) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7986667575) (lf 7748524300655548481548) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 113262784528436) (lf 13892968591) (lf 13892968591)) (node (lf 136351858475176) (lf 963865983540789294) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733373595) (lf 107758515421220) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056863) (lf 909835981346619412) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280084) (lf 131954482479180) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369543813) (lf 131948912148532) (lf 15369543813) (lf 15369543813)) (node (lf 1876163) (lf 97859890479112) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 945866977925742628) (lf 3522845) (lf 3522845))) (node (node (lf 88858040197222780681601030) (lf 981870486714056732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59929625469003) (lf 117653516156992) (lf 59929625469003) (lf 59929625469003)) (node (lf 1126030764498567338) (lf 1098986069003108360) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3359055) (lf 7748515317645549535288) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13154484357) (lf 107212853215260) (lf 13154484357) (lf 13154484357)) (node (lf 64324987412517) (lf 8265042157312772997160) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605092909203) (lf 9150593984532266614870) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872496543863466033208) (lf 1098955282677694476) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14161436819) (lf 1008913531129298998) (lf 14161436819) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 1080959575597350958) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 936852082962071612) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 134148204101652) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 1008926174237950042) (lf 270351) (lf 270351)) (node (lf 113812943986823) (lf 1135039055815114804) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852564517) (lf 108856349065224) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 9002812839971183280166) (lf 3162411) (lf 3162411))) (node (node (lf 2751782949) (lf 1116978477548535836) (lf 2751782949) (lf 2751782949)) (node (lf 44535523139655) (lf 1135024762163740736) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 120952453791752) (lf 16175194319) (lf 16175194319)) (node (lf 3539287) (lf 7674737350748855124028) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1138699) (lf 107213658619944) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 9298122875837170237480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 114355585286152) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980599003) (lf 801734195516096532) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 117660831105088) (lf 12282159251) (lf 12282159251)) (node (lf 11658900734477227950108) (lf 9150666020136072118318) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 794719) (lf 990900776048754758) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 891810587452260388) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 8264898035527627112476) (lf 1826971) (lf 1826971)) (node (lf 44535120437257) (lf 1080963973643862070) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712081639) (lf 93465736462344) (lf 16712081639) (lf 16712081639)) (node (lf 3506491) (lf 9002839868166017318962) (lf 3506491) (lf 3506491))) (node (node (lf 12550758539) (lf 9298167905236374257692) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 1135017065582264392) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679251) (lf 882782497342259212) (lf 7852679251) (lf 7852679251)) (node (lf 3375457) (lf 909834882774548548) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286739) (lf 3506545) (lf 945864779305205830) (lf 286739)) (node (lf 4362461225) (lf 92364077432872) (lf 4362461225) (lf 4362461225)) (node (lf 62128917192777) (lf 1080981565829988428) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712114419) (lf 846753701665669132) (lf 16712114419) (lf 16712114419))) (node (node (lf 85771370446980) (lf 1008901984982138926) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737953542185) (lf 1135002771930906670) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549304248956297288) (lf 6375637012) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 141304224719037) (lf 936852081955274772) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698127515) (lf 1117002671837872200) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 131948912050228) (lf 1614019) (lf 1614019)) (node (lf 1153045214564843680) (lf 801717702841434120) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326221) (lf 891820483057057828) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 1080949679992504348) (lf 1368227) (lf 1368227)) (node (lf 129207314768011) (lf 1135009369000869946) (lf 129207314768011) (lf 129207314768011)) (node (lf 1117024664419893416) (lf 909830483788398600) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3293511) (lf 8117504239017405317170) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 3441021) (lf 990906274479308880) (lf 1089541)) (node (lf 837769598262853778) (lf 8855274917277769089064) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12470512453668972421186) (lf 8265123242996786741326) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130743) (lf 7748542315054057996300) (lf 16712130743) (lf 16712130743))) (node (node (lf 270345) (lf 131948912074804) (lf 270345) (lf 270345)) (node (lf 67623924883483) (lf 1116988373153087534) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224371956933029675162) (lf 120952655151140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 936859778536783892) (lf 974959) (lf 974959))) (node (node (lf 121506572230797) (lf 981897979403911246) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630151028807) (lf 1008919572671742004) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892547) (lf 108856348934152) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 945870276460675108) (lf 3490079) (lf 3490079))) (node (node (lf 96218610196615) (lf 1134992876326354972) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162629) (lf 136347495530560) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429734148749317144652) (lf 990900775847247880) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3490127) (lf 891813887195267128) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4765048839) (lf 963877533110681628) (lf 4765048839) (lf 4765048839)) (node (lf 64325524332597) (lf 963862685006004264) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443400389) (lf 9298167939321234718810) (lf 16443400389) (lf 16443400389)) (node (lf 16712130745) (lf 93461307228180) (lf 16712130745) (lf 16712130745))) (node (node (lf 1243022086335799314) (lf 102265520652346) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 9224227823600260169882) (lf 8265069182209072152622) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 909834883244310596) (lf 15101305051) (lf 15101305051)) (node (lf 8658067577) (lf 936839987327189028) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 1080987068958376032) (lf 778267) (lf 778267)) (node (lf 7896134315035445444742) (lf 100060658925622) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547845) (lf 120952453365768) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 7674728331454972461094) (lf 3244337) (lf 3244337))) (node (node (lf 3825541157) (lf 8265069172313467502620) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929432590) (lf 1080987063388209216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 76968230027276) (lf 16040911055) (lf 16040911055)) (node (lf 3293529) (lf 9002920938456868274236) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9597722763) (lf 1008913530189774888) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669491) (lf 9298140890235679752232) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038389123694614) (lf 120952655151112) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846250203) (lf 1098971775351734292) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 123158389325888) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 1080963973643681844) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 990902975072010314) (lf 1843423) (lf 1843423)) (node (lf 1157563659344281824) (lf 97862440861732) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1564815) (lf 783712100559470620) (lf 1564815) (lf 1564815)) (node (lf 12101460473106039095304) (lf 8265105215404137693238) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16711999657) (lf 891810587452260360) (lf 16711999657) (lf 16711999657)) (node (lf 3375425) (lf 9002857882564526833714) (lf 3375425) (lf 3375425))) (node (node (lf 8633913991695749628042) (lf 6715398561528040243240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523156041) (lf 8855365006862502707272) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846332147) (lf 945832893064970252) (lf 16846332147) (lf 16846332147)) (node (lf 3490145) (lf 936856480538820676) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 936859779073704010) (lf 1204357)) (node (lf 925743) (lf 1008898681950601256) (lf 925743) (lf 925743)) (node (lf 101553901350691461298487368) (lf 1080983764853276748) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16980549861) (lf 7674728317161321299980) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723147) (lf 1135002774548742190) (lf 5301723147) (lf 5301723147)) (node (lf 11511056563710617616424) (lf 9150404811357684154414) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 51133398212635) (lf 108858027065364) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975676) (lf 1098981670956531732) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698111115) (lf 117653516156963) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 927851479636181044) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 936825693675814920) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 107758045659172) (lf 3277077) (lf 3277077))) (node (node (lf 10773348927599102173218) (lf 7379535384781250838556) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1053962173196812426) (lf 927851479636181056) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 990895278289027080) (lf 7315742795) (lf 7315742795)) (node (lf 3457353) (lf 990889780731117618) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 8929061901273685835922) (lf 927833887450071080) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020456222074355730) (lf 9150593980134220103758) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 9002920912068589207564) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 136347495456820) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 7896107279136445759534) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817037) (lf 91266713640998) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105591) (lf 114355115524116) (lf 2105591) (lf 2105591))) (node (node (lf 121508719763613) (lf 1080977173353726030) (lf 121508719763613) (lf 121508719763613)) (node (lf 56630687883271) (lf 1008923970718318644) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990851) (lf 7247921160) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 1098992666072973348) (lf 3227941) (lf 3227941))) (node (node (lf 100617059360903) (lf 8043681221830785957916) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162573) (lf 1008919572671742016) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 111057922768904) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 936849884811231288) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 1116999920441557020) (lf 11208417415) (lf 11208417415)) (node (lf 33538661720085) (lf 1116985074618302504) (lf 33538661720085) (lf 33538661720085)) (node (lf 16376365266) (lf 76972189384712) (lf 16376365266) (lf 16376365266)) (node (lf 1153058410315284664) (lf 107756703219732) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 1080971125435793466) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 8265105211006091182126) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853149) (lf 990899676537126980) (lf 14832853149) (lf 14832853149)) (node (lf 8658034801) (lf 891806189405683748) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 1135039060579942512) (lf 1319067) (lf 1319067)) (node (lf 1646665) (lf 1008906378532094006) (lf 1646665) (lf 1646665)) (node (lf 2023655) (lf 882796790993436680) (lf 2023655) (lf 2023655)) (node (lf 3408183) (lf 9002812842170206535722) (lf 3408183) (lf 3408183))) (node (node (lf 12349415590) (lf 8265105201110486532124) (lf 12349415590) (lf 12349415590)) (node (lf 131405666967751) (lf 1135039055815114816) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 891789696731086860) (lf 1974385) (lf 1974385)) (node (lf 3473755) (lf 9002947960054632546364) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13624270987) (lf 95668450787374) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 9150666016837537234984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 134155384815624) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 891810587452260372) (lf 2072701) (lf 2072701))) (node (node (lf 1507478) (lf 136352529055808) (lf 1507478) (lf 1507478)) (node (lf 516151) (lf 102259682132020) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 990906273606893648) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 846777889042399268) (lf 3260675) (lf 3260675))) (node (node (lf 4362346525) (lf 8264925057125391384604) (lf 4362346525) (lf 4362346525)) (node (lf 14027399367) (lf 900822184887844922) (lf 14027399367) (lf 14027399367)) (node (lf 16175112361) (lf 97862440861704) (lf 16175112361) (lf 16175112361)) (node (lf 3522881) (lf 882803389405626418) (lf 3522881) (lf 3522881))) (node (node (lf 1392780) (lf 783718699239850024) (lf 1392780) (lf 1392780)) (node (lf 53331750412361) (lf 8265123239698251857992) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 1098955282677268492) (lf 16577880243) (lf 16577880243)) (node (lf 3228003) (lf 945863679793578052) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 945866979670638666) (lf 1204359)) (node (lf 925761) (lf 819747495453573160) (lf 925761) (lf 925761)) (node (lf 132506252353737) (lf 1117015860944044108) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147479) (lf 882782500026875916) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 4496818228) (lf 11745222795) (lf 11745222795)) (node (lf 12416639145) (lf 8855274920576303972398) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 6376062996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609204125884) (lf 945863679390810132) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 18143888187405) (lf 119859854393420) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940559313576148996) (lf 1080973869248479284) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 106994141370981130044981282) (lf 1098955282677071880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 909835981346619428) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 9297996768450533867548) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1080973869248479296) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943787) (lf 909834881834975240) (lf 16040943787) (lf 16040943787)) (node (lf 3260747) (lf 1098976173398786098) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 33538661834789) (lf 1080956277062369320) (lf 33538661834789) (lf 33538661834789)) (node (lf 16309248211) (lf 8855419057754612645974) (lf 16309248211) (lf 16309248211)) (node (lf 66528305946681) (lf 936825695555420172) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013723795) (lf 900819991971561526) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393259) (lf 9150485876150976970798) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398229021) (lf 936846585403932722) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056431) (lf 120952453791764) (lf 2056431) (lf 2056431))) (node (node (lf 990895282853224602) (lf 1080981569252753494) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 98531217821732469624815622) (lf 1117012562409111604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 97859890610184) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 120953527566372) (lf 3162407) (lf 3162407))) (node (node (lf 8486285992611741450374) (lf 927827290380402716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625468941) (lf 981902372551442496) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449927727) (lf 990906273405468680) (lf 7449927727) (lf 7449927727)) (node (lf 3293523) (lf 7748515319844572790844) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4899020807) (lf 878301994170105896) (lf 4899020807) (lf 4899020807)) (node (lf 1499191) (lf 8855364989270316662824) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 6375637000) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 115454224138260) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237139) (lf 13086851136) (lf 1237139) (lf 1237139)) (node (lf 35738221977629) (lf 8265123225404600696878) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218653) (lf 936857580520210502) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969217) (lf 1098971775351734308) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 756690503600504860) (lf 1826977) (lf 1826977)) (node (lf 48933703852103) (lf 900819986133090358) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 1098969576328445960) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 9002947950159027896362) (lf 3277113) (lf 3277113))) (node (node (lf 10994736881380117200906) (lf 9150566931048665137180) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 981894675969966152) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194321) (lf 76973061865484) (lf 16175194321) (lf 16175194321)) (node (lf 3277149) (lf 891820484265033796) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1155085) (lf 95668450885678) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 95661807009838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 891789698409218060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 97862440861716) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378259) (lf 109964249628744) (lf 1946378259) (lf 1946378259)) (node (lf 1564847) (lf 1116994970222805044) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095471648) (lf 990907373118521426) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 1098979471933243428) (lf 3326211) (lf 3326211))) (node (node (lf 6510092321) (lf 837755296490618908) (lf 6510092321) (lf 6510092321)) (node (lf 50033081294923) (lf 1008908577555349562) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081609) (lf 846777889042399240) (lf 16712081609) (lf 16712081609)) (node (lf 3227973) (lf 7674737345251296985138) (lf 3227973) (lf 3227973))) (node (node (lf 3154468903) (lf 8264925063722461151272) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 9150666034429723279432) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 7305712370893166362636) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3195245) (lf 1098986069003272260) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 90119) (lf 3441009) (lf 936857580050448454) (lf 90119)) (node (lf 1071961176664260750) (lf 837761893560385576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192781) (lf 1080977167783411788) (lf 62128917192781) (lf 62128917192781)) (node (lf 13724918087124272316468) (lf 7305739392490930634764) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9887797112474035109892) (lf 107214061273134) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737953558569) (lf 1008901980485484590) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691900407449987498056) (lf 990868890211549196) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139105067245757) (lf 882808885621522452) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361555) (lf 1008916278633300040) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 117653516058676) (lf 581699) (lf 581699)) (node (lf 1013431976714698912) (lf 120953527591004) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 103359999082532) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 963856087936040988) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 1008908577555447866) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664420122792) (lf 1098979471933243400) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3211591) (lf 8117477217419641045042) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 3219847) (lf 990906273405534288) (lf 1597579)) (node (lf 92487031319405306755432466) (lf 837761893963087912) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131956429430984) (lf 8043744299713359953998) (lf 131956429430984) (lf 131956429430984)) (node (lf 16712130803) (lf 891789697939456012) (lf 16712130803) (lf 16712130803))) (node (node (lf 106505) (lf 117660831105076) (lf 106505) (lf 106505)) (node (lf 1531963) (lf 981880382318706734) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 111057050353700) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 936857579513495572) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 136352529055820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026930679425286276) (lf 136347495530548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876131) (lf 101158828015624) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 111056580591652) (lf 3359007) (lf 3359007))) (node (node (lf 88859811084653856798556166) (lf 1008892084880932892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 119852807848000) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792478797) (lf 909835981346619400) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408207) (lf 882806687940509752) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1105927) (lf 900827138327379996) (lf 1105927) (lf 1105927)) (node (lf 64324987412501) (lf 8855337967672552390696) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929206034056095482002) (lf 9298167937122211463254) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259286072) (lf 990868891083964428) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 945853788618670227) (lf 1080963977066709046) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9224227824150620029098) (lf 1116988373153185838) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718491165) (lf 1004417078730031164) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 846767993437601828) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 1008926176385433690) (lf 778273) (lf 778273)) (node (lf 127008023060679) (lf 1135043453861691444) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 111055640756232) (lf 6778560549) (lf 6778560549)) (node (lf 3244331) (lf 7231970444888118886438) (lf 3244331) (lf 3244331))) (node (node (lf 22542605918217) (lf 1134992876326453276) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465414) (lf 1008926169741606976) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194287) (lf 7248478216) (lf 16175194287) (lf 16175194287)) (node (lf 3178841) (lf 891816086218522684) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2885787659) (lf 927848736896958504) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407757334) (lf 8265123222106065813544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 115455096930312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980598971) (lf 891806189405683732) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 119857706909760) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 9298239972726016966702) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 108858899685446) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 909824986230177828) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237135) (lf 8855193845887406506012) (lf 1237135) (lf 1237135)) (node (lf 48933166948361) (lf 1116992771199696950) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175128777) (lf 1098971775351734280) (lf 16175128777) (lf 16175128777)) (node (lf 3522875) (lf 7231970451485188653106) (lf 3522875) (lf 3522875))) (node (node (lf 15772115115) (lf 9150666010240467468316) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125265038) (lf 7896134315027861192776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 891789696731217932) (lf 7852679219) (lf 7852679219)) (node (lf 3408225) (lf 8117477227315245695044) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178869) (lf 990900775847395398) (lf 77978150488493595035746308)) (node (lf 385065) (lf 927833887449972776) (lf 385065) (lf 385065)) (node (lf 6510223433) (lf 1117010363385823308) (lf 6510223433) (lf 6510223433)) (node (lf 16980549875) (lf 9002857861673805905932) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 1080959579020197934) (lf 1171471) (lf 1171471)) (node (lf 66524816023605) (lf 819750793988456494) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 93464864047124) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 945859281344233492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627475) (lf 1135017070347386952) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 136347495432244) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 882782497342062600) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 909834881834975268) (lf 3375377) (lf 3375377))) (node (node (lf 1400995) (lf 1116978477548339228) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 8043744288718243676218) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664285675688) (lf 936852081955274760) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3342663) (lf 9002947954557074407474) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 3473789) (lf 9003002014245277368400) (lf 872488965)) (node (lf 1089973376620322978) (lf 9150422822457658785832) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12470404365078690807826) (lf 8855419053356566134862) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880279) (lf 909804096448970764) (lf 16577880279) (lf 16577880279))) (node (node (lf 663561) (lf 131954482479156) (lf 663561) (lf 663561)) (node (lf 94902964506261946789871642) (lf 1135002771931004974) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029609626) (lf 7248535588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 945866977925742612) (lf 974943) (lf 974943))) (node (node (lf 121508719730843) (lf 1008919577168183374) (lf 121508719730843) (lf 121508719730843)) (node (lf 43435608825863) (lf 1080977167783411764) (lf 43435608825863) (lf 43435608825863)) (node (lf 1892515) (lf 111055640625160) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 114355115524132) (lf 3522847) (lf 3522847))) (node (node (lf 127005338443943) (lf 900805692481929244) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 138546787221568) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788193594314408012) (lf 108858899480584) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3539279) (lf 7748542339243313807416) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79187223900077411688054791) (lf 981891931620196380) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 31339638464533) (lf 981877083783921704) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482309) (lf 9150666044325327929434) (lf 16443482309) (lf 16443482309)) (node (lf 17249018101) (lf 97859890610196) (lf 17249018101) (lf 17249018101))) (node (node (lf 1243022085866012676) (lf 107214866481210) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1548349) (lf 8855364992568851546158) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 936856481008582724) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067569) (lf 91265370996772) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 1117015865977405536) (lf 188431) (lf 188431)) (node (lf 8486430125394151096454) (lf 927841584031465526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 7248052232) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 882796792335859750) (lf 3162419) (lf 3162419))) (node (node (lf 2751766537) (lf 8855364982673246896156) (lf 2751766537) (lf 2751766537)) (node (lf 114912858300615) (lf 1117015860944044096) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 801717702841499660) (lf 16040911023) (lf 16040911023)) (node (lf 3342681) (lf 936852082492309564) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11476770955) (lf 1080956280485314600) (lf 11476770955) (lf 11476770955)) (node (lf 101717107859607) (lf 8855446054063609479208) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 7248535560) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 828760191729549332) (lf 16846250171) (lf 16846250171))) (node (node (lf 12349341846) (lf 131952334995520) (lf 12349341846) (lf 12349341846)) (node (lf 138551150198940) (lf 1116992771199516724) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827035) (lf 111057922941002) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 990889780730806308) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627507527822) (lf 783712101364776988) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12101460473106039078920) (lf 8855401025763917086774) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15503794345) (lf 909824986230177800) (lf 15503794345) (lf 15503794345)) (node (lf 3408193) (lf 7305793456577180106802) (lf 3408193) (lf 3408193))) (node (node (lf 12684976269) (lf 6862972514117985091624) (lf 12684976269) (lf 12684976269)) (node (lf 53331750412365) (lf 8043744296414825070664) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662547) (lf 76971719819276) (lf 16443662547) (lf 16443662547)) (node (lf 3514795) (lf 8117504248913009967172) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 8117504252211544850506) (lf 1335429)) (node (lf 532521) (lf 1080956277062271016) (lf 532521) (lf 532521)) (node (lf 123709085573321) (lf 1117012562409111628) (lf 123709085573321) (lf 123709085573321)) (node (lf 1135043461982863588) (lf 7748515293456293724172) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154239495) (lf 107214597963828) (lf 3154239495) (lf 3154239495)) (node (lf 94300641436780481776877608) (lf 9297978763947629002798) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 104576584825608357357961290) (lf 111057050353684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513900345000124) (lf 891820483057057812) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698373275) (lf 117658683621452) (lf 14698373275) (lf 14698373275)) (node (lf 11953940561512800755778) (lf 963880277192015924) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 942183) (lf 76971719622664) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 990899676335603748) (lf 3293461) (lf 3293461))) (node (node (lf 10773348921001831055364) (lf 837755297698627612) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 963880277192015936) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 103361341259784) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 1098976173398622258) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579237) (lf 963862685005905960) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698602707) (lf 9298167932724164952142) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 7748569336651822268428) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 136352529055796) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648939) (lf 8043681231726390607918) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057755) (lf 882798991828877354) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 990906273405468692) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730829) (lf 981902379597906006) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217821735768226848834) (lf 1135024762163740724) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990819) (lf 134148203380744) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 120952453791780) (lf 3260709) (lf 3260709))) (node (node (lf 127005875364007) (lf 8265042150715703230492) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625468997) (lf 1080977167783411776) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211023) (lf 1098989367538040840) (lf 7584211023) (lf 7584211023)) (node (lf 3195219) (lf 101162318233656) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355901063) (lf 783718705078321192) (lf 13355901063) (lf 13355901063)) (node (lf 64325524299813) (lf 1134999473396219944) (lf 64325524299813) (lf 64325524299813)) (node (lf 16376283332) (lf 4228022280) (lf 16376283332) (lf 16376283332)) (node (lf 2056315) (lf 108856349065236) (lf 2056315) (lf 2056315))) (node (node (lf 3691175943) (lf 109962102112320) (lf 3691175943) (lf 3691175943)) (node (lf 33539064504349) (lf 8855401021365870575662) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766813) (lf 107759388057668) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 936842186350477348) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 6420223628153316507676) (lf 1319063) (lf 1319063)) (node (lf 44535120453701) (lf 1080963973643763766) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892551) (lf 936839987327189000) (lf 1892551) (lf 1892551)) (node (lf 3424567) (lf 7305739408983605051434) (lf 3424567) (lf 3424567))) (node (node (lf 1400875) (lf 8855401011470265925660) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 1135043453861691456) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211053) (lf 909804095509004300) (lf 7584211053) (lf 7584211053)) (node (lf 3490139) (lf 1098981670956761148) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11476885643) (lf 107214061076526) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925158) (lf 9298239969427482083368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 76972189450252) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727732019261) (lf 909824986230177812) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12349341846) (lf 138549404860480) (lf 12349341846) (lf 12349341846)) (node (lf 516143) (lf 963872580610506804) (lf 516143) (lf 516143)) (node (lf 106390194929471084095537232) (lf 114356457824336) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3285391) (lf 936849882931986468) (lf 3285391) (lf 3285391))) (node (node (lf 6509830173) (lf 8855220867485170778140) (lf 6509830173) (lf 6509830173)) (node (lf 14027399365) (lf 102259682181178) (lf 14027399365) (lf 14027399365)) (node (lf 16711983305) (lf 990889780730806280) (lf 16711983305) (lf 16711983305)) (node (lf 3547567) (lf 882803390747803698) (lf 3547567) (lf 3547567))) (node (node (lf 12617859212) (lf 7600842277067709333544) (lf 12617859212) (lf 12617859212)) (node (lf 62127843434569) (lf 8855419050058031251528) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315731) (lf 747674509863337996) (lf 16846315731) (lf 16846315731)) (node (lf 3260771) (lf 945863681135755332) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 990902974870650954) (lf 1335431)) (node (lf 1369155863667130408) (lf 819747496258879528) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 123159329751240) (lf 1135030259721961548) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147447) (lf 9002893890470824935436) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 13086752820) (lf 13892706443) (lf 13892706443)) (node (lf 136901614297257) (lf 900815587818078254) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439179) (lf 120952655151124) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056891) (lf 107758045659156) (lf 1056891) (lf 1056891))) (node (node (lf 33537050976269) (lf 123156241842252) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512599404548) (lf 1117002666804314164) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892581) (lf 2416082952) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 936857579513495588) (lf 3440925) (lf 3440925))) (node (node (lf 30239724216359) (lf 900805692213428252) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688581) (lf 1117002666804314176) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250187) (lf 936856480001851400) (lf 16846250187) (lf 16846250187)) (node (lf 3293515) (lf 9002857885863061717048) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 33538661834773) (lf 1116985074618204200) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698569875) (lf 9150566962934502342742) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259515480) (lf 9002947933666353479692) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14161207443) (lf 107214598144054) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 9298059828740921819182) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 1098976173398417458) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 134148203937812) (lf 2056383) (lf 2056383))) (node (node (lf 990895282651873420) (lf 1080981571400237142) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217821735768159698950) (lf 1080987063388209204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 101158828146696) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 1098999263142838308) (lf 3227943) (lf 3227943))) (node (node (lf 8486322021408760414342) (lf 981870486714155036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947084) (lf 1008923970718318656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449731119) (lf 114356457701384) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 882808886963765308) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4899020805) (lf 92369916002344) (lf 4899020805) (lf 4899020805)) (node (lf 31339772796967) (lf 9150512894450206359592) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 107758515421192) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 5905874964) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237127) (lf 113260637044800) (lf 1237127) (lf 1237127)) (node (lf 68723839311925) (lf 8855419035764380090414) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980353181) (lf 945864779774967878) (lf 16980353181) (lf 16980353181)) (node (lf 8657838145) (lf 828760191729549348) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 756690504405811228) (lf 1269911) (lf 1269911)) (node (lf 44535120453641) (lf 8855337975369133785142) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 891806189405683720) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 7231952437086679138354) (lf 3359035) (lf 3359035))) (node (node (lf 12550791339) (lf 9298140883638609985564) (lf 12550791339) (lf 12550791339)) (node (lf 131405532717199) (lf 1008916274136842312) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248952529) (lf 1098955282677137420) (lf 17248952529) (lf 17248952529)) (node (lf 3293533) (lf 891820485607211076) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1946263563) (lf 107214061174830) (lf 1946263563) (lf 1946263563)) (node (lf 1515577) (lf 900815587817979950) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 909804096918732812) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852675792889672658288700) (lf 97863783038996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378251) (lf 927851485340483656) (lf 1946378251) (lf 1946378251)) (node (lf 4362575929) (lf 1135009369000722484) (lf 4362575929) (lf 4362575929)) (node (lf 106390194929471083827036192) (lf 115455969452114) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3350935) (lf 882808885621522468) (lf 3350935) (lf 3350935))) (node (node (lf 1319069) (lf 85766202359836) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385855918146) (lf 1080966172667019322) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712081577) (lf 882806686598234120) (lf 16712081577) (lf 16712081577)) (node (lf 3260741) (lf 891810588660383794) (lf 3260741) (lf 3260741))) (node (node (lf 96218744414351) (lf 8855220874082240544808) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965263) (lf 9298239987019668127816) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 7748434228663000907788) (lf 2007157) (lf 2007157)) (node (lf 3244397) (lf 990899677409542212) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 8117504250012521594950) (lf 155655)) (node (lf 1071961176664227982) (lf 92363272126504) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223437) (lf 981902372551442508) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781798452) (lf 7748461250260765179916) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537246859) (lf 963877534318641198) (lf 10537246859) (lf 10537246859)) (node (lf 66524816023607) (lf 1080959575597154350) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549291054346977352) (lf 76973062479884) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139105067049149) (lf 891816085010481172) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537361547) (lf 1008916280780783688) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 119852807749684) (lf 614467) (lf 614467)) (node (lf 1153045214564941984) (lf 76967156219912) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 103361341259812) (lf 3326217) (lf 3326217))) (node (node (lf 352291) (lf 981870486713958428) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 1080966172667117626) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080990369708572840) (lf 882808885621522440) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3227975) (lf 9002920932959310135346) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 3391869) (lf 114356457766992) (lf 1597587)) (node (lf 102816619585683) (lf 837761894768394280) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 8265105228598277226574) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 891789699281633292) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435924489) (lf 123158389325876) (lf 5435924489) (lf 5435924489)) (node (lf 33539064487979) (lf 1008901980485582894) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 114355585286180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 108857557303316) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736230924) (lf 138551552344140) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 138546787221556) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 103358119706632) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 990902974870536228) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120682653817520134) (lf 1080949679992602652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710733) (lf 123151745384512) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 936857579513495560) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440975) (lf 7453376419664914595896) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2617319431) (lf 107212853313564) (lf 2617319431) (lf 2617319431)) (node (lf 33538930286629) (lf 9298059825442386935848) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832787653) (lf 8855446081551400173658) (lf 14832787653) (lf 14832787653)) (node (lf 13872528070710125068344) (lf 1098955282677858316) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10182836931262867980292) (lf 1080971125167358006) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150620029082) (lf 1135002771931103278) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861196) (lf 990895278490615868) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9445859000902036996286) (lf 882796790993436708) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 1080983768276009050) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 837769590544482358) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007269) (lf 114354578292744) (lf 2007269) (lf 2007269)) (node (lf 3309867) (lf 846767996659007526) (lf 3309867) (lf 3309867))) (node (node (lf 2751782921) (lf 7896134290838605381660) (lf 2751782921) (lf 2751782921)) (node (lf 100948774286038799349235726) (lf 1080983764853276736) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 134148203937800) (lf 16040943823) (lf 16040943823)) (node (lf 3211609) (lf 7674755365147364638780) (lf 3211609) (lf 3211609)))) (node (node (node (lf 5033271307) (lf 963877533915988008) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957927) (lf 8855419032465845207080) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 5906096136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 936842186350477332) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 119859854393408) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 9298276001523035996206) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 945866978798223434) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 936846584397053988) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564823) (lf 9150341751067296202780) (lf 1564823) (lf 1564823)) (node (lf 48933703852041) (lf 1135007169977614390) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175128745) (lf 846774590507466760) (lf 16175128745) (lf 16175128745)) (node (lf 3178813) (lf 7674692309255023198258) (lf 3178813) (lf 3178813))) (node (node (lf 15771984011) (lf 9298239962830412316700) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092016033906830) (lf 8043708267617806041160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 909804095509135372) (lf 7718199347) (lf 7718199347)) (node (lf 3440993) (lf 909834884116725828) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 108858899628102) (lf 1106053)) (node (lf 532527) (lf 963862685005807656) (lf 532527) (lf 532527)) (node (lf 7583965257) (lf 1135024762163740748) (lf 7583965257) (lf 7583965257)) (node (lf 16980582645) (lf 7305793435686459179020) (lf 16980582645) (lf 16980582645))) (node (node (lf 385039) (lf 1080971124630487086) (lf 385039) (lf 385039)) (node (lf 66524279119913) (lf 7379517380278345973806) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398278219) (lf 97862910623764) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 103359999082516) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698111123) (lf 113260637044812) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 138546787123252) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 891789696731021320) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 936856480001851428) (lf 3457297) (lf 3457297))) (node (node (lf 1466531) (lf 1134992876326256668) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 8855419042361449857082) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925227) (lf 945859281344233480) (lf 1925227) (lf 1925227)) (node (lf 3408201) (lf 8117513246216660074546) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1098992666073202768) (lf 1409359877)) (node (lf 1089971177395601554) (lf 900812289283194920) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12470512451469747699730) (lf 9298140911126400680014) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880247) (lf 8117477196528920117260) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389081661311385608) (lf 136347495333923) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 94905178124558541550665770) (lf 900815588086579246) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 134148203995172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 111057922768916) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914654638221) (lf 1008919579315667022) (lf 103914654638221) (lf 103914654638221)) (node (lf 56630687899719) (lf 1117005965339246644) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990891) (lf 114354578161672) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 990906273405468708) (lf 3178789) (lf 3178789))) (node (node (lf 100616656707719) (lf 7600959364060951412764) (lf 100616656707719) (lf 100616656707719)) (node (lf 59929625501773) (lf 963883575726948416) (lf 59929625501773) (lf 59929625501773)) (node (lf 13429788191944845590604) (lf 1098987168514752520) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3178833) (lf 909828285704781880) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208351879) (lf 1008892084880695324) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 1008898681950797864) (lf 64325255864357) (lf 64325255864357)) (node (lf 134155184259268) (lf 9150666047623862812768) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712114361) (lf 101158828146708) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182836931262867980292) (lf 900827140340645946) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738222026805) (lf 9150512897748741242926) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890977949) (lf 945863680263340100) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067553) (lf 990883183660941348) (lf 8658067553) (lf 8658067553))) (node (node (lf 778263) (lf 1135030264486920288) (lf 778263) (lf 778263)) (node (lf 8486466154191170060422) (lf 963870381587300406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 134148203511816) (lf 6912794663) (lf 6912794663)) (node (lf 3326259) (lf 891803991590617126) (lf 3326259) (lf 3326259))) (node (node (lf 3825541129) (lf 9298086840443081441308) (lf 3825541129) (lf 3825541129)) (node (lf 131405666967755) (lf 1135030259721961536) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040714415) (lf 846753699786293260) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 8117504244514963456060) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13624254603) (lf 1080971124227833896) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669479) (lf 9150593959243499175976) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 134153237331976) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 846774590507466772) (lf 16846119099) (lf 16846119099))) (node (node (lf 1310870) (lf 131954482479168) (lf 1310870) (lf 1310870)) (node (lf 532543) (lf 102258876825652) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 945870277333106768) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 97863783039012) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 7379481341585722294300) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 8265123229802647207990) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712081637) (lf 936846584397053960) (lf 16712081637) (lf 16712081637)) (node (lf 3440961) (lf 7674728338052042227762) (lf 3440961) (lf 3440961))) (node (node (lf 12617859212) (lf 783718698434543656) (lf 12617859212) (lf 12617859212)) (node (lf 62127843434573) (lf 8265105225299742343240) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662515) (lf 990868890009763852) (lf 16443662515) (lf 16443662515)) (node (lf 3539297) (lf 936856481880997956) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 936859780415881290) (lf 1597573)) (node (lf 7583834153) (lf 1116985074618105896) (lf 7583834153) (lf 7583834153)) (node (lf 132505178595529) (lf 1135026961187029068) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023543) (lf 882782498684698636) (lf 2023543) (lf 2023543))) (node (node (lf 5301723143) (lf 4295393315) (lf 5301723143) (lf 5301723143)) (node (lf 11511308769138242404392) (lf 837765192497971246) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 104575551798932480008470554) (lf 114355585286164) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606779068) (lf 909834881834975252) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8043618171440365453450) (lf 117660831105100) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953832472922519257092) (lf 981894675969933364) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 942187) (lf 990868890009567240) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 107759387836452) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414891845003001860) (lf 8264979100320919928860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388921925) (lf 981894675969933376) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 1098981670956531720) (lf 7181262891) (lf 7181262891)) (node (lf 3195211) (lf 990889781804892210) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 31339638579221) (lf 981877083783823400) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309215443) (lf 9150666037728258162766) (lf 16309215443) (lf 16309215443)) (node (lf 9150697582724241866934) (lf 936825694213242892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570256915) (lf 100066497396790) (lf 5570256915) (lf 5570256915)) (node (lf 138001394393267) (lf 8265042160611307880494) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 936842187357421610) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 114356457701396) (lf 2105535) (lf 2105535))) (node (node (lf 846764701413228684) (lf 1008923975214694486) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 98530627489893313900199942) (lf 1008926169741606964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8929278100447367282850) (lf 91262015537160) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 7248478244) (lf 3309861) (lf 3309861))) (node (node (lf 6715398561535624495238) (lf 8855337961075482624028) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132458639373) (lf 1117005965339246656) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 945870276460675080) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 7305793462074738245692) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13356032135) (lf 878297596123529256) (lf 13356032135) (lf 13356032135)) (node (lf 64325524299797) (lf 8043708250025619996712) (lf 64325524299797) (lf 64325524299797)) (node (lf 134155184259268) (lf 6375505928) (lf 134155184259268) (lf 134155184259268)) (node (lf 8389615731) (lf 111055640756244) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838659591) (lf 109964249595968) (lf 5838659591) (lf 5838659591)) (node (lf 68723570860085) (lf 9150548926545760272430) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980386013) (lf 1098986069003329604) (lf 16980386013) (lf 16980386013)) (node (lf 8658034753) (lf 945849385739436068) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 756690502795198492) (lf 1319055) (lf 1319055)) (node (lf 48933166964805) (lf 1116992771199598646) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892519) (lf 91265370996744) (lf 1892519) (lf 1892519)) (node (lf 3506487) (lf 7748461266753439596586) (lf 3506487) (lf 3506487))) (node (node (lf 10994520702000933650442) (lf 9298122869240100470812) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405666967695) (lf 927851479636213832) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194641) (lf 936825693675880460) (lf 7584194641) (lf 7584194641)) (node (lf 3539291) (lf 7453376426261984362564) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13624369291) (lf 819750800632234030) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925142) (lf 9298275998224501112872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 76972189581324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366109) (lf 936846584397053972) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1507488) (lf 138551552344128) (lf 1507488) (lf 1507488)) (node (lf 1564859) (lf 1008908577555300404) (lf 1564859) (lf 1564859)) (node (lf 106389051217826615441096736) (lf 1098992666073096272) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293443) (lf 945857082320945188) (lf 3293443) (lf 3293443))) (node (node (lf 532513) (lf 9150368772665060474908) (lf 532513) (lf 532513)) (node (lf 114362699792580) (lf 927843783054721082) (lf 114362699792580) (lf 114362699792580)) (node (lf 16711983273) (lf 97863783038984) (lf 16711983273) (lf 16711983273)) (node (lf 3178821) (lf 9002893911361545863218) (lf 3178821) (lf 3178821))) (node (node (lf 1540236) (lf 7895990182247599030312) (lf 1540236) (lf 1540236)) (node (lf 5436465225) (lf 9150566955237920948296) (lf 5436465225) (lf 5436465225)) (node (lf 16846315699) (lf 6936777489418304241676) (lf 16846315699) (lf 16846315699)) (node (lf 3342691) (lf 990899676335767620) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 111057922883658) (lf 1597575)) (node (lf 1466419) (lf 8264961092519480180776) (lf 1466419) (lf 1466419)) (node (lf 131955422773448) (lf 1117024657037197388) (lf 131955422773448) (lf 131955422773448)) (node (lf 7986798679) (lf 7453376395475658784780) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745222791) (lf 109964249595956) (lf 11745222791) (lf 11745222791)) (node (lf 16711622839) (lf 95662612414510) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 7248535572) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 107759387836436) (lf 1056887) (lf 1056887))) (node (node (lf 51129237020685) (lf 123158389325900) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369576645) (lf 1135017065582231604) (lf 15369576645) (lf 15369576645)) (node (lf 1925349) (lf 91262015406088) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 108857557303332) (lf 3473693) (lf 3473693))) (node (node (lf 56627600613383) (lf 85767007764508) (lf 56627600613383) (lf 56627600613383)) (node (lf 59928551710789) (lf 1135017065582231616) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 107758045659144) (lf 16846250155) (lf 16846250155)) (node (lf 3391821) (lf 7305793459875714990136) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 64325524299827) (lf 1134999473396121640) (lf 64325524299827) (lf 64325524299827)) (node (lf 16309182611) (lf 9298140915524447191126) (lf 16309182611) (lf 16309182611)) (node (lf 13872528070710259515448) (lf 945832894810177548) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013756563) (lf 963877534855512118) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109979) (lf 927837185985052718) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057741) (lf 1098976173398679602) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023663) (lf 120953527566356) (lf 2023663) (lf 2023663))) (node (node (lf 990895282853224588) (lf 1117010368419266646) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 118211393167559) (lf 1117015860944044084) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693605) (lf 103358119837704) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 134148204101668) (lf 3309863) (lf 3309863))) (node (node (lf 8486322024707295297670) (lf 1008892084881031196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114897932) (lf 1080981565829988416) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194347) (lf 1098992666072973320) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 882808888305942588) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4899282953) (lf 107213658521640) (lf 4899282953) (lf 4899282953)) (node (lf 31339772796951) (lf 8265105207707556298792) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254355) (lf 108858027065352) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980599027) (lf 7248052244) (lf 16980599027) (lf 16980599027))) (node (node (lf 1499287) (lf 113262784528448) (lf 1499287) (lf 1499287)) (node (lf 68723839311901) (lf 8855446057362144362542) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520860) (lf 108858027212870) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050873) (lf 846774590507466788) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 7895963154052764991516) (lf 1269903) (lf 1269903)) (node (lf 48933166964745) (lf 9150485880549023481910) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 909820588183601160) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 7305739413381651562546) (lf 3391803) (lf 3391803))) (node (node (lf 11745452171) (lf 8855446047466539712540) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297862) (lf 1080973869248512072) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541456) (lf 801717702841630732) (lf 140753663541456) (lf 140753663541456)) (node (lf 3342685) (lf 7674755369545411149892) (lf 3342685) (lf 3342685)))) (node (node (node (lf 5167489035) (lf 900815593925050414) (lf 5167489035) (lf 5167489035)) (node (lf 35737953558581) (lf 95662612316206) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769431) (lf 936825694683004940) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672121417788) (lf 1098976173398310932) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 927851487487967304) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 109955995140148) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345474257) (lf 120952655151192) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408135) (lf 891816085010481188) (lf 3408135) (lf 3408135))) (node (node (lf 15100813469) (lf 900805692213329948) (lf 15100813469) (lf 15100813469)) (node (lf 99739700883462732043010058) (lf 1135009369000771642) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16174882985) (lf 891813885987192840) (lf 16174882985) (lf 16174882985)) (node (lf 3293509) (lf 8117459203021131530290) (lf 3293509) (lf 3293509))) (node (node (lf 131403384971431) (lf 9150368779262130241576) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 963883575726948428) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867123) (lf 801717705391882252) (lf 68727597867123) (lf 68727597867123)) (node (lf 3260781) (lf 1098986069003436100) (lf 3260781) (lf 3260781)))))))
set_option maxRecDepth 524288 in
private def p28826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c0de41bf831606fa115c18f045508be0c7822e888b0c4422241b7831606da1a7c30d069d11ee277847a88f313bc23c447789de11da13bc2f904ed288e04d8a228467063c119422d831e08b2118c18f046107ae0c681ea86a30c341a8434d861a0d321a4c30d06910d2e186834a87230c3c1c84393861e0e4a239c4ef08e511d627784748a0f13ac28344af89da12ba255c4ed095512a627684a8895b13b4256450589d61412281c4eb0a0514262758508a28b0c348a2513f853e44fa835c4ef20d504fe0c7813ea0f30be483c516380821e12136c18b04d945860418b24a2bf151c30a515d809e06ea8adc55703791c9e3938150a2b300f418d47158fc21c5406651578a8e16142948614a2ab038407747c18fda1f023aac81b0ea9454e0ee82c2a29b4534586515181be453e15180f2a29b085450b514b82fa03ba8a4c77f102143a605990e8a28f43ac408514580ae15841a85143813e026c014431b86060c6a8a0c52b003e06ea89fc2f90c56037c13b513d89c61b7427c513b89ae141a89cc0e122491c8e3ba872289fb138c27e51378aae162289ac5c10b7e14da139c2f901be09ca899c63d22631f9c40cc81b103144be2ab85849c670e7c1dc8e32a25b1acc35c8690a1d30c0c01e80cd21d20c6a895c31106161152894c107010e04da893c6e10d2544962778631068a11e2891c6e1213e446429b5121861e168429b511f89d606043718506858f0bdc163511d8302141a3a4c7690e91446e0be815d027544662af855b0d8d445e0ee82c484470624111511597a2444e1098aaaa2231994163509f8dc2427a382c7e10e09443e06f82788373062c2ab81b885930bdc164510d85ee1994164510b8d96180433e420785f6081a884c2030b9b17342e48536a20f11742445105830e01940ed450b88361ba42855103a206441470c839f1c8944168819105073a386a882c3a3220738c471783b51c21440655d820f173943fe0708476a1fb0bdc2f585ef059543ee1d283a11ff943e601c90f0a1ef054c0ae80eea1eb061c03481daa1e717b422850f18a7a0c723bfc7e10efd43be0a9815d01e943b605a803b04b2419483650eb8fc21c52874c7810e2f1da438b50e78a4e14a433850458ac24112872c6d105fd438e27186d9082213ea870c303075614f418c50df8a7619e42d750dd8a7e16540c38065210e0764829872ea1b7179405980cd04461d3438850d98cbe1b7c36350d78c96194436350d580d207623a6c8230e99434e86985430a7e3ffa869cf170a763c62763c1cd038e3b1a07bc0f71fde150481740f78a7614f47f840f381e6055407b50d181861112131c2f304c5433e3818778a19b00cc18c50cb861a01440518350a193099c82250259fd60ed481250c79fd60ee471b50c580de0e3a861c10b020e0e3a090c4e309f60484860c7e5217f20a438d465f8cc2197c29b50bd8b3217420ddc18b037542ee0378390a08b062c82250b1a1763fbc8588fdea17742ec1d0839f1c7542ee80b83b91c5142e62a3860f0b0942de2a3864f0b0942d633184d50d2d42ce080849aa1630e9c1cf8e1287c713c405183e2a15f01bc1c950ad8cce10ec25550ab8b3a14da854d0a91fde0edc71d50a9876a0eec70950a79c7240ac1dc8feca14b1dc43f5c7ed0fd5428e32e81030561428617b866d213f16fc363509d89d61364283509b89da0bdc33786c68d2b183c34a413f8bf2030c117413d827a054c09f50998a9e012c19d50978e621c0e4128702a12b17142ef50938032022a848c0b504b20332847c6e10d2142363fe8732a11719dc1dd85aea1131bbc3bb5087830600dc0cc50858306420e12a8198a10305f4078507f863216bc83ec77b0ffb204c3fe507b84aa41de33c86068e8741dc3a150798c6a03ac13b47958f2a41de4118776a0eb174c20f5073804a004419250718bee19bc118506f816a033a836c54304b20662835c63501d611da834c3090bc602d42185067819e1c4e39a88030e25419639a86f58dea1c4c066506382a21f4441487268c93192432686c6a0c30104192505f8b86177a82ec5c5040d416e3a888351029416633184aaa0af056c0aa84770d8e10dc2cf85368b6313ac28545ad861e415a136c55703a209b402981bc8a1f16c428785aca0af168403c839087c7173c1f1420585f6081234dc4f10b9e0f9a34cc6990d621a6a82ac4f107c51d06824816c8dfb1bf43a0478b8fc21e2a3c1c8230f291bbe37787828f4320243d0505390461d0a828c0e102d91ee637a87b88f0b15243ce46f18de21e1237cc6f90e8d1e7618583750649080617d82008df31be43ce473b90461cea3a2c8130e89413e3f4870f90121c3a826c0e501d200a2825c0e701c600a2824c0dd01b600a2823c663021612aa822c0570379288e35b86b503be0812140c281051a09fc1458a22850341145ab828114794116141828f1435410e1da8dba9c1b05f46fbc0df01e906560c181948453062c2948229037d37866fb8de104863832820c6b70d620424163503ba07623bc81ec21310f940ee10d820f111d40e681d9039207a40fe2088bdca07b102c1fa8c02a07740ec60c840d17bd40ee2018bf9880e2fe281cc401080a0fbc5f450378536037c079431786060c5a81ad035206e00b40188dcaa06f40d468e80371a0d40d6017803500763422819c17b05fd) (ReplayFast.packedGroup 6 0x46f6407876ca2c345848cc817f0dd2141c26c9160944745840be8b3f237a470c51151bf8f261fa2511d161161a0bac5a29199041e2a2436e8179059a22d44588b25097e13ec3f787730faa09f484a8a23237e022482480eca38746f48b08b3f161a0bac5a282e515f6196c8cc820f15121b740bc914d164a12fc27d87e30eba171416691c3040a07540f682b301f204e28e1c0a3238315fc20e51bfa1de04e28decb3f161a1b740bc82cd096213ec3f7877323621f528ddc7ab0fe946e63df8468a36f43dc8bd51b5886a43fa8d9c379079146c613e80f2963b2c74592519f8e721e028b0d161167e13ac8cf91990dc22634586817305ce2bec8a682cd116a22c41078a8905f6171484a85730ace2c9432f86c7236212c425d8691167617a429b81e1040a080c0af81a920b210d431b51b1964a020c20c8b2f0dc203fc09287190f9e06048b68b3b235f1334283516d8cba0dec24d5161a1b6467c1738afb161a26348b69160a35b07842d151618dba263407f8173059a13ec3f290bf22c146ae04c83caa2c3458409251a98cde12ba8d3c435095d46960ab816501d9468e19491a18c46036423446218cb603fc17884c30d9e05d427187e30fca1d7485f880f05660ac409181250cfe19f485480650b2a179405980830b561fe4829874d0e56076411186210b761fc213bc0df04ed45be2da916ea33f46648a68b0d05da083c54485c5233b466c0ab85c5233605940ee85c504060744076519b83ba08128cccb41232f086c58651958f9e1c628c9c1150959464633f87238e4620c258ec4030afe2c728c7c1030cba0aca8c6c1030935462e0f581f2a31307540f9518782ae05940775185868214da887d10f09f5460e2ab81baa30305fc2d8517f821612b28bec561069d45ee0be8138a2f3045433784aca2ef0cfc1f286bf08f145d615981d50409136e26d9166a2e7037c1515171a14a13ea8b7c091079145b62608b24a2d7049486084faa2d316d419483caa2cf05fc283515b8b8a08128a9c5cf040944ee03d81f2a2471ee43be5117901e1fda887c67f2213203c3f247298e921ca287dc7f10fc543e60a887f4a1e30cfc23c50ed8cb21fb2872c09b0401436e2038b24a1ab171410150cd818617e411850b3901e1a02854c67d0a7619fa82bc18d20ad429e0c59122a0ff0c0c83f509f8316456a845c2f9221d421617d9108a0f7062486d412182ea0482836c02f019940ce2a1907a907f14ec845483da152429a41dc2f722a520e6275913a906f0e9c87d4835877243e2414c661213d209e17d9116904b0bbc8724823830643b240dc30321e1204e18190cc9013165c86a47ed89ca42ca3f0c03b20d91a562a19084870b1b7c34a4191830606420edc18703b507660c381d8860f0c1c1c244fb89c613ea19ac30506690cee182833a84cb0bcc13241a7830a069a0d2c1850349068e0c281a287030c1c1c0426185e60982157c2f1055d065e0c181968327060c0c941d7830e075a0ccc183033108960c482248fab0bbc81942ff85de0bfa18cc30306311dd601e8316862b0c0c18a431d86060c72217c309085d0cde182833686730c1419c433d860a0cf2215c309085510ce1848432885b0c24216449789ca125a24dc4e509350f2627483c8892b139424a47258eea1c923b9c7750ee51d963ba87648eb31dd43ac41518fda0542390c7ed0e411eae3f687aa8ed31fb43ea400d8ed2003239cc7690e711c2e3b4870a8e0f1da4383474f8ed21d3a37bc7e10ded1f763f087dc8f971f843e547098fc21c223ddc7e10f751bee40486fa900f202440347a990121ea23c9c8090f251efe40d87be8f23206c3c8480f9052209a3e8c8290fa11e7e414879e8ebf20a43af47f1906a1fc237fc8350dfd1f3e41a87ce8f4720d43d1475d906a1d723a8c8350ea1200e401880e8fb7200c3ed47c990061f223adc8030eb51e6640987988e97204c3a547c7904a1f1a3d8c8250f611cae411872a8ddb208c37647b390461eca357c83b0d5d20ce41f86ae8fef20dc35747f5907a1aba3f9c8390d5d1fc641986ae8a371fd428d472d8fe6146a395c7f10a351ca63fb851a82a31cac0a847258e5a0542380c72902a11bfe3928150809b1bfc02646fb8e020132006c6fb00191bde37b800c8de71bcc00646ed8dda003238dc17509c613ec3f288290e3603fc09188270cb619f43f188350eba09141585083830614ec84142ad85e20ab2158c2f105610ace17882b28933139424c446589ce1192233c4e708cd11ae273846a88d3139c23443c789d20f1a1e2c4e907890f2e27483ca86ff0c1c1bf4383860e0e0a1bec30706f910c6184843089f3138c27c44f589c613d227bc4e309ed44f60bd913ca0b313b482c450b89d6142a88ec4eb223943fe27790fea2430634890511185ee4442864c5612191438e0bc90e2a1eb165c87a50c3861e430a862c30f218943462fc90d0a15f0c3c85750878a7e421a8b2c17f213941c60c79070a1470bc485150bb861e42ea84cc305213141861859060a15b13b4856505d85f64172823c4d5208d080e17d820284130bec10443e789e20f9a192c30b0649129e27684a6872b0c3c1ca438f861e0e3a1c6c30f07190f8627883e087bf13c41ef43e589e20f9213ac2f904e909e617c827884f70be413d42cb85ee0b2a162c2f705890b0e17b82c2837b)) (q (ReplayFast.packedGroup 6 0x4a0e29786148b4b169439552818092018293fc22d045614a400d81bea4fb01b40f5527b826a07c293cc8af0329425e0249096a4ef168403c81eaa4eb1c1c0305273806249c684b8194a4df086c1098a9ea4db149c1c8526b8f721e2284bd09700c141d61e09074a4d31eec39b5267880e100c1f88be8a4cb158402b81bea4c71cbc39987830ffa0e041fe85aaa4c30f342d6525f893a42ba92ec0690b2e0e0a92dc0c30bf208ca92cc7fd0b51495e1439255819a451c30252539616083c5434afd85a22bf2928c06f0115493e2ca9104a49b0d9418d498f92fa25ec169898ea48f00ec923524b8aaa0d3a924c5e7017210ba923d065032d49160cc873510061812921c16702b203ba4c6c4191319490616e8824a47f0bc432d87f0a47b0b4c06c8623044209fc13188250ea21daa18ac03f062a467e8cf8194888714a41a68442a47706340c582028887110c23d51d78bee475a91cc61d04420a0c1304b3f8052450c59f41918076064291bc08302e2049291ac60d0c261732919c6b308f148c630d84810c7948be0ae84aea3b702648ed51e1896a1964367817523960b848f051eb82f202448f584fca45b018484b8196a457045433784aaa4531b7c3078652a44f1364373916681fb020407e8124a44b0b9c88652238c6609ea910c4b306f60fb480a521f82f2103427e521d8c460364132521b8eaa1d8290ccf07039a365290bc4c5168948563af87f6a427151418d5109a2121a025a2c2d9168948468268478a41f03ac23d520d8cb2443a7f2c61b0c81030688188371fca0ee481040bd818202f40b65161945629d48b08964a417407c72083a11ff1277625f84c109662772904c43508e5481e21a8454971f196c32c8b8ea40b1ac42ef52038352082261bd203186e313a901c41107fa30ca900c5cf01460f928c8c0d9232147fe3af876ca3fb19748c64c37983e0fb461b5111821244428fdd1fb080e104460f51fb989e102460d458b8b1614742c651c1821247028fcc0d90c4605443ab82628367027c0d98206a3ef10d423b51eda3da043c11551f5883e465e2e79196a3e708040b2827aa3db04fc8f6822ca3e305d420291caa3df196433f51ed8bee12aa8f5c3c923d31ea43f451e78442428a8ecc0d923b147960758478a3c3442433e51d989ce0bc4311822104c61d6441951d18122023c567510f8d9e443a8dcd143040d46ce188830f0951465e0518206a323188c1315153a3721e9a86dc6b10d6a3f3e2568e0982be4152391c723024933163908762968b03fc32d919102492d062da91b28e37130c38d4b3f83be081259dc0e121e12cbe0af84ac961b06a410182010d7e2c32592c32706d52c360b2827895f710d48354a8983ba285e05191528e171c2c3c0425fa32e2d0412f83e915122cbc2e18a17167e1ba42ef4a8984be0fc45924a2385ee4762230c769020219640a884610931285e86d825e844f078c11348b58fa21f92458c1250e421dc2457d19f0635097e586825f144622bc10a821b041e285c5a08a8923c62d1470488b515f60b4c45891e4916b17148e385de9163097c5928b3b14463f3c098812b1446097c6628b25010e022417d88b511623f442bf857320c23ee41cf90491f8e05b426980a3071d382612f821b1682083c54491e3168a288c0f78afb05a638240528d8c931b1ba42d848af961a474412f898d0436083c5a08a8923c62d148f0807b115e479659f86e9212922be8e584c3115d478612f91e323c22d128f1c6e12129478651182df164a020c70451c58d76466a113c2270051136e37184daa3830774886519983aa414607f9050820f04140838028a16b038423c505185b2414284ec23104ed1d063e887a485671acc35c869684bf097c159817f161a086c5a086e921390ace12f8a23116a22c48cc8b0d042a285c1598b450dc2159c2b9865f09ba1a5a159ca2304be46645868215142e083c54491e10e820acc57d91c502ae42d2159c25f2332288c5868215142e083c5448b3f0dba47445928b3b09f61f8c3ae91e10e82171432d82d32382028c10281d502fa04ec07c82b2a383466458682152382285a3a0c087011222d4458812b02620bec2bf841d09e2028c3a051e1944607da85ac109027507be0ee81ee9677288c25f84b3168a2cec37090b4a3bf18b436351dd86f6476e2de83c8a3b319a416391d78be61b1a8eac7710fd613f28e2c1092389474e01c8084a3a305dc58651cf8b3e07aa8cec66d059122ce21a84ab0d7211da12fc8b3164a263451188b511622c348cb8b41042a285c8ce8b45098a097a8cec6e90ae6159c32f8aed89ae1a5a12fc98d164a22cc8cb8b41161a1064597820f1512171410a8a17012213a4041817104be467457d425f85be0bbc07f865b229a1c6485f875d0dfe1db415882b3104a097c0ea8aed0352080a8e6c1dd2336057c886514d81fe0b4409248b391664532310c2d90c4122ce592898d167e13040418171144622d445891990ba62c3436e84fb041e2a2417d85c5115e2d1437085730afe159c32f841d224e13c405186c7040a17a40f08536915f1f9485f8171144622cc45782df0c42049457d80f90202077459d866f0591472e26191c98d9e13ea8e3c1dd0d621ad4164815f233547160ee91c3a3361aec164516181fe414632d82b2963b13bc8284a23a332453458e91611445) (ReplayFast.packedGroup 6 0x7040e18d1f01af155c95f40b78022002c05a80b91a46002408e85430306178c1908013001e0c2421390530f061ecc05b82551a4e34cc96185290be6035c1c98d2d0b260e9c1c083830e560f04214834d1a5611cc1958bd881af178c190800f091a10ac22d834f259502de05a85430bc600ac0cc87351006181c05b86791a6502de2f18543005602d40cc87351006181405b80951a4902de00980b50172348c8298d270e76001c05b92c31a6502de69385e30a8600ac0cc87351006181419083230082004c00885290c7216240e081d11a3e07cc15a81eb045607e412d81a2812b18ec698404da0664b0c693400b823a178c19083230056004c00783090b1e149c29780b7009a002c05c80b51a4634746968543012a1cbc39a90530f061cac4018d3101ae181431c863b1a4a16240e88d1f0a9e34ac1a683c1070234ca06bc2550462349c15282b5220a348204ac5430a5e0664127822f1a4a099c94c8d1e809b047405b852f0b1e178c190802b0026003c184804d1a3a34b40c1854300ce025439781990bc209541278231045e349c69282a5056a099c6908d1f220a06543948747033e1bda04ac5270b1e0c243d9872b0dda10bc22d83332599013608e85270bc600ac0268245012a4a7c040409590460472026c823009a3532040c321001e10bc2c68d48809b02dc2978527064200ac009800f084e14ec960804d0102060c6a28d391a7634fc1d382b504663524835858d1225020629d858f0bc60c2404a80810e550256026802b0a764b0429780130e5e1f8469c8d3b258a34fa040c04d005614ec96080b70a4e178c190800f06121ecc218842f08b60d3c04a80810dda0ccc6a1825920c902060338d451ada362c6af8da504b24b4c15a832f01022e0204ac4e50f060bc4851865d02061d8c3b480950dda019c6a2849b04b2047c969409581ae0ccc6a18da504b24b4c1c0811b012e0542026c02b0a764b042c785e30612061c04a804d0e5502560328187005614ec297858f0bc60c84009800f0e5e1f8404a8d3a809b01940c39053220a01340ec40b78a5e163c2f183210056004c00785a10df602dc68e8d4d1a7202d429d818700ca02563968dae809b0c243d986ed086210bc06b809503420ccc851875f009902de37d821f001e004c015832306420cb42d0858f0bc60c240c185430c3e066405a80b70e5e1cd462b8c551a663484829872b100640cc86e91050c0e18142dd865b0d9618643fb875f05611bee3a2861f017202d4691461f8a86003c009802b06460c8419685e30b42066439a88030c0a181c36581830b1e0c24397872b0f66149c218842f09ca116c32c834f0f76187c6ae845d1ac1187e30f818300ca437437682f50b76035c04a81a106661bec35747bb9ac636b403283330dd91d16007801300560c8c190832d0b42149c2c785e3061234746a68d391a7602d429d818700ca1cb40ec81f91a92163421787bd0f721d3c006851b0446068412d81bf1a6d163622d845d0b191cb6293858f06121d1c3a287bb0dee1cb4217845b06661632196c32d0bc3178412182451a39178669182591a750cb62d0852f0a4e178c1848231045e0a9417b832d1a3a353469c80b504a2061c032924f1a7a1d1c13387bb0dee34dc217804b08b616361a78d42865b16842ce85990a4e09642a1824f18b234cc6908d25249e414c39781950382200208ec321064600ac00980111a6a353c6398c6f016a0cb46da8dc90a7e04746cb85e10e5e421c0ca8241049a07046bc8d850b1a1fe429385990b3a20023fcc1c118de31cc1c883930b8641c486b91370ff117860158d35016a353c6e4853f023a365c1968db50026004482987b3220e09046bc8d650726123421885e125a9359629785a104623594152924ea20f00ac69a80b51a9e41946e44dafa20a0a941184801a1ae1622196c32d1b911fe60e18d5a865b34d46a78321064600ac009800f0a7e371c3fc832d210d1fe61d3872f0e66498c3c187fd20ea36fa196c067074e14fc05a811d049a36141208d791b2e164c0c18c6f18e60c240ca81c10b1a174c2d587f910021e0c37687cb07020f0496c8589069a18e46d7832d220d4b662ab85551ab6012c6d7458d8b0e1634294855104620adc86b526380ce164c93152d584620a9415a92d4a5af15541a652d5a49e3592969d067210d1c463d98710a5a30d346a152cf854a0ad469d824504494b361a78d2aa59734ac22e8d30823b094c08e906703314b260c187e0a58f16841c945178a2e0c1a83ac593074e0e0483a85aaa58b0ad4118438180ce164c1c052c384620a9415a924f1a414aee0c192baa583095c83b811d102243ac83752bf84ce06f21c0c3a707014af6133822ea53f4a7c3de5065a0ca421a95dd2690fc14ae60708474a56f0ee418c520f8c6a483a95ac51f0a3a0f341a692b380320e42958c03f03311cf63a5873ca55f151401f8194a55b02cc06652ab8dba13ea954c74d0e5d4a9e0599064a54702e495152a58d1e0bb2951c5e7086116be1cf85930b5d4a863b988208ecf1d343b3529f8e2e033294ec3730b054a6e39d81a4a533070c0ca5297802600840455295863a41f42d55293804208aa83bc5e320ed4a46297822ca51f165441f419383264a3684685aaa5171cbc3c18380a513084c2d547298b2e1ca487a528781021bb2942d05303b5))) (q (q (ReplayFast.packedGroup 6 0x4bee36e91d9a2e21f5240bc80f102d3c8632e91d898df31bc79052f9899a12b297bc14d07954bce24192f2a5eb00fc18e52f38db2470427e50b3a1661db2978c2db21494bbe80283591fd50cf62a7833c90370e7c40d528b807e0e7c9458194a5374a6c3975259a4b21cca827d04f015d02562a78094a5db1eac1e552eb82e60b7c4124d339a6609046bb52e982021c8c8f74dada5ce37146d683571b414b9e9738fdd06be3fe2973c35906ca403a2f0c5e11a6a09046bc471d8c021b3438e8721103220bc88592e58d4a18fa971c03b0329451630090dd226218fa700c2431c01049e26190dd2182049a38dc6cf0e35432e8a290cb04014b861a6809f04014b7e96280570b9e34e2596cb2d07f62cf2965ca5b259629b296ec05303794b6e1228e4a9e433c8472a82451dc54b66866827aa5ab3c5c6f883a11e514b4e36a91dca5a34b44969836706c23502969cf0f06ca351a968cd491e5a0d8c78952cf97522f2c1f68bb4a59b04541654f0d9e1a3ca478b839d1e754b2e1f68a50a58b015c0dd4ecd9a92071c76652c38bc2353a960c2ff254219128f8c6bb0d6a47c2040c601010213f2958c65b23b14a5636586010c81498e136816ca49f37a4916c0a51a8d42663d5881e8f170e7c409473f8e7e1e2c84c4d45873e3512906d20d245a35041ab8d42a45b0d7c1b28f0aa3ab05ec8ea5215830216c2906cd491e260d6478f51bfa37e13f2902c02f1a8120763c9881ca3f30ca4234513da0a62022852d13d214a1f528eac6dd23aa1f528f8c4d70d2147ae2e78420a3cb136421051dd890615362a684fc84f306a413c404d8352013278ac61d0c893c368ee8f1507463c328eec39f076a3c9a8e5d13109f920162ec8645103220128e0c7e9100e17626f3c601183d378e6f38f0d074e378a6f3c3b9073e379a811cfff20460e8472343cf879e42ea874c24521d1467e2f280b3044945f605f822e810b033c0048084844702cc11151758a42147413392bf003608ca082c1050189064e29f8192a2db00dc9695065806e419259fd23b167d45a627391f8a29b1aec902507f8a7a41fa83bc25720ed06161cf8184a28f12d4906510987f647aa38dc2d70e3541ee122907a98ab05d462a5107806e0652218c039086116be29e85aea20b02648ee50d1820645b21fac3f522d106be2a290d081cf039c0d7404d81be013205bc5c3016d43e617391c0a1bb05d48e550478dc620e241ac303106920260c388088fab1b743ea44ed89da411a868c03f0631421e52483fb149d0196032859503b141c62a0924ca0df12741c950678c6a4792816c5510aa61b1a754c54920c135b62698d6c9b6b18741314daf85ca06860ee81a09b4b01b403582049b0b13ec8f483ca9adb10d46b14d658db2169c88491f09ac7042c2554d5f8a56148c2c14d5d9aba0d8c1ae8fda9abb36a41aa8d9e9a7b05740aa81388887006c07284429a7315641a64d3780a205b2696c403081a0fdc6014d25881a103c2018c18835f06bc13c4d219a4202b40548d149a4336e40528e369a3f347c73d823b1cb9347e129823d1dd531ce639824104b23e32639ceb9048639da637cc6f048609047544c6f9ce609647c04c59a3ae08c262ac4b709f11d2623f874893870b3c168898892270b3c168898490033ad479782592059171e2e385368ff31aec82a47f781220ff42da83ca8fe71ad435d86908fc312cc87147bb81f2057c8ba477982ea04923a7c17322991d2636a8fe4866300ec12c83308447179411147458bda1112396c5ef0c291cae01d9067032d0006000831a8e530774912471387de2962385c02f25010336389803b01991c0602392708df7011c91646f7841e2a6a30fcb7d04262a5a30cc70b0631124e4e184b718351246249849121f117ce2a292b08b7718f440c87f28673012c2a783388663178c198906e8b1b1ee4379454da262191228dc7bf0e01123e2c983a3091e0df2218c3a1063910a62978444812f17bc11840938126025c3764383807e467c18e4331a28e181a197c487065b1f1c3bc415b82d2056c077432b8cba48548f3432382f61b7432c84b505ba49048de867c84530c4486841d784b2065a0d0c66f022a0b220ccc50d063506162c9853d2529047602b917c816f105c1f24081a2621902026c29b04f1002e0268d49009a347408e800b0332094469e82571a7e178405a85e300260044007842708a602046a283910726123426984d108621ef43a482ed054a0ad469c806503ae285c0fd8d3704ce08a411740819a3a06641288d3d04ae34fc2f080b50bc60c840158013001e0c2403380810f7a1edc3dc874f0f32353429d8593070202dc0c281871a6e34e413392cf045502de1e0800d016e146a040cd1d016a178c04041999a3a02d42f1802b1a924a7c040c42f010211742aa8d42816f153419892d0809b0474411804c812b012c0d2404d816e04742a185e3064200ac007804d0bc2066439787b3085e116c698845d249634aa026c11d0a86178c015804d1a4a093c0cc873510060254302404d816e04742a185e3064200ac009800f03420654397873520a61ecc401842f08b634c422e8d2b069e14a40268d32834307040d092bf02350686294822f04ce046e0e18d1e816f0474015800f017202d469180b70e5e046a0cfc5870b12170c86b411b8a8606641278d25032a) (ReplayFast.packedGroup 6 0x2dae5b5820f003a4ce25b5c01d2725279637e8ae113ca4402570cae1041e2f324f2c47d26f2083c00e8bc08dfb164437e878709062ae23c3cbcb041e2b7a37ec21b04262a9c2418a9c8b2316445e8820f15c5164610d911287874efc2bf835303a209f42a881c10d7e27941b88375053642d45b591fb0b22174485e859b015a355c6e28da91b6235842eb83c303f62b322c8c5b3078202b46348c671aae35246e28da90a7e175c19c92c116da1e343c386450dfa1ff440a80950fe2083c2c88bcb080e16aa5b5d0271e5a36e4018853f205249c24f2d3bf0afe0d4c2a881c10d7e279462790bd16d5313e1bb835303820f645b5d3b921bd279614d857f04fa0fa41b990b513ca313c9c68b6b179644561098aa6989f1b540bc84fd0fce20643228f150c362db410d8b4e93cb27946279114a77f15440e093bf1eb14f0e16d928aa6a31afc9a885c6a77f15cc2ed85bf0b864efa9e0cd4906ba3c7a9dfd09320c20d34802d2ef20094ee6056938b9fd6409c9dc839f20253d662a881c127224e749cf8583084a14e47ac8ab907824e2a7acc1c11eb2403610d821315393d661e0900d25de4b441ec8f58a77b0054011808aa7770d0c02c5005a176401255bc20f156d401686f80ad20094ee67f590271e5a14f418a5093801e424a9dbd29704612ae655c820f17354e2e97792d107b234947ac53578d761ad49ab43eb87d64e2c47f83ff12214c5e35d86bf262d4ed63658bcea7670b545b953b185ca07d29d7c6db05fd4bce58792f316014eb603a93a0a37f46fc1b552f38b4e4bca9d5c6d705fd4ea61d08fbca74f15641a853a587423a7a8a3c5a7228d443e2d3910ea733397c1228eee844f089c9cc93a0a70317bc11749e793ce2c2c5be82d5134d4b0636a86d7179539f61218e7ca5171b5c96050df9a9236c46e28d9f0a7e4e02814c049008e3d3a7accdb91fd6409c80990290062164c1cf928b032a01a43998f590ffa07b486f8fcca01b102c2008ac104222e9a5b6c61b0c3a2db26e1cff71b860d6480652e7a5ce37129d1d20d18de4b0c1ac8ffb04863dca9d0c59b03d54bbe6ae92ef1b714e369c689a4a73f151c9a9539d8a924d4a9cdc01123154e660108230a72f15641a4538f8a3a4e3a4f2c9e5135140167969027200a404c6dc8feb0a7e0d649c0c39f0629484699e9210913b2274479860111ed266e16782db05ba266a9b9c5ef26e525360c681f29217242c9c0939708fe2402485c90b12994e5e241938096bf0a345af53958dae1b6c5fd5393890611fc559490b927e11f44855381927212044835339890611fc5ca4b6b8dae09f49c093630ede206499c86450c362daa967d2cf27262ecc1f78ba6a7270fe42028ba0989f09f4627825e824f05d40934c4f85b6313a4f2c977042227929c6d38d13bd4e4636286bb0d861ad48169353271f147c2e8538d842225ca9c5c3f307da23ea1f5c91f125e0fac4835389898a12f460853878c261fca9c1c17305b622c49b14c4fa3aa4e0c62749e79332262c1688af893330b6c167899892f3279c10882db05ba25e24f3c2db05ba279a627cc4f23aa2f429c2c59907214e0e1088ae0a7032cf41088a84a6ff235c42282db113d4bde028834c88d3186c19492f708d14df61109190a64b1afc85a855926494dee2e1841ca6f3007456b5377896a2a929bac48326b5113e188830b089d4dce99d8454a6e323ac46d83ed11bd4dbe90d82aca6db4cf449e534789a64d1a8f9c27d03a53b2e0c6818b031e47ca6aacd55039a3b2a9b5c5510b0d00762e085c30d7e191c070933d08f244d400e834ca6d302641f99152a6cf4c04961835d18dd4d960c0850b0b82170c35f932521694d8e0b982db05fd4d860c581d2888311042fd535f839a355a978c28d25e1445e88b867ca6b314a429785d08ecf12bc2d682ca85c71d9c17150a78d8a1aec36186bf226a429c0c6818f26b209ea9aec43708ed4d6e365935aa0b3057482c535b82ea4c729acc15d05954d5e3068690a63b0b842618601263a13e29aac5510b094d4e2a88582a6a30cfc99545c78b96171a9a7c5fd08a94d369768770a6970fdc8a953499d3a3a9c1ac8d30a68f10ec6b15345a46a47c29a1c0d923f106ae0d58058a6834cf429b533f88ee11cc074834ca67b0c441868472a677063c18885f90a6d4ce61438f14a66f095c79c5335848a3baa999c65d0206126289ed13d0eed4cc61fb809122a54cbe1ba8455027e4b0a996ce531cae0e7c72f4647886e43fa321c6470d3e190a995c43708e54ca621b906aa64f06042855325a2aa0d228b8c17b0dba12fc8b8828b24814c8e070914aa3b305ec16d91d8a64320ac98fc8190c7d050630e8f150442477440a81410ea236d26adc1c3039a356a98ec7e70fca206440786410d4a442a98dcb91172644145cb5319a1a21d063a09104a62f12bc0ae847aa62b02648a9c0d922a53f1e1bd8fc6a627180458051538652188c8a953118c2647c28bfc4d522fd205e40b8640959713941954abf957e2b041f88aca957f0fec2038abea61f1b5427e530d81d609ea985c4f3080e421a984c4c1010638e2195c2f306554c1e0808724a60b12dc6c253038daa29ca980cc731e6639641228ee6a587178496152f388164bca39fc73f01294bfe0a984aaa2a7454c1e552fd89860b7c85248058da620128ecc4c123b1)) (q (ReplayFast.packedGroup 6 0x1ad436286c303ee0ae40b6822707ad25e60c086b5207602ac82485b100860dd49ce476596da25e417092108ec3060437ec29b1bed0f5e2a885d0844f0f5c2d840e78d6a164405586bb0f0e1b546338179176a1d94073817d05d61a4c34b81f5217a17f4258883309f6038406f87e716d62d6440c82830e91039e0558591176a1d9463387870daa40ec35f89992422187c07f82d50dfa0a6c13b80e703e6087c0bc894d03aa166c156939b0ec6089c3f59357096242f427d46fd976a164463380ab0f0e26645ac861f24220b5407f81f318ce08842c882830c3a1e1c36a86bf03aa0ab43b08755232236d45b580d308f20c9c5668b3b07a61bf4690499998ce1afc107821b051a266454d89750faa03fc3b7876b0eaa1d748c48221232236d48f38b6b01a647dc56e47658f0e319c36a84e30b661afc5b691032332187c16b865b0eca1d647068b5890671b14361859b03d64eb4038816c8eb30bc430e82830eb11d96178827d05362d6430e8759844220cc3ac876523bb36d40a382b0a333180435d86bf041e086c146832315ba4c148cc510396da319c3c382ed23ba07d430f89ab03aa440a5dac0ab27464e345da53a382fa43be08482e5026d2ed605586bf176a43bc9c7c277262307cc15a81f6a1df1afc2c8878718ce2db48ee81790d762d64141931108fe1bf45b5913921fe2cec877813f0ba2166c1654bb58d7e16443c38c6716da47740bc903b04fa4c4423f86fd16d644e459d938f17694776300820f04360a34191897526b64c1456e4b6d96da086c8ee539389a21a428c4cb59053609dc10f918905594e46055938d85ce07da8b5c61d16b1440e3c392110986187c82880ff0ec61fac39090dd01521de241bc17922d5030688180c1106e0eec1db8fe6a663133c8b3516b810613048b550b3898a42ca950d2a10c854266194848121323f9298ed2a125292ede1f88ac4959f2b3c1078bb6a13342648d5514589860b8486e87e5101e442c35286cf2289069e02581a68ecf04543b35199841e4cc456e8d6d16d52f0e16e931c95b31d748cc4099973e2f0c2408098952b2af454a848115b14e2e03681f093570b5416b89aaa01b2bfc806848116092a065418a7d09022a02542cb09041e2a129bcc6d727694d2e20d850298630fc46184f218506086c3698213154a3c8454b53318c021b2c0bb828d24824a847f24d85826a459a5e3c2531d712db68ee820f15c92b36566841116d92b3663384e30b661afc4f38acd16fa47dc1958bc6959b083c5664b6d82f216cc35f821b0426484455080911b0a47dc5b6531d85ae2df26dcc80f0cf52d665ac821b1b714c4636a9211263a47728ecc6dd23b12b165d5820f158925de4d4820f12ed413e82784fa815702ac079454d8daa186c23f854ca60b11fc8da8b6aa5db0cfc8335271899a1a42568ca9d15a22a32806d00d15d12a0653e8a8115064cc453c5253841e444e146828714f12ee61078a9384fe2a4a5acd11316a92b465509331154502665ac8aad177202645e14a95952a2b4455e933115b148464d391fb842625b28eecbd304262ab28c0c61d050e4a2a88ac411080e2ea219ec04b0679444e1098a8ca00b05e480250df8c3a2ebc5dc919120b64a52806ca7b15fe2c0c04c8b04a00b1b5420691dc813302649a5450982a614227acd09306993716440820f11ad36e61078a9098cf494c10d83c3842629ea055c55103821ad40558089078615fc2b985db0b7e170c192918118ce27948024c67a6460d221e1c6b5015615442c883c318ce37143c38db922cd371623f932316d5319e63386fc878702ac2a886b51eb2459c8c08135078637127acc0ab0b22021c044827d03821e1c7ac86d502f240345b5861b0c8a207c3f584fd217b101c20890299586083c5d4500d86a6154435f900d205248441b88373067e42f4967938aa05323b4109887aa01b0d4c2a886bf0436083c4468ac32422101c1b88373067e42f49c54db99b7246021e1c41507853716055817d2076021c04485510b06149482480ee9b73105409a83c38ba2166c0f840ab8d6a0f0c05585db24292a1e20a921481570f0c2a886bb0d6a02ac633829b030216c420a92970ba24d64117859b21ee2a1a633c5912722319c55cd00d1571319e35a86bf09022dac0c08805a16a0f4c2d840ab8b220f0c13e855103821aec35a829b030216c48b19297212602ac109820f21ee455440284150ba24d642cd822f150f07c4165904705d920165858551273e160c5cd834f0a4208bc9d140ab8d6a06042d8916307d215442d986bf150e0d4c1b98415216a174485e8b6b0b36437c30d81f101560b349458aa9153e20142d3883915592a1e35a81810b620fa42a886bf2722160c1e990b516d6186c6338aa912ea2efc5434c678b66086c4028a9f0b4e4c445564c4f953e169c5564bbf82e64f0a5b5cb6b0426083c5df43c3878609f42a889e50af215fc81d8591176a1e1e3c3821b22292ed62d986bf08fe1b540bc8c4f0426083c04789a711da2efc9a890ff216a2ed421a832707f64c145e34c4f82f216cc35f8b6b21fe42d4193833f0ba2166c0f882cd159a2aa4550896d0822024421a8d8516db12dc5524acd84361f54566877101220fec9764b6b9546086c56a49e58dfa15cc4f28b6b16da2adc5cc4b6d96d612045b6820f003a2ef25b6c01d15a5) (ReplayFast.packedGroup 6 0xdfa264c11f09914f2627284e7016a10b29e3c37f0fb31e0c3ec53c58dd2140a9e1c62921fd4efe2a48324a773012419b53b5815a31c294cc54525314eb6373911ca74710441fe8b2aa5f705ec97d5267a4ce2f741fd8bd6a7370be431586c684cb185c35f82650336081a963c079258d158602b8560a7230604282535d8ade158c29b4e71a6ba09641218e708ac315841a6538f8c6211e29c6d2c326f30d7c637535d9ca60914770534d8a4e147c2c45245a3ae08b2828d195246d331607f9051198a48da6b9c543248935ae6b98d6b06ae35a2931d26320b94d1e2d6933f07214d0e2fa85f10d8d4d0631686c70bea11ea99fc09b04094cae96b855525ee015c82e532184da03ba98dc5eb0bd21b1a8ffc1d1226d0abe8ff82aea60f1b9484a53058c4e189429b52f9842a2dd2972c6e910714b7e06f8181053e03c28bec63522f94b6e14f908aa5b3135c28152cb867e43c40b283e4a58b18ac02652c18ad24b02929c6d924a54b062ba865ea5631b7c3485257867e4802929c179082213f2926cdcb048a377a768d2db1da148fe2378055069d47e6314847893fb472c4fe820f1475476e2ae86c6a3a340b42c15199a332162a8e5c21b2383084c4f751ab823a081c2e7939694e728f410d8a728413062c104474588b21d14228519983a6155c2c151938a524bda8c4c59d071945fe2b285710cbd45f6075906720d62edc96c51178ade158c32f511181be09ea881c5670ae6197a068c1810dce16c2065c0d10006032a86fc1cd1a41202e1bd85b50d9a169c25c86590bb2202c3b487ab093605241e440b3816a02cc7b850b394e212f44b150b1805e4932198c543066141de29d9076a1331b549bc50718c5a4d7282bc6d32581403633192f89fcf18b49954839830220e2790c5bd2355110e31684429d9300cc8384d218a7e441a5e4c667268d2ee6331917e8c8f18b43234bb78ac24b121e7c599079d0ba61749110969f056482b449189ca124238ac27f24ad1186272846089e302d438a419f89e2067a142cb4f050a2edc5d54285850a0a445b24bb785122d2a2adc55b25bd2ed61e98d3896af42c45ab83ab07660e647084baf8daa13e2249c49318292e3e2a885490b0d2dde2cc838c96af2d5c1cd83ad1fcd2d5e70d83971c61290e5228a43080a29023fdc6bb0d7e11ec389c15d09550fe696583f9080a1c4a3d8c7b10ff6143a5a8c6d9238213ea567cacf14752d3e5298a31050e28721fcca4f07f22922457c3b3073238b22f9c5f30a8a00fc4574b4d808e01247644b478ab606ea573c5e50c0d2b462f18606959f28ac1688964952b00ec6944a818a7e065a4bbc53d21a520ce5fd828716b9201635f8559267e4e5a18ac54506291e9e30e826088cb186c2324767861a0c2c1bb476581861152164c1dd02120b94164446783ba0b9c0f843d7a3ee137a162caff041e29f2113c1810d6a1afc40240e785ba42cc9b140ab859245f41624099844e060437e80e70156119c113857f26ca06042e186b50b6625dc3b2900d01320a0c5a48a8d169a2d3c1fb83290902023c30d83cb0f4e1efc8fc80d3106607d441c916505d902662e181810d6a16cc1eb883901310f5e36586010ece13a41eb8a8109022dcc9588b489503186c27486cb1fca207c40a87c1247e2dcc9a18b468ecf2ddc5a692b1175d1d960c085c30d6a20e4540446781561afc3b2939101ce089c2bf93650302170c2d9897715020264806876708ce0fc41fb8b9088cf039c2e1822726ca15fc9c8897703022a042d98099201a1d9c04884e90d96119c1418b49151a2d3c19482f50c3612041e587a70f521efc35784650cb2109c5a884cb2455119e35a80e70b86089c9b2857f272225dc0c08a810b6602648068767012213a430086cb08ce141c8b284b109962a545a789a11776187499082e10cb219f254ac481153a2d244ce8b9726360bd406c8bb488cf039c2e1822726ca15fc9c8897703022a042d98099201a1d9c0558ad127460bd427486010d961aec2d98467169e1874320881f102a1eac3f891db0cb20de45dd84cb2325119e17a809109d21b2c35d85b30c3642647f28b49133a207c40a80d902e21f043d587f10dfe119c8ed865901f2109c1bc84af172d1d9e30086cb0d7616cc5508b4d175e2e4c17a861d05060364273848121be190410f881f102a1f043f884670cb2109c3b38bb095031ad42d9820f02ee494c36b8a81152a490430082dd0ede1db440c880f0a0e12c4972867c959b2b34410497781ce089c2bf93650302170c35a85b3159e097c8e88bb70a0e25dc1078b8f10722b9a4bbc4e90d6a16cc5558b5717822e7417a80d90652459426583cb12ee2f245dac7ad02e24c1a5c7c20f02ee2ee456b8abb24820ca49a64acd8ee64d8a4f2c64726810f5e5bc83d7169d020636a8080933344cc27e4979897e13ea1ebc2d707ad1d9614d938e8d8b1b5423f91cb0e910f5e32d8758844f039c055857f0bb6279469040e781ce089c0c086b51071089e63380e701562db411393a307ae1b0e0c080ee87af1ad42c885b301c2037c5b58b592662139c3658f2117862e3c3ac86f716f9089e2c88c6716da039c0c080ab0eca089c17681f51066038406f8b6b16b20bcc30d84e70c021b2c0c086b50b66141c25884cb1e422e3c88b4227815607cc07380ab129a078c4bc859b0302)))) (q (q (q (ReplayFast.packedGroup 6 0x245427184e70232314460a82ed09ce138c66384c5181132ce0c8803b254d305627184e702b224542728c390ce6170c08c8c150a8e30a449b893922f2426c1c393050c2930a648a84e309ce139461c84d109a631144e98c2918a30b845994c2982b2245427184e709ca30e426884d313a6302462284b10bfa1aa40a586a30cfa20bc3909236982b139c27189d3188a139461c84e10bd24c6c599909b05c20bb46284b2f87660eb466a4ac98bd617b46b1498d8cc61a5a08ac1150cde0b1a48ac3e92429140e1d68c86833b1ae4236819c894b05ac0b284e107d21b1c252830d068e0cfc0ac84e327d2151c33344a588f612941ef4485890a140a296c40914d9140e66983ab1a0912161d48484889f172c1a383e487b7100460a43999822100482f8c4682cf4c6c2f685e902ce11da1cbc18113190d0e1cc8ced072e33520acc34307d248541f4815906860f6c359844e87330e641d58cca889f132c8fb81550a0910f635a86b32595104e294852d068e2d3a1edc3e90686056427484e707b6132c28186e9185210245ff43db87b60d0c0ac841309ce0fa4265844f0a06141486d86e902a6055c1c390ad07ca10f448a8c0b0a6e103c1a08bd8887b139c201840917e224ec8c243db868605641f486b50996140a1c4d3ed18810d0e1a1845506860f6c1f4837706222b241ed81590826139c27183e9067e0d0449b843b0b8e14dc1c3918720a90d0e56483db02b2104c27384e307d20c2c6598b2f067e0d0c49b843d08760c8401485c70712027482a4b2f8616139c2718435126e10f421d8321088e171c59783e507124242659c3db06a64ed427484e706e232cc6348cf927ca337a659c4e709c60f6c9da837106a613a465987b527aa31949e88cdc9967139c27183db06a61f1c2434ac9959213a4271892f125a139c61383db02b2104c19083710715043e08780289593056427184e909ce481c613438b886a3f9c90484750d7218c40ae904d0a6e0e2c25743db89d2138c1ed8be915922ec65d8835b06ce317a5d8ccdf06ba31a2564c55509c613a41ed8be908262b241a643db82b20f6c21a93e2969f171c1ef83e5070e05949c7853687b70f6c9f14ac9801e0c949e947f982ba05943fc84ae87b705641f4892b07b61afc35d83d9245e11da1edc0e107d224ac1a3830d02b2104c27184770d7218b40ce9055070e14dc48283e91256104c23b8159070e0c34271931727ad06760af83db095d056627484e509ce138c1f48159033a30e4615892b0f5e250a495c47508e6059435f83e49233139427184e718721afc87f419d833a142e27384e512561394273891917da100c603419d82b243fc1f486b324290566273850b09ca06740ac89190dd230ec10d8bba92571ba461d8409180d246627384e509d22a1c61245b18dc64b62285c4e902b20fa40ce8919067e139460084e902b20fa4209819d0b62246419f84e51762142c0ab8437125611b41888409185a1ba489a820f169e456c564450b89d20cfc2728bb10a16086c61649198302141422383768b6324642d886b5227214a429384e909ca139c6128445068200841c983de923313a427284e702aa055c8928c250682172c1f24159833a13940ac86e9196505660ce935107d20c4420984e509c2139c2d88cb302b24fcc9f885c3268641541f28403180e2464236834721561b1a9f9c4e909ca2f9c5cb85c320aa4b1c1078a1715694fc627484e508063002659d3f119662fd29f8c403081e304a9a8c3e902ae16c45b7c6e909ca2dbc2078cb388122f6a5b7c4e517ea100c6094943a7e22fca0cec4e309ca06745f984e309ca4fc20cec4e309ca250c2748c2b09ce30e4188841307d21ebc833920116de2b6c21c935107be0f940b2807301424e3c01481bf182210241908c470afe29940ce8cb1075632ca9f8c40318214fbe0b2847aa7db102460453eb8cc612ba597c3df07c21aec5974e09894e12a435d8e08a35304548d453e9920a4c5e201891c8a131b8c2668509201919ae98b83de8ccf199c3358536a7cf170c82a53e580924f54935d26b066d448e2a09122a7c7139c2718c0908062fba9f0cc110802311a9efd3530b064f762aa83e4a7b71afc1ec847aa7b3169c66a53d78aa618b429b53cb8dc2177a934c04124a142460508028a0ef1b9c2814813a4d24f523ecc03921c21e5418c47b189d213940348597060d1ebe27484e509ce138c61c833f1855175e1be87d9098d104e2a4851f276a204c3d8841319aa0ecc1cc8c791996497c66793d50f7a1ecc38b880d20ee328a209c7b110264ed49e984e909c633549e593d70f5e175c20950778a3e01bc92f8ccf20ee424404553d78a3e1e0c3d9837d1996497c9ea8ccea797204c0548c788f63204c9da93d319aa334c1d7867709d2138c2eb87b1082512161d78cd4865b0c6c1968484a1c313a427293ca90274ed49e988130f021ce40568c5b2592315a409c53927b200cc409912321c24f5a9eccc6d18b600fc87053d787520eb41cb93d6a2470c6c89193d4a7af147c6828c8719da497c67e5077826a324483b8cc0a12300ac8488c90a7ab178c27284e70855131e27284e3098d4f4e9e98cd106ce31729e9c36306c231a2263c677098d4f4624380490f8a1bbc19b53cf89ce138c24393c90f661f129e6c06b00de41521bec4e909ca164c1be53cb80ce) (ReplayFast.packedGroup 6 0x1241af800c80fb02d4184803506a60dbc4978049001b117445a85190a2a0cec3c68717001a01f4064492f9efe11347c048b5816a00d422e842f116a1ef2495c3cd06991e76184804908ba00343de842e87b30ecc6b783bb07b2147c6ba8447089a35c4005879c87b30eec1ec80a51aea111c6b849199dda032e12c92c90e6e020c87580ca87b30ecc1d383bb016a0f647c28f8b07260e4424683c1079a35d47bf8f93122b01241af845d12290f661d983d912320dd46b74919889a24bc1d983a7123224ac773492f87b2113405a83b320ca0dd463943d9889a02d41d983d91dce4c0483243d9889a1524192800b12320e9c49588231f0e0f647c0492b9dca0f647714919816a0e9c024892b11b23b9448c8eea925701247c38f9512330e4c1c8845d06be12341e08915a4d610b246cc0b5061200d40c18259259245b4943872e916b1c5c04180c8915f090c12a82591cdd20de41b824104a63daa41bce93047639fa410c62b25b51a0617086010d011fee26287f90e322b640f847f981fe0b640924723897a4ba2373c2190d6f086c51f46ad873a0e8c7fc46a9a1e61852351c98f133626ac4c845e98a5214842c444ef89de477a0a1c37b0cba040c86885e90fa6050c3d483c88cd703fc156461188b241bc22a440b8bc602d492a414189061b6420581408c1710148a345e989f622d424d45258d4a0ac2285c407106d067616b819c8a07236c46c802887630ec41d78e1a89c315ac2bb853687330eac1cc44a59ce23ddc1208ea0890b431c1d983ab1c2d0e6e1cd88af20260e9c71b439ba04e39041cd901e889f149c28f8584882714ac29185848413063410443dd85f61ba42e286c687b715242aa83710b110f661e6839087330c4c41e83ad075239121c5c5bd26290d16020808a86874a6c0ca419d8506088430e865b0d9618040ce88150c7d06763a8875d23b905ae5db80a30ac10566308860b0a6d052e6858d1b048634220a2c5550691044e0898159089a0512089c16b029613a42728c0106864314089414587d24e440a2416b87d205140c084cb0a0905160a5815909d2139c2718c27073205ac4e5838b07b60d1427484e509c630ac497892d0cce139c61386a9028a1a8c21a85fd21fe18a461990f7095612c426880f3186a09f40ce8bb282270f642818cd4821f044c08743db89c6052c2748d2d17d10e2e27484e302960e2c5d88be88717138c0a584e9073224bc49684e7184e139461583db06420e2a1edc3e906ed05ae27484e30296139461584d302d50f661d983ab18f105ae0b5839909d2138c0a5892f125a139c61384e518560f6483080411ada0e2c1a2866687b313a4271814b09ca30ac13bc10b22f505ae27484e30296121460141678e4619f20a5c1670d66052c8da816a8297139c271827702ce3f9c62086e102ce09dc27384e30732052c7f38c410dca18540ac43998a8e056213bc16b09960fa49c8419d85be0e220b5d1b102ce139427384e307d2067461c816b087a2fca0b5c16b073206740b384e5028a138c9f086e1189609dc5e2439982b217f435686a30c7d09de410877324822cda0cec50b07d2059c21e8b6e82d7059c0b584e509ce138c61c86e7187905ae0b581670d6e1ad4358815909ca13842718649189105ae0b384e507d21b9c3748c4d087a0f6c5fb414b82ce05ac37186e7029605642f786b30bfa1aa427281450d46139c1f4819d187e2eec61e939109620e641c4827d050e09dc5b4439989ca139c16682df05a627448208b8c871319f48de93aa82d7138c0a584e507d2059c35986b502b217b42738c39089e05aa0a5c1590bda059c358814b245612ac6b1815302ba0fa428281590c1a139c2719071188a30244e98b33098a0b841768cc68297059c0ac84b10d12132c22684d30c16191c354814b028a139c2718c451812274c5998c4305c2442c4178721165e04920cec16702b217b435990fe82d74fbc1f2416782b20fa448a838902d617b42f4819d02ce1fe423b416782b217b4270891902cd06760ac816b0bda0e2427083e902ce0f64495416b82b2151c1f4838907ba06741cc891502b21384271816b086a1134495833f126d0676188830f061a19aa0b5c5c708262d3c3338537070e41540b5819d0d8d0f761cc8389122a056427284e307d21124227892a87330e2448a84e509c60fa41ee84a5067e0e645f944a587d2139448a84e307ba0e240ac892b08961214608444f867e250a1eec38907d20f7421a8e0887bb0e2448a844f02be0f7425286b9086a12aa227c387071224540ac84e307d2113c29286bb0bd60f9419f93e9061e05642a385368a4b0fa41c48525067e0f9421a87fa8a4b13840ac838918520fa42278387061e149429b854b1829149600a8525064a3052614c5ed095605740b093db263530561c4815909c210d4255815d02c24f6c98d854707120fa41f2833f089e0e1c187891509c614dc49bd3d312090e2648a815909ca139c27183e9187224e449b8c290712311430686630c26171c7e783870a6e4f7427184e7122a24e449b815907123114309860d09ca30e41f48c290cc6171c7e783870a6e13840b5902c8713245427384e3182a0e227f3c4e309ce4fb260acc29122a138c27384e51872056460a89d3127224dc2a38bc90216314433985630c2931463338537070e12b260ac6731852)) (q (ReplayFast.packedGroup 6 0x210c70488ef0b4e1f4c421906f11ce12e40a1830f20420dec46f88e320752d1618783110cb6404a231c7f508be118c83184988fa71f4c47581750d9e236c26281190ce600941858017061e0c440458407018213ec26f87e5235242fc7f388cc8fa7236c08c80250616005c18788af11de2d1447188df11b60464012830b002e0c3c1f4808b010603043e9837b0996239a471c30d061e170c20c83de915f050c81e483786160c3c06088da8fdb22bc41b47bb84de06f238dcf3d04823e62310c39f20290bc686e871b0c41050e17885c502850bc67e788df061e0c440a188db07e21fb447582f1119a46a4473837b0f761f4c041901c8f77050c3f688eb0f7622e6012801709b2022a3e9c30b061a0c3c7148e1f1c22106c46b83571c591eee46d8e310e3f009400b8e0901150bc63f688eb02860bc497288f6878f1ba48b242f185e21fb44758fcf11be236c0a18025002e0c3c32d8e091086022c0b88083098a0b647f38e2f0e320dec3ae87bb2366239a178c7ed11d6236c0a184d711ee0bc40b884d910850bc625882f11f9e237c1f8809109d20c3418783110cb60f1c421808301fe0b646628fe703aa1c6438f875d0f9e1bfc38790d101a602bc47387bb040612bc35c847b11c6036445c81a9264e217c02f88d6878f12c417886e91f9e237c1f8809109d20c34188906f11ce0dec86881030fa61f5c39287a901a60f1c84a841b11ae11d419488e29fcf020c3fc4b51861a41023f6c7ed11ce2d447f386cf21213f9e7e788df11b60fc45a884b102f241943f688e709f61f9485f8fe72123134447b4fe786220c3c8d488cd09621fe47f3506591b62d443f688e701063f9e26988428fdb3f3c46f88db16a212c40bc84f307e2050c048830b061e3f9c5ab841d20ca13ec3f687e2a0cb1b542bd88f28fdb3f3c46f837b0f461f3c1e490d10d4e23343f6901d83ba4ec44214fe796a2050c17d8025002e022c098812b01de03cc0b4816524c52d462798fcf11be236c0a18025002e0c3c5a8841d1c62022c7bd88e709660dec2bd88f3203a11fc7c488e29c630c2c18780c096a3236c1f88025002e0c3c91088e71ef6210c045930889db3dec47343ef8622120c23e88f32786238a0a1c8ef1f9e237c2da83fd11b60fbc475842102f21b64718814311ee169c25f8b5082873f3c46f831109da43e447388cd0966050a718c8db004a0c2c00b830f168b022c5ab43ef91b6237c47783ef1072236c46f88ef07fa23dc36685a720ca424446d8025002e0c3c1888843011613140418b451c6223341bd8fe6a12323bc2d388df061e41bc473837b09724794810506591b600941858017061e2d5c80b8fef01160dec1ce906511cd0fbe0b8884309b623dc1f788e720df133c7bd5065899e40aa41cc6e31071410630b861b216a238a7e7c5cf1f9d404e46686591fcf46a44734fcf861a0c3c05183e690af085410788569f1f18a499e4f8b861a0c3c2e183e69f130c3418892b89f0b170c1ef4f7f8dd24d2a7bdc10b23651a6e051869a9dd709547754c5581fe05d436a847f18aa1f9c3f187e510321d7485f90a3024608dc1228fe49ddb0a7c6fb495d92ba293a772d045232d378e6f192d495fb0b7c351499b8d46266c57e4e7b842a2e9a157c65b055d31366268a509ceb4f0c866913e948734945214e6f9cde095441b4e6f9cde398411f8e4c9cdf08f412b8ef0903b465c69c820686d720741b54e1b842a083454f49f1945e083c4f84e098dd2459a6bac40d09060a348ea495d92ba4bf452a4d71890646fa15cc2e705ca0ae48d384de9a47167c15d81ea894b39c425249f39462083c4f9485590ba083c42a4d0b940e083c4f44cc78a8a2eea626c5d30436250a5c6cc4d171a2c2a639cebd1cba090c73d4c4d843608645034c43842a2f4a61ec6b10bf530d631592288f1b465c9c2878c9287250c5184c338a3e4a0a614c20f12e91e362d6820288730a3450a40e5887203943c64c1585da07da5fbc08b03ed2eee01f92789767101c59e4bb18d6611da5c6c21514292dfe5398219042a2f425b7d1970b592da61708b7e969f039423b4b37893a137a597c4df15b3127422a499187e22eca28cc52f0a3124be10c820d125d263e10c88ec928708645d44937974e11fc5d1492f842a2aa248cc3f114b123662e28098916b4e2c0fb480b8b864e9a3c6c62908ed0fd6048847d07ea47a4929478582ea12dc27d43ef87de202a144c28915d11c5e0bc930e8b4b18d498644a5894a3c6228cc1e12109128616b822123ce486c8c841c9808e0724030442f8b3a12841c9407d80fa0ee40528d6887b315bc98243d1a58e285c1c7407380e60f441c7433b8a5214842c1433389424622184c5a103e50c160de81b9009e081203ec07d1a460c147268e7b06be073401b90971a410c1603e83b3074e0c14184836f1ce50c261d9807d1ced0c1673a8e731cee032695a83cd064a003c008926d069901f61d980c9002201f49df837506e23dea03ec30500fa111c7748eeb001a34ea182c30900fa111c18280c900220ecc0c1825925921cbc39a87b310060f6405a85e311b20cec199842e87b31e147c4433b8a76178c2d28ad0861301f4223844d1f2a3e440068d7880fb032400883b307763e2c1848f990a96112c1928d751f2601f47c7430987762462064c0a507b1003605a8309006a) (ReplayFast.packedGroup 6 0xc2c00f830d1fb60994291852b00d2065c2c48f8f0cf6219c19488651f9e215c1f74197861a0c2c03481c1003e0c3c7f192e7074e385c3568dc306223fcc01280170116046409a8fbd1d3a02d4906853f04a61caa0c9c1c1061a0c2c00f8d9f1fb601240e8920d1e9a00c40c1c54f068501a6185801f1b3e0c3c7f18265004a005c05680a51fd6385c045819711fe10741bd906f1205007e1f7801f04ca23ec00f82650326211403482d1034e233a034c069004a0c2c00b830f0305069e00f8265032601a40128017011607bc6e241938326007c132830f1772136c48189070dba05ec25984f90fc61f3c0d388cf21f237120d3d0d111fe065e7e78dc48327007c132890d00d2064c0e0819705ba227a0cbccc71e09060e7e4808b082501a600f826511f6007c1328069108a0c3c0c181971e4a0e846f641978a8a007c0c981c11775060e1858311026a1142034c025002e0c3c08c819700d2022c0c141978232064c0e0801f004a005c04580a5198e37b20c9c01f04ca085443041899e0a07346c841839b620e8468a406984ca007c47d404b877238b200fc01f061a0c2c90687d300961d9c03483591aae069c39d872f253101a6025876706160c34906818900d2074c7d5818310b10626025830d1e9e0c3c800830b241a15143e982650a4614ac2c185d325ce164c1cf928d253101a6185830d241a012c670831120161d9c3e992ef04ca14cc01385230a56193c32890110bc601a412182551efa3f141178231053a0adc2c385db2735012e3e9830b061a0994291852b061e012c0e885870ba64b9c0c48359030a40020c4c30f030a36c2049c593073e16aa025c30b061a48342a287d3003e0994187809306b207348008fab0306216444a8193032e06a46af873510ea1d6c0254183849a3a9a049c30b061a48341878db11b06024c1268d3081270c2c18692e7073e2282025c8590c7215f414a82111159007e186830b003e14ac188825b241a024c6d4804b037a06fc0e88fcf0286360c13f82871146097c19493c31149012e186830b0a66096c013822f241a024c6b5830f1b6215143e982650a4614ac12e804b0486060c6e3409386220c341ac900b0a66096c013822f1efa179c187900100660c2c6ae82650a4614ac0e6809304ba01a412190110307193c2c185d3030a4b9a034c545061a0c3c80082650326065c6af87350c72193c4018068812707342a28311061a0d64805853304b6009c1178f7d0172062418790010066007c180852b037a06fc0e88fcf02863eac13f828704be228c0c98197115a1cbc9e185b50126454c45240698c0a4042025c3111b8202e42f3830f1b620c346d481830a620c043b38d57032e012c39786ed0e761d340348067012a08946b08d1503f20a9493e425d861a210c1ac8f7d1f5609747a7484386160c346b58d8304ba355a0c9c5d3201e164c1cf8192906f11543478450902b0c2c44f8533004e08bc7b982411d391f4e019803f1a911e2e14d822e8ef314f43c547679d9a070c9af471f82862212132c2650cf708541f746458b6e16d4320c8851f9e2442209d3a91c150aa6844831a84cb13dc209857f0b021d9c320894b082a24cc04889510cf6223c0a1817704ca0a1c3b088c684cb050c36b82ef082a24cc274871f0c8a4a2c40a82cd0ea2099449e8761118e03648c886ff043e0aa407c883b11a509961868311241e4cf423a88c701a60594132471f8c2e186c9b6467b83f240ea320c4f308423f3c81d45038d721ac432944138ece140c32083ef0826216c13f88588827104c3b392df104210847e791408c831d9c281857b10e20fbc14688588a070fa418683110a06106c2bd886b10e205e436a87170a9a1f9c4338819241e3c5442d450390de13de10d83ee834f153c0d344ed8d721a4a24cc4b326310fbe0a1903b004e007c01280170a06126447b84ed0cf612c438f88eb02f219043e988df1f1638bc20b815f11ae0fbc27b87e5217e20dc47384dd1086020c0808779059a07da41bc30f06224faa3e9c71f11d619040bc867b096213b424c88f70dc2050c43e87d311ce441498c87a3119a1f8c33282e709f61a4c36a860f11e51f4e0a180250a620c3c18891a923151c7e33d849909ae23da33dc83709db126447b86e1004a005c04582eb09ba1a5c33288cd0e3e23ac320849911ee13741878bb911ce050c43e84b326323cf446f44998cf613b40a1887d093219cc10988ef041a217c2be889c89db384447587d3108612c425a84ec8cf73844475864187d210441fd88ef1c5e237a24cc67b0fa6210c24c88db0b4e23bc26988e71c2223ac3678b45028621f40bc84fb0fc61f943d1880f220a19f446f82cd1f16057c0ab81371c2223ac3e988430932134c47388db028621f4367817909f61f8c3d1910511be19ec2d388ef0b860c3c18683df082e235c1f78f8b02ca1f9c40c808f00f6413c02f885f0afa4204479827d16a2190224cce1111d61b3c3e98843028621f4185830d1ef6239c0bc821309f623bc3f187a311b638c488288df082e235c1f78dc288bf117c24c467b915e23bc708867b07d238bc9b84f3d9f16057c0ab813a9c630c3c717922111bd38be186830f1f0919ee46d867b1c2223ac25f86cf1c5305e427d467b9c2223ac25f86cf168a0c2c18887e5101e4d3c33d4e118fa6210c26c88db0fa6))) (q (q (ReplayFast.packedGroup 6 0x452c92180f302d205942bf926310ad069e0d3808e804f0fbc047807b0962229414a89390dba009c49f828d0326212c12e9383046a25020c9c5330a46137427c4027852a24e4452808f096214cc0138193060208bc45f83c5059e0b6c46882e910950c0614f8c34832724e445284b10a66009c187831112820b741c18929078a22fc89f8231235224d422f884b03260c041f9890088bf04c477643c5870624a40c9827f12020fcc97d42959172023a12ec2dd0c020a3436b830f062205cc9c1838901f2040432a84af126908d608084d11269054613f88c282870d946c44123842e0fba090c2a101e5023e0908123011d04968b883ee81cf0ca4790408f811e048448f847f08fa249447d857b0b02248c10c8862811f0484091849b09ae048407393270246249c49186450d9a132c48d8659011e139c25884d9108e05c4080846108c5023e048808f0c81048e185830d0622048c14a83c5074e117c70a4123861a0c4412e852b074238fc22e8e2681cf0484073823509ae087c47d8481096213642658847124a246c493913f01a222f41f480d905e619640808171024624447e788e3110a248c2db808f0d9a0542091c1710c46036417986590202139c048832908c21c9437f8771105e1f0c3d6871908d63c841e580b90bce2214350814305be4bac0d781232152049401a871488bf117470743c586160c34187831108bd0a561dc839f07890976185830d06223fd422e8fdc846b048412e8531046a120414a80d10c0a238c2cb460589b221222cbc41f1f9e13644288213108114c612e812106160c3404183c50a62181422e85968c0b0c2c18683111c460d5c70a453191fe3f3c47188810426242212ec4cb0242181412e837b078a0c2c186830f046a0ca42988fd68c0b0c2c1868083078a0dec48183290b2f383c1cf8e2689370bbc17a871e878b0c3418783111c3e117471541219f12048214ac4d910a508d626c8844832715ec2c0893d042e219a090c5330a46048411a84f9024208d44a082cd0962064c49c84d90996212c48b893509360404494837b20a243b20c9c0e7024208d41f7821f06160c444528193269e24d44a08323227e09fc45f423586160c44347845482430a5449f82351282135c09086d5127108d614a82351096039c10f89170ce624fc299852306160c3c452861505c218046f08fc107423f2a090c2351096135c49c8121122d0a5611a884b01ce12c431c83ef0b2e250426b84d1127224d414a83c48b2f087c4528597227e22fa2cbc6d105be0c3c188822104fe234497591a90ee21db449a8721101e196409182450cf908d607384b109ba136426989411272245c49a88a507de0c3c16e838312520fb41bd92fb046a3c022a7c94f114e0b741f74531877214ae186830f0622406c22e900289f31854895412189a224d408084b106160c3c2858083080e048445282531bc5126e7e788e3110e084c49e40e781ce07da0edc27f03b5125e18683111d0e1174746445f9fc211747eb441386160c341888fbb08ba3eda1e2c92907073f3c107888686030b7c36e817509f61f94895880f0bfa06ba0a8c4e502a21c9c3fa87d108bd0a561858311052a0c04492429587de0fb41bd817502021b7427d87e30f9e0e0c3d1829487070c2c188893f0603183c22a42958936125c353845d078909961bd90ec81cf3e24299852301ce18e4895868f0c29048e0b981010245097626c884c81cf039c895868f0a66148c327861483b712c419181af105620c43aa877323224bac49c84d9109506be32c86d10cf9064e18783112352134c17640e784ba14cc013830f06220a54073822f046246a40c9893f186a3bb40c084de832714cc0138231056a0a941868193035e076c180838304ca38141268dd287070c341878ea3049a3e9a180cf55049a39920edc30b061a3e7c1268e94835f0c2c186830f1caa3c2c78d8ed31bca00f403383a10b2e076c3a3877f241a0c5a0c9c30b061e0c4422e819306023c4472d8f231bd63b5c1ab83a1035e1dd2180c30b061e0c441268dd91d363ab4734826580ce0e8401b85450b2e0c749428776835f1ddc82990f483270c2c18783111f5a3bdc7038f571f46019c1d0859703b60d5c3a181ae81cf0974132829504ba24fc89f88bf10960b34258830b225617f43478941032624e42658917126a196408083ef02e61b4413f81671eba0ee40734193a25613cc3478192852b097429985230266136426984dd225618542fe829504ca250449c89351dda22fc1f7827f06450a5629980271dda08ba132c30d0622099414a824d1ebe11747b04295861a0c44774845d1dc5099618683111cf21174739425da25614cc01385230d1e185412e822f053e03ca12ec5330a460c2c18783110c2a3e3c452826508ba3dc46fe825d1f050996185830d061e3de47b68dfb04bb0e84450416382c61b1a112c62b04e9042608482c2842315141c141ef84aa094c75e419795fa266a025d20b00963f8c1d38e1683270c3c188806989be46a4176404b873e012a00fc30b061e007c7f18265032614ac7fc85930a46160c2e98197038201a46cf8f13006214fc946819483270c2c00f8f13032e15f41328533004e46c47d2864f053a0fbc7fd8815045e150c7b98243115a08440c941a7804a005c04541978616007c6cf8197039a3c4a0cbc86300d3) (ReplayFast.packedGroup 6 0x232435d005011a083c46a48658802089446488b707de0b342bf88bb072e35d446042738802063c0c5827d0afa09cc4358865051a22da435c25b05062192433c2591cd92196464827f11e12186314865282830a0c0a0422590c20894432822510ce0894435890f08064c9c47e486b87e20fdc99388f890cf219c48783fb1239219e1f884071259219649883f11241218e0b884c51fcd2186112840907fa243a38bc43508e90fce10788e8844b0fcc200886107de0234107885511ba23a427485bd05ca0bac46588f51132196c3678225116e06742be88f0844b023417a818f0316169411288e111e211fc30d90fb0e2d218643083f290ab02340fc820d10a91d063a0826490c310044a686e91b0a0fba42fc71f01dd217602a8d368aeb15d42b4853690b7083c4fb48599e12091476f4857814200a2429c2cb02da07f48ae413b89a604ea428c43523ee134482c484d87560c52425cf131a9200cc79b8849830a3c921c5ca7b15fe2c0c574838b1609211e85d91a8908b1b342d391ee9087132c283815523ed210601780608ab315648ed483b887e17bc0624831851a4c749204017802e46e21ecc01707b1146600b851889c3005c2704159802e0562415c01718a1199e00b86669043005c9eb410f802e043a083c017020d205600b9102901b005c88b47f5802e4c123ecc01722fd1f4e00b935c8b8f005c2e347c3802e429a3d6c01726891dd600b92348e8f005c59f45cd802e17323a1c01722691cae00b90848e4f005c86c465f802e197a392c01720951c7e00b90488e2b005c8264029802e00a229bc0170a6d10f620a843d150d0fb63b7876b0eaa1d741f643d18b5a0f445bb933e8dff49346f946ed8bea127c22246ad802e19242cf81588a1f19dc28746a183fe07ca188c03b02c71794188416182c2058a24dc521093506be16f81ae84cb12e4132469585ce473233dc2cd1cdd0e661f483988c8b0e843ec46418cc64e4a311c03f2531181669692668357027c0d542278302089a0d3c47d034d13ae01b869487bb13ac1ee40c986de0322089c113192d179e0898ccc8b6f044c63145b3822633ca2cbc1131975153e0898cb68a67044c6534531822631fa295c11319e914960898cee8a47044c67b44f98226336a27bc11319e113d600b81f9011a450a24dc52926e511a62408468844f089c9924499851a2efa24bc4bf1ac91246179916888d70b3c4d5446381424eea22fca1721951006046820f042623b21e5c4cd223d082614d820886571ba490a4225831e062c14e82248557044c66142178216134c8bd413b821605f409d4209831e062c139410981c247e2046c08d021208242008461084102360848463011a117c1fd846a811b063424883cb042e217408483cb24761afc76588b7021248ec0c5818d21aa0f2c23188ed031e1aec100815f0596232c36c9361113208847a8827d05e6059404685b30d7e05e427182a111e218743ac832b055623948b491f711c10f2e23182170212086c0c6846b08c221b41e58491859a07c21e5c09102f2062c0c6923b04021afc2d986bb02be059476588c523e61b7417787d525f61dc425887ab07960f24193837908f212b449d89470c460364248446b8412062c0c690d51261118e200810908c2252410d88e888c3062c0c690d4842f04240c5818d21aa085c10a88ec842f085c4c7445f88020424104841107fa24b2209c65b09720dec8c642098146173c1044401821248ec1f986b522ce25340c6927a821304241f9d3bd129904261f98401111604242588e088803042425883f30802220c25f84b311262224370898c88030424175841311250426084887907e60fbc16682eb112621cc22f865b10f605dc200876d101e442c448922711164bec206857b10fd117e43d818b051a09fc448882110ed06be25e81ae882712fc441440190f60b740c7818b104a09f413f827310ed04260c7818d05ca04221f9c88d043621ea1f7c18d03e10fb6292826286c3173c9c2430d802e4b02185d2ef061a0c2c1b083571b4d0fae2068b90878b0b744e24383802e19a4336935c8623090c6b9430f861e0d7c1b39006861f36ec1ad8daa861b0c2c6cc835b1b390c2e1af836706ca3f62180c2d9161d0ba60ba84c1080e020c8274295925e27f212ec943042a313211ac5410635076e8cd815f1075069e2de936883271b5427a41698cca0b9c8934151a04638cc7f483a71c3904961f6849882470b5425b8c54811f1ecc4068ad0804f392c73182431cd5007e16e828d0fa9005e00b801e804b36e43f24017802e0c2c1888450802f3e2414a81251216009c047830d002e241c45383ef034e04d422f84dd09a644ac461894f0a9e25142fe81db0826125c1ab82411dfd005e00b82951f120494485802708fa0fbc091802507d238bc1f54123913e0a2c2be8860804b12c41f786dd02f613ec3f78773113e4bec920937f09ba243200bcf89024a009c00b847d09ee242200bc2951296048c14a81251296109414a8f89024a242c1508907114e009c0478025002e247c20082350116117c0a883ee824b0a54092808f02d2252c12e8025002e064c045425d8b02048e091886a824b05a47c48027011e11fc27b89510b0222b44378025002e248c045840709ba04944a94235861a0c447d4845d1f6105a60478025002e022c095813107de)) (q (ReplayFast.packedGroup 6 0x29ec5778b0716120494581483785ce433441b492d925a09fc5af4d31851a0a0c5a54d2da0fa16a268fc35f1f3d346645b84768597078c1654d1185ce07aa67bca4f23aa28c267ac0bf02d933ce5d58601175933c6372865297c7282c16e8a54938728f450d8a25147e067450348bd81c242d436088bc932f265c4e18b0905aa2dea4e1c9c305b62bda4cbc9a51386265a5f0cb1117c22e045f1819d16b533be1d38f26888708ac221822c99c3347c7478f0504823da25b4c6cb0c0218fa180c30115dd11ae2358b6899b72c045878265160d3336297859f16ee1b1a661c71508ed2b063a18ac099770fbc406864f224d32de65b8d11073e346265bc3b9074236ca376c6ed08b1329e4bf8aff05be2c7a24fc49f08a90096367802509f5325e40a86c689df13bc3634c7f901a227a639c0e10e2d318e30084832542007a34bc6e10d2d316615b822c98ab419c151407780ee0e3a628c5710a6d288e5118d590386352a626c2b71175305e6c181cd1df10a46145829104bd254e35c8952972b305c5ca836706ba3f1260bcd8d1f9a0d7c7e14941a70e4d5c3a145a5a18625021f9c3f30b492efe1a880ee977712cc2608960942312fc5084bb994ca12ec4b14a11898a258a506ca0b140a283450989e9024a284245ec8bd271e14da4aec95d14610a2617b816c85030a04144435180aa03841a840bd817a1152501ca031e3a3cb41af8d46972b36241ad8d9094074f041b3835b1a85214e1c88b56834f283c50189e91426069c506428990a6097c14882888ddb1bb422a4b778aa618da5a8c8e9094a0d949614b4582ca09b41034b3fa34a4172599c0a323562c762129200962b4b0c474836506ce12948b1930095fb18bc13d4ae78daa44cc90f4ad1a30e4172560c5a30a6d288e0e681c71d9d27f621d84de93ef19b4334857493bb229c85b49c5a26e488a467ca290cb629c2392c557119e1c924bbc5410a8a25dc79f48b98a8e1a1445c4931859619a449849bd8a8e22bc30a49ab80de0f9a4cdcc6f094a0d64961498f915e22dc22a498d8d7e1ad4329489d8aaa4e3a318c2f70d8e227431849538b4620824a8c669059519be33792cc929f2e7c57f86011739252e3008a0a929321741a7468d8d0e1a324a3c62f0d8d251602781bc92873bec76e82451c9d250609680c0927f1b7c456493d8b8a07e404682fb0dca1fd436348a1914206f249dc26f0d8d18c6334853689df13bc31885369273052417440818c3a0a0c04049359eea090474f48e998e623a499a8f3892670fec5d049318cda14da220c667088124be20f830a8d1b1a34363490da74a3aba319cdd11bb60e7c6ea45598ab20d32317c6330c5e14da256c10f095916762ce86c686c704fc95c4355921a0d8c6c483551b0d0d8e1ae83631f6d24b65a48283173924a640a8696924f16b45ab492587de1b843ec86928f77157c3dd49238dbe1a4a392c1bd020e1c940b64921947a11fc51a491f826204ac0b6491d83a244ba48dca1708410fae5cc840707d5245e97d8afe922305f458e490f9f3a096474048f391e63f4a486cfc31b1a0d647dc490b8fea1c9a484c40d1611241e1288f0882cf040432c81669207197c34849018e3e420247fc44b08e91c26143825e819b03340c844a78cce129a042c6b30d7e177a01ac03521d61c2404248fd8b264a2247dc59116d6120455c48f9841a085453d41d78a8600ec0eb450fa11a143a47bc53f0a863b0a44ac20f17292236446825e82b3056444a48f5a0ba2e3c10348f384b23a2a478c2591fa923be452822e85830b040f548ed841a085455148eb85ee0e0c363488d911a120c2408b3291d331cc12c82411f290436088810d0051239e23e8b0491cb170c9b548e39b220d647e248e181c6031246fc2f901be05b246ec61725a5236e14e8b0c91af1b540bc805f1ae1216607090808fdb1fb442c8e5083d307a408891c291ab0ad486648d38dc646ba28dc4e905e6120406c851b234523462a292f4919f014c027816c919b030c2fc92bc919715048ac4223848a088a464c27f0fa9231e05180b6918b09642f948c387220e3c2ce84aa918307fc9d048538502280c12f8287140d056e0ad885290bb056c42e455982b61562356c15b0d5922fe0ad9244917b056c9a048bb82b6316245cc15b23a122de0ad9342915f056c98d48ad82b64e6a453c15b205922960ad91d6817b056c05e48a382b6288a414c15b105122860ad9118913f056c86b472782b61c9a324c15b0c9122760ad90a08d8f056c363416d82b605b244cc0ff0cb6059a44ac7f50ca5224e0ad885d069921ce4ee8872912317a430a488f85be4bea446cb1908fe2c52445c5210b091bee01881c50df522262a090e88e0300c40e28700910f00c490990cf110522161b28cc6910700c402381c500c1035e0e880d6910315541a8487f8aae161a43ec4b512c121ee2a1824315cd05ee0bd847f0c3620c2078c27d01e121e6560820f174d21de0bb82fe90eb295425a8a4c90e721c44e284b5137921c625b84c3182d21be382884090db1d0c2ef486b82021394048906304c9219616990a490ab4e6412c8e7c8e5b12fc97d4401841e08544fd43f3976e419a139c37120e24e5a112c5470c9e1cb2104c08d041e226442a84010afa10042bf808d0412083c47842098412219430e840104e60894435839707e6) (ReplayFast.packedGroup 6 0x465c5174ead84d60adc3634ea79d0a09647e04b27964e3c3a751c2f70455043e08784ae9d3b077c6ae4a2f945e0d82360c6b30d813a6e6b58f7306b23df274bc46b24c93a360e8887e88d7285c235409fa356027c051834a9d070294697446b88d6158428e92e09b47082442f4d699b46090c6b44e81904242d260ecc1d0976312a73ec1c70386351a73bc1bf2601016602c80289cd3285c14a4b6f96de49da5e3cbc704a608ec73b4d5d89ea08025fcce6908122fe205ec0bd1ab939e671c80a51b7539ce044885e9cdf461c1004dab9e0a17cc7de4a2f8b5a4392351c6a3145d2d1e50b92c70d35242e019803d1a3906b60c681ad03fe242a59ecb0904362cf2578cb2304362c024c8c087011200a24acc087011225624bfcb1b04362bfa4acc17d10bd04960928b0092372bc457f82d112fd215e48d82948c5f0b3c4ac43df8c5e3992050c3e107be02845a346a3843208545cd446b942e15842fb9193040106fe6d58407132106ee0df829d03750afe1b2835f1ed909a6134826b057e05840b64301847a39620cbc3010d46065c2354301832e0c04351409d813a215a736d14b093e137a735cb01133e0b545ba4993859e264a734cd25207e2f7a5dccbbb1771399688882a28d831b0423b4e6384a609547504e5b9e1e3d2c0e28d9c9c0b3bf47b282431f810afe0b682bf1c09395600d92be9a9f4f0c83582a29a771acc35c86bf09dd08fe6a7823f1a752ece358850696432c845d9823f1dd52ece7ca823b1e712c867ea8f6904863c12479cd9907fa272a360c6b90d7e1b042774289851208ba41ec8f3164116ae2d5883c91e710245d945ab91e63ccc12b8e5886330c642d54e4b940a255c1688a069c8f083c4aa44af8cce12ba71fc08312b53846201840d149d35f60c086e90a0d266636a89989147228c6be8e109c67197c3494e318dc224a202cc71f00b1388e317908a9a632eac6988b009c23228c7084e1786920d2c29392b29c1705dc8c04929841224a26bfc815211d2e465c8820f155d189e3138e169abf28e416e8a709aaf0af47114ca78dca082447588ba97c7166485749ab80d626aa4dcc9b9194d0ea66af83a9075640c218cd07d06312d3e5f18a3085af281c51282d7147d246648c908690fb130c43e46138c1a184c29b446f88aa11bc70542338466496c5a74d19a18a2b024f8cd5713e1216e42d8a34913b227429b88211a3135d62e28d74926724cc04542c792a207b41634d7d83ca14da68fcd7f1a3e35f2471c8e31f7927fe51e820f13fd24ce03781e70b450ece1d989329c5f072c0e78d469c5b19bc26f4d2d8a7a34b418d4479a0ce11e221bc43708a9143e29f850f032938ae5378a39051a284a48cd30b1231389e92c8194945f28bc10d8a449c47167c3384d8581c2419c9c781bc8d5b0634356452d8a5a3612507ca0f04be11fc5094e1f8aaa252270ec3e50142460a70dc8a70a6d38662a4912e9c2f18a41a74e11a33a14da705c45508b211b41eb43058aae0c12704c013064909d631782748b0b151c2c24e078b36167c3244609976e0dda23cd2dd08f1180e30485110c05157e835904508e611d42af92dc9aff0d941ab8d7e921f243c7794e0599ea08c2700c5c707bd26e64dc8b9f05c226726edc2411ec9009e0138ddb048209647a94dc79f263aec1208f34986348ac6e349b985ba0b6c4dc4bc79ece090474548f384aa2f1a41ec8f31e050ec6866867a873320f41cc83b09323102461843b3880e26421d8c3b11ffa0ecc70c4dfb9bf2090c70e4df19c8e38046f84b279fe2090c7b743c5878a2c044c082df164d1fb63f6825504763dda3f6cf19047e3b8233dc67b0fd90f161e28bad05c2267a1e2c2db078904de0ae81369be7043c2574de58262424a67ac0bb19e9378635c8d6c9bb73b4476d490d80fa24d2319c633121a0e9c1dc8e969bab07cc6e281f68c234c44176442988aa1164308849d0851374e9c085ef051302fc05d82890459374626f87449b8f358c17643878c221154297838708892b6656c84588b3b4d6445745998b3216726d5cdab08220fec602452d880e14b2596d3a31659228645688a09b8b077417649fd93fa11526e1d31104612c865918411164136e690384de9b67055c1f3494785f2251a6d8cee5240108a611484549ae307846b84dab98060ff460c4da9a58e045493b4da7a552088a445c5291115367e21d84a68ddb1bb444f4d99939a0fec4ef4d918b8e0f926c4c5cd040d36165288411149d35d60d987469ae306d429b4cc588b21154265844490133b84729823d1df91be640486f924b904de0aa813691d71b944754c5986be4a0246bc40d11ad21c62608870908b12e44224017a476005a28cc51f0a31118623088148e571314662449b8a5e126a2fbc2090e5507a62fb8c588137026c0f44d65807e484a6b0c3fd22dd06ae06e81aa8d031b2c3404cc585b23312499c933174d27ce70d89f2890b094c12a8e82875b12147fc8e41075a409a560c209158124de49b8baa9abf3fe47f583af1fed357622a845909a611126acd09303e5355e10682151539352e10a8b909297294c4a58a549a932a8c2a68aaa9a8736ec0e68f2e97ab42643678bd4938b27142c442919a863524146829114a53526518828f1755350e5058291160134de0f9931103d52d7e6c081cd1de90e263658388824b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64439b877f21d60d4c01d8f6b2306427c503870b0b8a35d40ed80b1018e2812385cc0710fe3ddc29c8da085270bf414945458cf639fc6bc85451ed63bc40e68a0903a23d8c17e8afe8a8b3bc46bc81cd03221cdc382877f0a8a3ddc1b8870b1f01151677885451b4342c47ca40c785a2031a6cdc3651f29366624e92c692af255c17082df140d255e4ab82dd12b5364657791fd160d362633091ac8ad70fbc36f856b0aee38ca4edc9db20a935de1f7895889db1acc2764d5f8d121a0c4578e1a9aaf0bac6aac4dd2236452a6a9d14d224d1c5673187149a9b14fc7134c078a9221fa249c4e709ca301a144cf491d8a090c7a0427b84f6124a134c26905113516290851d1caa4af26a0c13f245647b268cd19726551eee0e887ba8a0f36b4491835f06ca3f5c1d38e0e8a0b141428386e9083d345e20e83c7083d05168aa81449a1b41848db4d0b86f63582666c2e52315330e66186d92605330e53686d314dd186601c861923a532de0f988b503c60bb2626cfef1fbe0e8c7f64621876a188261ed025204d24ae2aa83731255210e26584351086141c35c92fe97bf1b1c13588be848b09148cf4bd797be0ff45eb497192e2083c4cf4ab3931e331244ac895156503160af80c4945343dc0c0885d145129661a38870945310640c09155069524ee8cb85cf127527ee5148a5913f64c6453249e18d6630f238acea71df909ee13d89e0817b116448f871501792f1e4528d570d8d2efe56c92c68be311b42ae85f10c6d2dc635a86bb0d2526a673e8d549327199437186929237246c11fc23f05b6264a491ccb713510b061488cf682c31994491407580ea05842cf82c090ab21547cd8f3f04823b0a4bbc97721a5283694f906888f7208423d40bf8bde02fa473c09f168d08fe9d9899c847708fc11d82551af1221e925830a9017376c77e4709876a0842376c27f051a2dc2360c70915d5128e6a28d4c871f0ddc2aa838e80ef128c03b430d861a248a24fc64f0dd911167838fbf1b2a221c7a3443b9aee35341218dc88853239c57f438787760e9480f4351a6224a4469b41a7834e2822180ca530902292a15acbc71dce0c04781427b89e61b0424940c582ca031404e412583ca07c2083c1250af615fc08386e1088a1152083c1070546419c31a92ed22724c9c1a88458820f0a8c06f8455024a111435a810704f6461c8a5919b05d909ee092808501be0ddc8a58bb705da09ec98882b5070d041e104812508aa0a8c22286b50ae2021499384590852471c0d990cd1cca07dc0f88d710876041c26f4429824a15c42b2914d010a037c22a81f706ee2edc13d918722964cec2148932888b15c42b280850bbe42542df933b0c1239921c7cbbf06ed045684d826b0229049622c8455093e1b8432084dd0af6049494b857f0bb60dcc1519243131e419c222412588aa127c0b490cd0dc2190433984170836174c1a982090af615fc2b885db06e61f641519243131e419c363826f128e111428c858f00420e3c81a8125094a27cc696885502a1049650682150249127e22c841b07d209f41a982090af615fc2b285710bb617741b982a321ee490c4c79067230e037c29b8e6d11be452c363816f165e127c13581e103ca0bb40cb867b1b5631345074429801e0044009888108524f9a21bcec71a82070c6a943878ae215948a68455252e424c1c38437086a0cfc68c438788b22204405905f279a0e1c374849f8aca15c44fe84df093e2b02631c0a51c29313610682151a922a9a4d4cda11b360e9c6864363a0ce0d8a4d2c1a9232d23be3b283d68fdb1fb470248c39bd238f412c8dd687af3a8c477435186a2452c1eb44a9918612a24a2d15b128a080a4d0c9a9134a11fc4d04c499c5a0bb2005c00b1b81309e7218dff048637b260ec4e309ce13a46134b5f9c5e2d7a49cc9390a152a2e1068aaa94ff037c8a54a118c9e455a4f2cdbf014a38f2439cd5f142520b60bc8b088f430854584467f942227944b446698cd221cc4df89e3097227621dfc3bf0cfe1e8441649e5898229c247cc8f91a1523864f28b00887f02946eb41078112021c0838029087e2382054c0a91cf127961078a7e93472a2c1078b0e92a722041bb434186823642487c9a50966268a45cc705000e0182438c82113c919a64388c1c858f19a4163479d84123622392c6b1121d146610485188bc7062c39242bb8bc61e720adc2f702b50ae615d82b88b4b1afc4a9459b8b363332094c1290b4912f634588b882cf12f40b3486b82e221aa573c28d18c5243e35d8c4c920f120c57348f38ada14da242cd99082223ca13cc27902ca480a054c0ad0152345a238c47102d902fe117822d017e443209bc1372295092e27a82498b9a0812123c485048e09244838e508493092c1248e60890b243c2428efb04ae393a4f0c9e1097631224edc37307cd1b0626084b313b5093666187150d81091e1268247049e3a4a67ac1dd052923c667a822a83df23c40f793371cb930769c48c1c91e33a3c4788f049d83319c55c8d1ba5864de44744d09975a086c6104d07815a02a46848d0704b2346a38dc71b1d813b2e8c383e69a4b086c8fd4c438cf62e321f1c96312ce11fc4af40a187c62edc0504bf99a4a2fe2373c6e7188629d257ad1870409244e57a891316093abe10d899e87bf0f7c15149518bee08040af8950945f) (ReplayFast.packedGroup 6 0x405c1ce902a8287238c0a1835f06ae361a0a1c1431f6d029e2e192011c3900de4c98e85006e458c74580ad1a4d00de6e78d271ca23a4486f8037014e3a2a01bce51039a264c74283750e661ff439787831d22394429f80371d0e032483a8e88806f1cdc3828e51006e316474749939a4e39440e688851d1d26062a4855506e2161a161c2e7132505ae0ee82c302be05aa2e8c197059a17424b7c375171d2566327939e8ba315440f8812503ba1742496c5c523d524a69bd842491fb003c00c885e8e9f150c12c874e8df714fc37d409d813a0f8245cc5dd0bb626f23e1c1910bde08949c080970d121a0c36387c313b9228e3478224848b19e41224711879a42ea153c47f175d0916153824485c710740838420817b1c448364073826201bc24e925f00e614bc05e424585c6091244ac0b514192136556820d147d20d610a8e468f53406481783a71c79181e29d8607229220d2186c60f061917562ea8e59005e351a17cc2f90c6a20a21f5ce310ae6357c1f5474f8076075c92388b90e6d1d2e45a808a8e4b00c40e681948d7b1bbc3d9833706f610aa357d297045d188695d906889e31cdc01d825909e111061d5862085f714a435742cb8a6a110211fc6e3047d064635f8190820b036c082411182220b2a124c6bd0e4906de0de85290316147412481b6835b0bec0d643198a7a0c62125c20904951abe2908d9e888314a422043eb87de38ca0c6c18d1ae10bde20483f117d50bce30792b0847f198c93840f9957227c42be80f9047e213455b423f847e03e4107896f09b6260455e423f957227c446c86e90bbe10645c880f9041208fc10788fd01062ac455a8abd09760dec1628a990e9e46548fe42c58ae60bdc1738169125204946af423f930203e63a580f917320bcc41c8b9e81f3440455c89f111b20b1410486d5172203e45cf903707d503e63708d57133a15cc2b380f90a160b3411f90f7114503e607c80ff16e60b9c45143eb93021d2c88082c5169224b41798b9902f2187436783eb172212fc27d87e7092b20645b442f393e22ae42be898122021b2c55c8b9112b22e5c25c865909ca1ba454e82f5242a0e5c1f48b930b7a44141bd87a50f521f4417986af092a2d2430d842720d622524c0cab9109a2adc5c886e9058a0b7436891651302083c0bb88fd12de2ad40418166930327c455c86010afa44024accab912af1ba443f48fd841e29f41078ab913e223f42be8aba91fb083c47e8839157923f655c8177041e2e443748601266225bc26288fc91e70b7c36b88f325d523f616f86d7051a4904479c3890ede1a9498f487f89964472426c2c513e22ae43a588d922020a3455c820f109a2af49e58d5707d225bc8ec8aae909b083c14686dd0c02007c0bd83230ede225455a88190c022bec547861d0c7d1d2e4f8857d15711c2e58c83fb16250bce17986cb0c3a1aba384ca09041a29f236dc5ad03e519d698080ad258518b62bc88f28c47255c51f8a1905b625a22aec47708ea15741a645d5806200ec69745bb8b761b6c3688c208b772ea43668bac8b5f07dc68881f28abf42b441545459a6a15140528ddc8a8b398469a85451d42458c0568eb88a8b34d42a283651d79151669a81cd198d014e1ba807c809f490c849804f00a6247a087c01100de043a28acac7041e2eb2220c62d088112ce1fb840d165511ce2e48d8888e3424c8c14433a4de40a21aec78716d611fc2c8434395fe085450441b18362388a19cc17d062b08240438e7285fb05f410491291ce604da14cce7717190a4e1498a710972293a149c4b310e909a60be820912b243ba0fdc09f2401076e23886c683b3229413441918d6609ac1eb416ba38a209a063ce6b018e26541678980818f0b4416d8af2816309c40e940959a7611ca049c2fb1a32027c45b855e80fb074460340659af201940568f8c80cb02c47a18ef103863e6c032872f0c4634847bb91631c0501960498f8700fa3bc47cd853f01623d0c0e190530e761ecc04a8f81019249841e68f771ea600fc2ca806503b2380c0028009218a0dcc1a1848d1c2e145422d84331f2212743848f9881273e6c0c88e0301260e7c8b18f768127064470180b11e863bc40e191631eee0c546cd8d7880fb3bc47cd853f01623d0c0e180931c0601f469087330ffa031c47e8f86818f3bc47cd80b11e86070c0498e031a421cbc37781fb1ea649842d68f8107820ce40638d78812735e40588f4322c63ddc7cd804701263e041ac816a81273bc40588f4322c63ddc31187330ffa07ec7a98f9b0a7e49847c38213012502c60588e03032302946bc40c786be3e52058cd79018e02c40c88f8082d73bc40e6816a8323012477881cd1f3605ae29f92728163031c77881cd01620dcc1b88f8d1eee21347cd40b180ae02c42ab834f02d607440c840c781620d4c0638f8103b607440b5cbb702d6156c0f6820483b7031c7c080570aae0d4c1a780b1032341e40f68e968163155c7788cbf197a3dac73f867b0a8a0d4c6bc81cd03221cdc39a87330efe1d6c3a587fd018e3e0402b834f016207447b1907905fa0a4c93282990c3a07e410e80ad0da63e348b1892b1f3625dc7bb8f870baa42c42d786750b7502c62a283531af2031c7c080570cf639fc77881cd1ed62edc0b5855b0162466c0448e4a818f0d641ae8f7722c63e32058cef1039a)) (q (ReplayFast.packedGroup 6 0x8848c8809300ba082434e86a50caa197417f826117562e945d1819b0a3205042e286e10ae613ba0a0c05d0336465c5d08093038207e45d48d610fee0de439f83530282107c2848ba6863308848c882d501fe017415691e70562075434e86a505fe09845d28ba30336080c35f91b4860b088402e81f90eae1d4c3a887ab0ebe1dac15691e70562075437c869d0d4e285c17f8ba11ac202445d483c90b8a0fa49e543019b6a098c5d5869f26c50b0607982a101250a1604982850242308a152c093053a03ca142cbad02e60b5407f86d7051a0bfc3b7876b0eaa1d741428b67052340dc049428580ba088491c82ad0336075486a8d0884eb2d2c10d8b6284e335845d0425d8e2e2d1a0daceaf138106361908042828b008474e40eb9bce2c8a071c2db059e270487c8b86812709740498639229e03ac0a280e300ba063420e9094831b01748cb85c50366024c0c680eb028a352c0718e7b01e609f410a817911ae10342a683271b0a2e8a0c6c0eb028a038c0498639149e2904241840d058201742e28b4f0d2a355c06340eb81c6017404986390d6603ac52781b5050a063423f8a4b216a41141518b3e836b017407580e3012603cc3708a55149e28c431c827d031a282c4a5847f0646292c57d8a4c81d70854049863901e60a8c35986e1175a038c73d80930c7206d424189371a962bec0758b3b174a2c041d9914b19e647844cf41b58dc22eb48d880e31cf6024c53f899f26b62c020c6ca4f02f21b8452a8a310d6225741648a2705a6219467b93ab096221d470890870ede358c6b68a41118e1efc2138a4b064e11920adc4c3111d0516921805d0b8a024c31c82090ae215940a2851901e614dc45283de828b017484a84170b8a0dd41b983e90aca15c41a985d302b606d40c681451f6a360c7d280330632163c2c993471f5d05160a28092831b024c31c8291031906d62e2820920ce11e44a281e11041063607180930c7224dc0bb8215149e1534525415ba48601742e285650ae2425404986390412056c457853703c2251413788291171056e02e909506ea105c17180e380ba1ba4071810388364252071c39700ba024c31c810301c6056c99582851a9606d4049863901c60a8a0adc549226e2b42071c15b01c61b0a0add24300ba0824049863902b60a9437485c505224d3499581031a9622ec0c681b50a9244dc13a41b59a3e305a0c6d24300ba1714374815b054a22ec049863926562d144e285470a92419c921805d0dd21714559415b820601742e292f923360594361410380ba17140818a2703ba080c182805d0b8a466c0b2815702be0774235820314821ba410481b502b61ae431885470a9207c450582b71335056e0da83dd04e2056a081c10312ae29320a2c6390521040e1528a4901220174518817714821ba40498639020605141428a1d0a36292c0c0850509624cac95c8427266645943eb80c70ee64eaa0a2c05d091a0a945248a410dd21714049863904124d342f4932b028a16244a3883921cd051602e86e90b8a024c31c8549028a18d41808a4b06523c7c1088fda828b490c24682a50d8e20e4338409380ba051412e857b0126490c1e3818d14621b440bb814504ba158c2b786e500ba1714104894503aa1ab40f081dd07b224f4513866705a629348c7875d0ed60bfc13e8652831b051412e857b08660174049c6e50126425496f841c812715bc10485630dca171445686670af6285c8cb8b4701260632219d243042a017412e85c5028a158c4a281dd16ea15bc10481e1127a199c5d287d30bea0f645a586ad078e4f0c6788ba304fa128458043c7878e2eb410a8a54878f051402e820904ba17142b78563101a24f449f81e11289051652982151755039e473841c80bb10cc504805d13e615fc0a2897102e6039c43c818110720e5c282851509622384146860111e5039e0a2897113e615fc07c8a0900ba08244f880990906039c28a8a050c2e126447040e793e615fc07c8a0901ce01720a2c9f30afe03e402e8a09078e355c43c851501cf2b9c470405d80ba25c41e38879141208244f989f10132039c2de8a05216a2e8c30d857f028a03e22dec9f313e201744b883c710f2282430b857f01f2355c0a2ca19120d039e193805d12e20f1c43c8a090daa05f44f9857f01f2120c90f87e70f7e455437e8ba323422d2a02ec0e7064e283407c8171153e28242e989f30382051443c86d50906487c20691bf0fce1f8c02e87910f460da4790821117423cb479b83cd109105160738a0d03020e5c0a240e7941a03e40b88a0913e627c404c85bd0c2e1acc2ef83e901ce2e8c0708635151e1b0c43c4a8f9a624b4a073c4e713e627c404c86b30bbe0fa430b8a0d01f22a7c17a8a09151e21e443f8839072e2e9428a8ba10cb21b2c0734a8f93e6282450680f913e2026435986170412241c2fe9313175a0b1432088e116ea048c5d245bd941a03e454f8a09041227cc4f88099140a145436585bd10f2120c90f87e7103242d45d19231143333cc58045bda4860bd4374887f216a0e5c2ef86c709262e8c5d083e90caa186c073c5bd2376039a506c57f13e528264f88ac4940b490c3708c9693e310cc2be89f2932b490c2b382090dc220a41f5465fa486159c10482250bde197c3708743058a2f7a4c9c60f08b1238e0ee92a4888348540df439d8882) (ReplayFast.packedGroup 6 0x1cf236dc0c90db61e6e90486b310851b6e11f800500f6148c36d84190f36139c3e18c0f181619dc265821919f632ac4098d208f87020c4eb85a713a91e6e267817f1766358a249c4e909ca139c271879b092630e461284191876169c0418c3f1aae27423cdc0c925711dee604873d8106274a322c435181d132621a8c1c8863148c651800506fe332c02e8431199e0eec669807b1b3207ca218c4e50c4232421bfc005074e017219ec4e509ce138c6048435182108d627484e7067900160028d0080cf019c27484e5074a4f1c264400598da0014672802d89d2139c271835f27a100160028cd5019233b46368067000a335429184e909ca00b41bf879b0f721f6c9ea8cfd046a327a016c02d0a4613941d28d05195a327c2238259112a33f211ac4c9088e3412002c0050a46150401c8d01086233b411a8ce50c8a31b467e8365224508d629184e709c60d5c19782348c8b13a42728555079a31b41a483650c3310d45f34005800a0dd466a803906e633941a98523046a1ddc37787d6800b0dd400245138776131a002c35309d2139c1b9800519a231746648049066e1e243e484e709c6121a002c3730a4614ec1a984e509c600e43e183b90e7a19143be87db000a33643e984c7082a338c24e8c10800b0d4c01c873d0ef61ff43bb86ef0a4614ec32283b90f8613a42738337066a1c9c002851318c2186483f883f023219cc63587d3082a2cda3faccab088e32a23ebc72718d91f4e27484e509ce2ffc21a8c008f870d4c2918039224633f439e87770dde1f0c1b98cdc8f871c9c63247bf99a21d8e1af8c5c8ebf000419b44c989ca138c1d284c888630e84870879508611d6632982090fe91d5e39c87de8803100451c820d154d16369e480b50b191d4e1cf805c8ea31ee49e445238a4632ba39ec53d256d1c9e27484e700920d6419b45238a46335c63881cd110a340a1bec39f06f9148e291872722c63222393c0a518e1024e508868b01251c4e33b887a8df3461c1f244f594fe0a8a0b6c20909ea077c0b646c7a2e61b0a35cd27b03e51ab647d88e88d4b136434fc339236d05b638f816c8d3b45448a5468d80960172338c17102cd197646c85de8cab030402e4649877201722fac6cd242d178e1208cb28487250c121854504820192121c24310cd0fae92183ea8b93490c3e145bda48622e2039d24300e5076e92181da8b77490c6af4095a48602522dcd243145116769218bde83b3490c0ec459ba48624ea2ccd243178d156692188f08a37490c756449fa486127a28ad243194d1426921889c8a0b490c5f144efa486247a25ed2431c3d126692186ac88cb490c7034461a4861662220d2430b3910ce92188a0881b490c63f43dfa486166a1ecd2430d190f2692184bc878f490c4c743c5a48625221aad24313790c6692185e2860b490c2ac4301a4862442160d24311250ac6921885c855b490c45f42a5a48622ea148d243116d0a1692188ae84eb490c453419fa486067a138d24310510986921889e844f490c393421da48619220d2d2430d8d05b6921816c82eb490c3708663114d05168fb84350e25038e9218209211e20a430940c7898605d486e90c10ff1024e92189dd0d0a284202ec2c101260a445a580c71aae2eb45d5805d029e2dd40ce8b00812703cc02e80e315a2074404940eb80220512071c2c101e609f41488af101c603ac3b78819034a342413a821b183e06d630e8b68834b355c06340e380ba0b740718d0881d7031c079827d034a136c0bb80ea834b03cc13e85bb10ed053e172814d83ba07c2071c21b01c503ae9d787d51831031e0a681b501d619cc0638af081d705340da80f3012634241488af104ea053c1508bab033a03ac5ba414f81e6024c150814d036a342410d829104ea2bc460f819d01d62e1a0a6c14d01e60a440a786e1078a024c02e857f0ae607442ee90d51a3207745f082ed03ee41841aa414f812603cc02e85c50bbe15fc0e88b45232e1b0c20e414d8afa024a075c05d018e19cc07981dd012603ac2a3822503a22542075c0c701d6017433981dd142e05340d286b50b760b840fc81f300f605c40b3814f088208720a7c05d018e03ac50b814f084108767ad86f9203106962e48361217632da0a7c6b52276053a075c67319e6086c075414f8ce616ec170817102ce21fc5d2821b1825053602e80d5a30e466a063c05d029a119c0a682c123620354049805d0412031c5ba8b8902e61b5c9d5821b0ede2e1c40c85c52796281423083e90afe185c31f8b810bfa237484784d71709053606a8b8b1a1201740ee809321aa05060e880f281ab024c14280d502820a942be8274828305041488b4a8283024c02e820901e60a445b282750b8a28142bf857303a2185c24c8b5b1a3214642408e8116c1035612d82c102e2035413f8d3081ab03fc16a8305044201740fc80d50ee21dac1f687ab0eba053415691e70562075437c86a50d4e285c130819b21aa080c1008a2f02be050410d82708283304c602900d037e0f2206ac22101fe0b541829191012601741048301029e035418c87630f5605040d29363275e23249d5869f0d92306c60f8c0d04c215fc113819b1a3215cc28c88bc834b024c0e0805d041207e45d58ba32472066c8cb8519174206943ac86d3175215fc2b9932b1d0106962da85b9043a1cf40d24141a486))) (q (q (ReplayFast.packedGroup 6 0x4ac02e412990861acc0944131825613a42718c028257019c00483b9076e3412067c00900ce1924295409789ca138c608808313b1019e0338309000a033c2a58067012e0d4c225844d277e004400a8393245607cc1c98b6f0aae07dc890861317920bb2033c0cf0012019c0528c6080cf0014033844d02563272033c00509d21134225806719f64f243db879907023412095c3a500b904a63588144819f00240528c5c8193151c2ee821d04ea162204bc09719aa002404b80c9019e04a4098812b0272105c09e817f09ca138c26984dd1896169c623417f89ca138c2698c10827b025c09480c902720cfc067812b001204c46698d3d08ea33541dd833c827304ac00480cf012e0324094813109d2138c60184e309d213946158cd50776134c669412b8012033c04b80c9025204c427484e5087a106c26d8cd5025630b460085a7185d04c664884e909ca04c421e841b027226ec600811f0996334a09cc4e909ca020c4e489cd19aa0eec2d38cd3099a273a098c4e909ca138c0988c2b19a210d49e78cce8263017420b800509c6020c4ef8cd50776169c66989e30d1e33046518253131104a606480cf0012139c27181290ef613a42738415138e020c5ff41298192025c06784e909ca139c0948131082a133c612413189ca139c2718c39183a135420b8c09188a4f6462041298192025c0678131027a13a4273841502fe2ffc09481388257133c085817f0271032604b8c910012032411a8cd3023e04ac4d642358192002411a824589ca132c4d9808317b508d6064800909c626d40418bdc8193139427180c90d4a134c5f940c9812e334c00484e5019205fc09c810b17b604ae1dd8cd481931394271827717e5025e067800509d2139427384e30a96025c09584b10192091411a8bf317d22fbc4828ac9021620ac2e38139068e36ca11ac4b11a7a00141b78234848b025c69e84e909ca139c0bf8139021609141b7841522ce48cc6124245800a13942738bed08962ec48b240c9812e12c469e800509ca139c064824502fe04e4861810b082a23fc5f642458192025c2588d3d09ca139c271824517e61c5c5f74245819212c469e8005046b23fc098c4e709c6307420b8c4104362ef2095c005089a001464e844b0261025e0048375012d030e9e78cdc8173030c01687890ea233e204bc0050a961394273844d064a112c0098015025608d462b8c9d1932326c05c8c8f0bde025c117922b20d62fb205cc4e909ca02e495189150f6e324c3cc80c9192a0e948704235823e04c667f93cf19f504ae002844d0a9613a427284e709c626bc4da89b113661e6c1a380c9094d033e2f384f702260014047d3cf08961492004cc750012320c3be87c909ce138c06784868013320c0048c85011e31e401e80cf062e0ed464340cf811e124c63c408f800a13a4226844b190a32049e487b70f32023c63e848f190d023e64181310a610026629800918f2139c2718c8306ca121c3e4877d216214f46434009889a001600280cf190e00241558523025632042238c83190a023c63e8131819231ec0168c52825700140678c750a4613943108c76819f0aac8b18008818713a427393b88013002422c408f8746175a043c3b500b901ce63583b518d9002618e8ca300e60aac1bf90930a460c746688c9119aa13a427284e709c60964964872f0e6e1e0c87587cb18ba41b4243800906be33244958ccb0b260c1a039c31d0a46335429d837f09ca04d46488cc10cf2095c0398ccf011e41a2039c31d0a460dfc09a8cc11922335412b8119019e32d41228cb90112021c1f7812b02620aac03980c3199600a43d8804f05621e5c6588cc90de208d2067c2570cf213a42728ca30076420c198872f0e6e1cd4667878321d6200c6cc80cf2066332c0048516863b0dfc1558523063a31a40198c9b098e13ac89188cb19f21ddc24e86ef218a1c9c1e68cde89d70d4c1ac84eb19bd13e6019803d18ad0b061a9836506ae317c1e6855500ee0b02275c3cd125601dc20e850105610c76291831d18da1d4c291854109d60c7462f837f055631841e68ad9218913ae27484e709c60d5c24387c50f921bbc3be875e898f340464d8ce9007a10c21bfc00506fe31e218ec4e709c60c72249c36518a510c61be879510350dfe0028c83000a148c27384e318a60c767648365065d0aae29182ab06fe1492155c2ab063a111c2f3431d8a4614cc08988c50b6e0d9427b42ab8a4614ac2d982ab0bce0ed426387db0efa234429942ab800a14c42a4906106a613a427384e306e213dc2db93d109f1001600285230a560c742d9853306fe149428987df0fb61f7439c87ff102213ac94787130556153c46a8596863b0014291852b09ee14ec21885e700720ee418e877d0f92139c271848706ca16da218c37f088e14921bfc113104614ca002c0050c92124c21880050a46111c1bf8c8b193a19dc28987df0fb61f7439c87ff102213ac947887b006e323446a8c8e86ff148c002837f0862124c22386db084e19143fa92c90e5e1bbc67f80c919c613a42738c6b00920d7c19b4645800a148c27386770776144c3ef87db0e721ffc964928f19424b1c322823f06791b6e6528ceb192a144c3ab92c889270dfc291849319ce4f543de8739192a4b2465244938862001427384e30192124c36d92b91812114c27384e309a6) (ReplayFast.packedGroup 6 0x82450293cb12561692187c39708dd0afe2bf857320c2070490682570bc60aa66b582bf1d35095e9a4825706ca0d7c74a427b83ee07cc0428dc50551076607981d115a215fc0ec8ea903ee4efc00881f31a46003c2b9857d11b2159c10480f904f60c5c22588d51afe0c7468682ed03ca14dc438829124961774187431d83823e4c75d85e31e690c5e2bf81d91d5207dc0f993bf0056004400785730ace0704229865f062e40c419883051e690c5e22985670382082418b86130b420c747cb8f3b0bc63afa18ec30519de37ba18bc5730afa15fc2b382090b7a30cc187924b14b20d3213dc57f03b23aa40fb93bf002207cc691802b0afa0cbc229831704f616f46198c31278a3334334427b8afe15cc22980f90afa159c1048d570c261684253883904f6120c18e84bb12e6083c487431d95b6083c5e243178ace070410483170662184c18285a106390cc62be85bd186630c41c9839a865f15fc0ec8ea903ee07cc2b9857d11b2159c104844b1afe082468690f705da079429b8291215a1ba4334431da0620e1c72043179e6e0eec6f641d988b2076407981d10afa15cc354857d11b215cc2bf85670382082437088151aae38c4309860d0cba424c49981ed0a3200ac56080f912560c266d68305241907662be81d903e50c1e02e83b507563cba182c2090ba619cc309858f1a990c0e0188a9485530aa40f942c18112010a158c0ad087d0aae1eb851b05490aa689085a11a6e17ea13bc39d1899095e69483571a5509161d6805c84830ee4108423589661c2a0ecc5670a8e0e6406088d90bba0a1489041c5801e0dc49df419984be262423f8984831f27fc10a8a8a82ff07340e38e48829b053414a414583ba319a09ece4b027a256c16a8a24827b0b6c31741398dc62bb2058c26b016104c670482308227044c41b412b977a4ce45e04113822617bc173822d0d0a1a2c13a90372171044e2f782e70a961a2c342818f0e86167407940cf965a30dc14692ce818708243a1408d83f202342e640b98c52089a04bc7d90d2d000600087f0811f1a2c34281a4810f2dc4276899480ff2d5c02e4073853608aa033c4bf00b900e62ae834a805b076433d400989de137a002c4ef2125000e2a382850a6d000600280010006002427b802d19fe340402e839f19d224ac93086b9212500b602e8003076a3402000c0030002337a002c003000a33442a580030002002466f84f700fe3342001c00501e6193c03385550a8e000c0168039007a139c271853318b60dcc1b28589010e121c0e0804524ea1f32001c0f300ce000c2aa80050a8e16dc1b9802d007200f4004864f0b1207046368211198e10c40398c6112563794160400380720d94001408780ce00b401c803d0a6632b449584311949019e0008c5f000200b401c803d09ce138c1b284870f921df418d853d19c900e601680010012001401c8cc90a9641841a9844b018500e601c8ca30aaa00142a380870bce00b4271918701e6193c033858923fe16e482e8a850cbe090465c408780720dcc2f34039805a0024002854b00fe00e41a9808e805b00040048005005a044c6488c930a9601fe1b79060805b00b40028449022601fc0438c9f082a00b464e83b50fa5021e03f8c9f0002324c3d7802d09920004649811309ce138c1e6833f192a0e7c604407f98ae0d9403f802d09d2139430c80011926044c1e68c95193e1de43ca837c80ff0004649811309d2139c5f283cd192a2f641cf8c9e805b326427c8c5706ca00b2033c5470aaa4a72001c4e709c6000a016c4e709c6121c27284e70f8a1f243d9877d0856144418d4003865e3592000c0011a0200b4636400180060004668802d18b9000629e808700ce000400284f906361ddc377872718ca112463540778a7e00c40e2819480cf000c3df835906ae31a201cc0050a9641840044003800a0004225807e800300240028427000600042a5906119360d4c05c8c688003000c0008cd08007000427384e300061ed43e380390ec6121a01cc00922c600b42db400380024f240048c9122c6044a000c4e909ca139c01c8357000210b421580030261000627484e70f6a1ee4378877d066a0cdc28680008013019c03b8097019e002401ccc9b27921ed4378872718d100260678077012e0024033803909d213942738357025610b42158131800e144415483368257019c03b809706ae002401c84e909ce1ed43dc86f10efa066419a40cf80ee025c0028139089201fe67c802d18c901de0678145027201fc28084ff079a01dc19982b106e60c1204bccdf00ce324c04b80cf00fe0024095841519ca4f3c1dc87d319b904ae03f80cf027213fc00491650489025e0a280cf027201fc28082c100cd01fe03f8131012e002203fc05d00fe020c004407f8012019c2718131137e0ee427489cb109e139c4e9812b019e00e4181807f02fe109409e833f093a327c67e8ce50b1a0124636417f8012019c1dc83a10262138c27489cb019e105c11a89b48257095c09884e3025605fc4df425780121924033417f8012327c08f8d04826313942718131025609dc6084131826205fc26980cf00ce002427284e318222fcc1d083b9046b33b41e68ce506ae34020bfc4d30f5e138c27284e71872001422492b8828b04f402e413189d213942718c2b09a604c209ec06700120e841dc8cec8273)) (q (ReplayFast.packedGroup 6 0x107434d85ae82eb05d411f842485731b7c13082b90c8219841c942bf86ea47c449442b9881a10948238db3083d00e61ea8038852719ec1a14033852629340198a6a856f069415b82a4805b00b412342a9813e49f212ac25304aa1512148c5890016160a13dc0410e9509ce9409008849b423c32a8663258d039e2e282090dca158c2b793070012039c0ac824d115a167c0f940e78412171432588eb081a4c1c00480e71829095e10a8b7881cf171413093070af6489c073859f142e345a073c5630ade08242e282610cce2d14983857b0dca1424073424d8ade158c00585c5128a126428181e11279001e9238737000e21ba0ecc3ab00b906c6075878c8327082428e85270361032600580c8830703fc0bfc50b00b904b62d3805c8257214c02e411b82fe046c68e41179d524c42074c92700b9034e25a8a36819b11fc92940bd841221c42aa8e808167457c2a386e110d900ce25f8a648013002c00486e50412158c2b791630bb615ec07982610c96193c1c186670a0a00cc20e89ab168e0f9c8e7816523f2127c22c86b9252d00ce8b180f30c9e25dc10485630ade176c130866707061034325857b001218e41f484f3244e106494b849f0a2a116422d91f908f212c45a280b3017a1c249618033094902f6906803b04ad02ce05e80cd16220c7405940cd91d20cb425240bda41a095c15483111ab6178a059c98312d6261c98c897a812b266c47c400986e6158c004922708323d62004c563041224a420e83d50ade458c079864f081a098422c84550cce48fc004408788c21c4203cc0791a260d6c687407986ce0d7c710405584121d0c2e192d700aa09ca002c34d25ee03a4002401d803a4e5a005c00b00b901a607c809508fa120c095820f15ad002e07981d10afe002c68c808703ee0b340f9812d022e09f40ec84b10afa15cc2b3820900d2168496385ad1b3201e493085af0cce0e5c13d844d00860eb4126809509060ffc23e92fb1781025604a848115c10256095820f15a501a60058327010e07dc16681f3025a045c0ec84b10afa15fc2b38069012a0c4c9df844d001e0d34925839701660e6c47483e904be0da43c78793217e1fa40c98989246e03fc15c8af68167002c2b3857f012a4efc007834d072e0764226806901e6074468c812d0afa02cc961825f09062a12059c57f001602549df800f2496116c0ec8447089a01a404381c1016603340528deb1bbe1bfc05a80bd249103366e58e5f074e395a059d035016623dc0ca872f0f6602946ec92491b9902ce2f18065104602946fe409580d2002c04381f301e615f446c85730ace08243468b570c66378c49185dd012a0a4429b859f034a0a6c2f84095825a0d9404381c10166025406685e3121902562f18df880d303cc0e8857f0016346404381f703e604b40ec88a311aa01a434686331bc6248c0a8882306ca318a034c57f277e003c008801324960d449948dc28017021c0f9812d01e607442bf800b03f201a49888b6f060a4efc008801303d614bc6e14069810e07dc09681d90afa01a434785bd089a0c2a034c095010e07cc07981d103b215f446c857f041201a437093cb058a2dbc26b8ecb0839025604381f3025a07646cc8447060901a600581f9010e07cc09680f303a209f42be88d90ae615fc2b3820900d2448496385ad16de0b2c4f083970c62197415f861707d223a45428179062d01a604381f7022e076404a86e900d1025600581f9010e07dc0f9857f025a0c149df80111a460bd408b81d90afa23642b982090cba0fa40c181e5235202544a38069072e1b0c069830911d2083c1c54309a71a097c4d18481165226144358b308307021c0fb811705d9002e04381f3025a03cc81a81d103b215f446c85730afe159c0e08209230e417418491210b4216b46cc80791d0216bc69b839707ca17742de83c7277e0afc0c180a500150c2607981d1230e417414d808703ee0b34096811703b215f446c857f060a0f9c9df8447089a004495c8351061201a419583e9065e4e3412f848115050cbe474838b04be382c53c430983e615f437083df0b5d060e6f68df51c823454712853f008e060a0edc3d711d104b607981d10afe076a08bc0f30afa23642bf811703b2136409643058a0e1a32096c08703e603cc0e881f705ca2dbc0ec857d11b215fc2b3812d02660a6c9919187078a15641f3841d16ae0e6c22682bfa71a223208bc0f9168a452a043c1d9010e04d46bb4087857e22d4045802b252e424c2bf857320c203cc0e881d90afe021c08b81db95a203e208bc1f10afa23642b9857f0ace082408b85dd0b7a0f1c22a853703ca167c0cb81a5028611b49254117810a197444386e9236a137a043c8b503e203cc0e8827d03b215f446c857f0ace070410486e1102a28149e582c5010e0fac2ce861707d22dbc28c84d709a203e420e81170612492c1ea81db02de0c5c670830510120d942514305860a24d41b28d32862f097c9698a84857f424c2bf857320c203cc0e881d90afa23642b381c10412174c0f690d5062e03e4185920d1b5a095c2ee853f25c61ccc3fe82bf0ce616a42c783c70a6d0afe2bf857320c203cc0e890d501f20c2c2ee92970afa23642b3820905da18c40c882be863b29f458f8b130e822c5a18bc57f25ae492c1cb831708de228c62443178afe492c2be88d90ae6) (ReplayFast.packedGroup 6 0x17401582b510160eac90c8cc71e0d00ae02e819703ee01ec12f8dab06be0a9c5078199166a1fec12b400384121b840328565124a07c401585c503c2000a015c02b1aae07dc00584708057019449285650dc200ac10485190b8a000a015c1f71aae4a5c1048065012e24942b88cbb001600ac04285c91cc900ae10480650fb21b842ed81a50c2e15944928003024a163c20b83e91aae07dc45a808b00564a5c04b827b00ba12c42fe857106a632ec339827d0016174c2e484d102ea10dc08d8d2d243223e4129823d1ddd05d607889fb0daa18fc40f87eb1c51019665d800b0bd205d4032841c82eb08240598d5280cb355c0fb827b03e232ec15c86e102ea151c0b48699177e49f422a869b232e0c1433d806482eb0ae405c91ff0cca465c93e413b8412192c47540f580020172034c25b20890196370800b00ca425447c40658016134422384dd09ae112425882090ba60fa42ed80f304fa041c206825f00d2019427680f5027a265c48d81790daa153427d81f10906244c3f392c7109642d43c881cd164903d607a8a0725f6284a07ac1890f42120c48b40698cca01a2032d0cd0892111c03284d70d0e03cc034c6e10bb6002c10482e3081a0a8c2cd88f880cb135c10486e10cf64c0403288e90d0e041c171892907b2002c20682a30c6a166c0344065848601941278174811305c404183568067461c4ed400181ea355c07a8089097e04ec0008269119d000609d8089097e0bcc1c98089027612fc019839910e628e436882ef02ee03c471588250ed6000430e861b143e2bec52f43998d5604ec04484bf10e6284c1798a3902ee0e640788e2b104a12543b74399897e0e4e073840085e70e6451c413b8d4a03d2044c0f50d4a03d4258803314e2101c35b8a7514e228fc104821702760b341078a010b8a0bcc8ea827d1b4a022448042f38216298c23f847d01e215ec52340f581ea19fc179896909720e4c4b042f381ea131425d8a6b01ea19fc179839392b6255c10d896485e703d433f84c5147e255c10d8a7481eb0bcc07a839317720e6c1668a3902e2198c43484b1011e03c471586d705fe1dbc40c83990dc2250484781a50bfa185c31f439b85e603d451c84b11772198c34b8399843629b21c9c0f512c60bce258911e81eb12c42798bbb0982101c17980f102f2198c07a843507c6257c1c9861b0bfa266207ac66301ea0e4e84789650436256a07ac6630956054c0ae80f504fa0bcc07881790bfa1b146a7895e85e7198c179438b82fa0c546ab86a5179e085c5e280f304fa04dc0be82e516f62c241c98bcd1dda0e2c5a943938d4a04dc1728b7b1612067453f8b52871712848aa8bbc870f131497582df11610da65e18368870717cc21b42a788fe3f9489882a68703082447e410b821608fa1bfc5ab11f10da658582d315f10d062978b7708c10c7e36e8bd485f344e417c88710c260c7c08342f787920c5a053c00b014d043e20182f68047008c087430d87de0c32102c51d0409023e307808e860700fc18142fb8bb625ba16cc53505f5064e14d819285a3110429b4281805e102a087c019021d09462a385ba846f0d4c44342058a520d020bac23904a23932032c54500ca08dc12140f196fe03c453781750d4a259a081c6e9020505d61408a7714a627fc2e2817502ca03c43618a6e82eb466c102817514590a060788a6f09ae03c46be8a6e81e30a044b380f1145a03fc1688a7705b21b3c1b440f1831e0b4453b828112ce077451e8a73142e456c52e815702ca0fec078815a85a32dfc1408967147a1b741688a3d0dba0a044b3866505ce1a5c12f84d105b629a4529837d8202142a168ca2d05a203fc1b4c50b14a50c9625f910e85030df46ab8a7706d228f452983250e5a38341404325947a0c9453b437d880e294a1b7c6cf12f10da60bc8d5714ee1b3c5298407097e13ec3f7877304fa28f4920825e86bf002c3d08a1286b7150c29f902e86af169c2fa434b83da36a2064c5db01910d1e1a3834a85070a0c8898a9304bd0a0e5468a7b05062aaa1a5cb5516160a0c5e843478dda1b02138c2710b5d06b60f081ac868718ac2bb8226867b077407c43378aca314219ac55f0e890276104809c86670ea461e42ab85564c02198c4990ca50cbe5eb840f07ee3012196cde123690c9616e825e863b1b2c40b867c862f0cec8af40c59c020f842f685ef01890c463e4848a8613151c148430580ae035a089c11304490bd62aa829085972fec10d8b9c858b034481c42bf8842254a01ec03f121500ee01e803b240904a626581288573149c28f8290847f0384459404d809a1afc8d2820682eb075439540b984ea0a4200ac01501e5023e36f8640802b02e41ba80150a92458c04782910a4e14a42a9855523fe47d430a8325002234dc85a86ad18cd02e68b181f70a920dd400a82910bba09d419280130492002c2a482910aa647fc7324015802a193c04783750a920c94008916303ee07cc05c82610bb624a4746841f244e465c3088ec08173348c0738e8d23e9005632883750a920c9400a8011001e458c5da924b04c207dc0f98d230b3e2d14284408f86ea15241928015001e023c2aa8bb5249602e4148408f86ea15248b181750c9e0a442a88553011e07da0bac3750a920c940088015057e0ae4148817510720dd42a4832500220a44293839322c6)))) (q (q (q (ReplayFast.packedGroup 6 0x44487b90fd058e0774304808b089a12a433480a88167193c104860d0166062c005864f0546037c8a5918703fe1a3c2a389c50aca08243ec80e304de0be4166932704fa0fa482e840100ba4bec8ea84c1049d062e005864f0546037c077816f2296461c0ff868f0a8e27142b282090fb2038c13782f9264e09f4042905d07d2100402e88f91a92062c2608dc714462482126c80b0499093e41a89a0849b361c77e86fb1e8908761cf8cc71e0107fe327806483fb1c7c41d8058819f033c5968c37259e12143219057159906b601d8e52831708344ad41698a8e46620b0c05d16da13140534151837e42ec13b411da08636f2061c5570522013e6ab851f01e6074402791830032424c2d7404f809e03cc0e88d4504da1524290851f031602542ba8571054609bc06183d9223e05440f981fd023a04ae2d6812a82a307b46d28a17072204ae21081608187173c361842105310256095809501e6074402780c3142e09bc37085c5212a0f6488f841c825703cc04a826f009e15240f681ff07b2093407981d101870a7c2c54095809e03cc0e885490546192c04a81ff07b2264a04ac0f303a2427c6ab8d58809f0504061809503ee355c095869909da14842ab804f252e42740de412b83ee1a640f8851f012a49f40fe8b710a9209b4077850100061084212811d977e276a061cb712796310c04a85211aae4edc0fb4095812a119c0c5851f0a4218b48c182e703ee013c34c409588ce03e4161816906a610942ab83530096062c04a8549180e0a442b58ea905ce07cc0d680c3068641cc46040c3a4ca49fc9b38c66812b05041a9804b0b161b7c185811d208a015c2ad84330cca39d42c5404b8186002c025835323c62edc04a91370a920c2a061c04b00160d4c04a85e902a21afc2e185c101860c242a480f3061620140b4812a82a3012c9e5409580961b842ef809500960d4c75483530ade030c2e1830b0c8e4e5a05cc6e10a8e054434280b882a30824406821c82574334732409580960d4c37085df010a425482f8095277e004413840958b7e0d4c185812b003234e2025c23d0016176c6ab804b01e60254849918300ca07b457a409581e60d4c11e809501921a14032409581e608f4032816906a6012c0799163047a355c2ed86e1001607b410182a322fa424c94b924b054a0252025c0f306a6093c00a81f3049a012c1a9824f02d208f4032800b054600542ed83d90c6a09bc0f9835316de002c02e81511bc618cc12c86c71119012e0f98353049e05a411e806500160a8c00a85db049a0f64137805d16de012a127c23d01921a14121c06501e508f62ed8209081a03ca0fdc18122a907ae204805c836708bc337419981060e1a0cbc51b027d043e087832e8313493c46182591d0505d62a4837105e905ce173882682c306fc04b40078a7e001c54041258dae0a349c140a382ea058407880a314da120c522847f14c228ec0b9812514ea0a540c4843902b506261f4925707f105d60b9812514ea28ec0518a6d0986058407892f1142905ce4b2816101e2049453a80a314da28ec50a8601051a05ec1918a61065a299a0b0c12514ea028c536852d02c2259451d91b102b505860518a6d02f2049453a8a510a5a0dbc3f78773147605f41348eed1456288416988c9142904960518a6d14761b7409282cd05d60b9c0c48964824b028c5368a3b0dba058409283850cc619946ab8a67159e29441be896482c3028c53681250c1e13744b284d114ce04044b28a5114761b7428582cd02c22b3a092ca151aae25940518a6d14760b6c0ba8125096214b497d41259476028c5368d5712ca0b6c0ba87d50ee21fac3b78819032e04946ab896501e2028c5368699056617f43a48a6101c246d48788a6707f205ca0cbc0a314da355c4b282db19860b9c0c4ca2b01fe142c528412594a2285409281751475049650a80a314da290c6ab896523b228ea051c1890d4a20e44b280a314ce132c0928a748147294451d8a7505be04640808295246e1c643ae87cf04ca296c05185cf142e466c0ea9160824b294450a808314760b7c3688171275a447407886b50c0222645159187024906260008a5082eb09f4146827f01e230d4510417382e612dc9554125a3360a5208dc6250bf5029e0539210822b16d436c9108814f349461440a184361bda04bc27700b9022e0058bb7014d0196045932700c9022e045809700161b1a045c00b054607dc135800b0bd20ae445a81f101161a9419586e90bb6069494b82bd0461022e13580030056022c0f585dd0bb604542cc40978006002c2f4915f0cf6002c01588f88117000c00580650bd2457c0f881f700560ae493e837f067a10041ff805c80cb0bf4032808503ee00ac001800b04f6182408382251cc901960fb80030b7a458c083402b800617145a2802b00ca022c07382b903ee07c48b181dd08b2115492f841d01461a6c277846f0551022e032802b082e0dd417140658b8a2d148a581f704f60194015810680cb01948cb80e703ee002c05383db03f6028404282b9005617145a2847724be1162032cad12656039c8ff8549061642548e3800b22ea0a4c015c0030a8e039c00588910412000c2e280e706aa17743648353044a05ac2a385fd168a09f400581f703e2078419b82a3265206cc8a590f701de065c41d816f006e1d1c02086a90962) (ReplayFast.packedGroup 6 0x119c15082cb016602f45cd86d312362d2407f822101822e4c2da861d15962e5c1e58b9b0da6355c027817f173103068cb8a17033607549b787a6817b002c6ab804f01f2119c05980ff02e209f415082cb123607e40e0821b27562d743b7876b04420fb43aa875d01b21e9c3358bf103361cfc0ea919708d6080c221895918dd02ce5b9821b1705027e1f482c4812b1234859887d096e25a2049d2730092401a03bc09302e901a683b93c51c31015e798853b0c720a02022c05716be26a42ea800f008a07346978dbf04b24b2439b84f121d636dc46692ad1add01160e08b5f0baa26a472c800f1e66011415180e70ca209b4007914b053e2e3484f93010036424c35083d680af015c0e681c116be26a4697800f037236fc12d82672592369c6b74057838239645af89a90baa003c0dc8f33008b096c133907b1dcd001604a8005003b03cc0078106800b02f404a8353000a36742aa801d0b0a3c3c07b80450e023d2a022c0bd1fd600142aa801d0b0a3fc46ce8f0f039a03c431d8fa101ee00c40ca872f0e9a030200ec01d008a01a48cb40458c7202f40228057110101a631c8f0f000a02f46ce81cd014601a47d0800f219202ca034c0bd000a36740e680951fde14fc01881950e6a1d6c39b870506a6072410d8f4b00d20a5a02bc45b012a3fac7f783531b3a3a6478781cd0a7e4b8c39b87cb0911011604a80bd1fde0d4c6ce804500ae3d2c0e38e9910821c0c39880771e1d025605e80051b3a00740fc855508d6027c0ee80c50a7214842a38ff11e1e00c40e687250e5e1cec067858b0c7218a404a8561069a3d2c02281a304b608cc0b18f6e812b001405e8d9d0aaa00740628f0f039a033c0518fef0a8e465c04a812d0dcd033e05e80051b3a155400e80c50a723c3c392872f0e9a151c7f88d1901e6030682280c11d3103162c380e7052100168d88fa103a2007405e8555232e031497b820708d607740678f4b1b3a011c0fc81c1001e03dc78787250e5e1cec0d1825b0e6a200c7f88fef100a496c7b787131fda02940028e12818b36748d88fa1001e03dc0628f0e819f00748d88fa103a23d2c00780f71e1e02f46ce87250e6e1c148cb855506920d4c441401da3623e84007801d0016033c14d82a10676319c5938765045d033e7878fa1001e03dc00e8d9d018b07447a583530e0100767d08feb017a2edc7a58f0f1b3a003c07b870106a6396c2aa829506564534200848301e215bc130819f003902f67878fd91fde14fc6ce8031039a012439287370e0a02f2060c25b04ce088c7b740bd86160182059cb27171902866b091e921c5024e1b88981038a189c678406f8142187a027c9b704362672019c1dd0cdd00a614a894d001e192c0f981df005206c41b08557009e089a014c29f171a017432586df001e00a490a8db1037e0622014c1f7129a005406083d90f5a24b2009c0f3001f193c045854700664d5404c8033001e08243ba400f8c9e022c2a38029002624742269187001e01bc8cb820111c605f48f2838e80df193c0458547006602649aa400f8c9e022c2a3803326aa247400791970131003e327808b002601bc226915f0c8e00a415f800f00320bf45fb406f8c9e022c2a3803326aa004c8c3844d186608940e085510d6a00a41a9891d04122a1c352887f071a0b442e8820111c6111401b805d043a0932019c0290026193c019915f1866038c1aa8647089a1b0c26584ff230e03744a989db215e01ba019c029002612c42a3864f01162474104827d0bfa1a3c34482510d060a14293844f02720694224829b0c2e18dc8c392b922aa1e7419f816f037e1e1c05985908053004c04582090c9e151c15c831726a60942009c64f0116004c17b83171aaa20e42a382b9017a0cec48e85fd230e1e74014842527bd00a647d80ce8027151c327808b123a082487b80130bda222c306845106e20dd4190918703fa4e44075809901c5004e32780131aae457a009d0f70a8e193c30a88390052004c045803303e209ec09540338a8e193c30a80290026022c48e8209012607b43458685053618b42fb8033068208fc86240338c9e02642d140298026022c104864f0a8e044414d862d031a185441c81f303ee079c345871f02560dc447f83de802708242a3803302a6055c00981110ada157c01485c713b601be96381f28053004c019818d0a8e193c045891d02aa118c0be81530412183441d8cb70051004e019817d02ae151c009806f0bda11441b8837501bd01be10485c724a2276a009c03302ae05540a982090a8e004c190806f040a45dc19a406f8066151c1048321002606040be815302de193c045891d232e09f42fe83e906e601bc19a90b50c2e01743c380a70b221304059406f8a8e193c045891d232e15b414a40338a8e193c045891d232e08240378013031a0c848c3915521ee0cd446f856d0aa200cc9c08093069607c2037c11301de08242a3815d02ca036c070871f00de276c2e5833506e20dd406241138a8e193c045891d232e0824088856d01de455487b80db066a0dc41ba80990df10446045809303ed038e045864f0dd60d52067c0cf052a1e1c2c8829b02f245ac4cc40dfa4d20f82059c6d50c7e44c427d408b8c9e022c08980648117002c327869d0c9e002c2a382a301be27140ff80b30b7a457c1048c3315fa17ac2f6932705da)) (q (ReplayFast.packedGroup 6 0x362c0b1839f1ace0844182805480c700fc189803503964abc39b877f028649840314077806a01dc0fb91631b0e22d46ca82b91a7e01741da839f1b26362c217925f215e03246c78037091a18846cb4077806a00546c38d95084a01741da839f03e2364c6c584cb258d018e40d8d8a80af33142104035806a34fa02ac1c31aa100d601a8d871b1a07646ca40359b2a363402e83af1b26111c22680371b1e208c6cb4003806a0154001404980960132001c049000603ca024cd5721260124370868703da015c2e290d5034a1eec0794057809601dc07980490d0e1b84005827500c6041c00a800d20be015a031c00b00c501de2b8804c80c7067c0184057957e246410583b280ab135c024404f85160a34078404981e6012404586988093002c10480f31aae4a5c0248035211e44b440682491cc9012601a8209211e1f6440680c2806b022c07940318c0a1074006c013010a4534006803107ba00ac0794031801a002c1bf400d809201b49168049002601b4005835b008a441c39b800d000200c408f89e504b200d2006c049001a02a2024c00d00920c4c02e811d009e01341b28332809f0034027805d00aa01241da8d4306a6331a02ac00b205600040e68dbc809f012400683071e610126006800b008a012407a8f2e8093002c0028045001a01740008ea9205636ec1a983710a7e024a018c5d5008a00342e98eb51cb23adc2878544801b00c40068eb280630034697804f00aa0734018813503da003400585d3110a0014754844d24d23adc47b85451cce0d4c2bd8371088e017475587250b2a03c47528eb10e5e35342ff804908ba1af202ac00d056234ba027ce59001b0174006804f00da004c79880cb205d013e079800d1b7a3cc40e6800f06b60152006c00d03da04d4027853f008a015609a909301e6003c2ea81950e6e1c1402a8005198e0d4c025830b046e15541a683971b71015600785d5026a07b40058ea9068a0d4c1b8806b22b623e412c82731b7d013e76a81870026013c22392d101e6041c026404f9e663cb46a385d51e5602d422a8ea9068a0dc403182bb1e390036005806d00260ee40028549013e3ccc6a38f2d088e3cac0068f1d0aaa01dc0ba837100aa1b9402782ab00ad027e03683b9000a004c04f8dbf088e208c6db409f814a01b204dcf331cb22224773408d8af60132036cde91a2638dc0e6806c80f30ddc026406d80da0d946638de880db37a471b8dd7002638f40228e1300da18e40ba8d1300f21d3a036ce3b1bae004c71e80451bd2075c4618735100613c471a8e130c0619dc2238e38809f006c072834e802f013c00893ad084a013c07982a1002e44fc14a8db1013e2e340079300809f0e0407982a1002e44fc104918701de036c046804110be01b40db8d5d009d0236079800f03ee15a407982090022152432889030d3e43dc150801705da33d449840598d2207a434c40178022461c7768017027e114a00bceed1ba5004607982a1053e19440078549002a48540088ea9002e23945c780550b8a042402c808d046a4d9c026408d808a4c040d3405986a207cc0f19292805305f418084bc802f03cc1308017002a453200bc0f30022461c1508c0711ea0a52008c0f30ca2152432582a1053e08242bd85690052098411389f70cce0ab402c8019037a0a540108011002d01668c390f7002a48541b88209088e137c082832102fa0c6402c4029864200a2027c2a1052900a6079857b05420824014817d10be4c840758294805315ec07982a1005249a414a86a1145d00a6223801506e203cc8c383e10d7643dc2b4857b0ca248542a4800f0c960a8414f8209095e06fc26f8295061a017404682e70bf608ac94b80290f51013602680f901ce013c121804c809f03e402680e701e6002c27a80f9009a039c2e2804f0172030c568404f809a03e42e280d505d9013607980bb01b20b2c369809b009a2d2435180f912fe02f45cf894f033a2dcc0ee8a89029e07cc02789b900f619c45cb8033027e211c29786ae809b1a8c02680f8817f03fc16a817e8177026c5cd40b3843e00ca04dc0bb12fe1a8c07c81770436026c05980c103aa4b143518b5d018a02fc5fe40c5844209fc16782af248103064bf809b0166086c0bb80bb0d4603e42358a1711b62fac5ae809104fe03044db8d5717fa48f406240c196ba088407f80ce8137086c05d897f0d4603e40ee809b11b6030205dc0f90d46013410d817712fe0b2c14686a3038203e40fc8b5d01be02cc1678221033a4eac5fe876f0ed6355c05e87550eba013c91c937d0cd602ec39f81d508d63d7a06fc21b12fe03e404d80c181820b745fe40c18e520b9c332815302be05ac8e38dd30d2502fe05e80f28177087c10d883316ba4e5416580f9041225fc09f82db26c6026c3b780b3045a08ac3aa80ff26fa14a42978521003602ec0608bf1069a11ea026c1a90536013204dc09b009e02fc06cc1210d45033e24880c582122fc204dc21b01f22a245f582e5059236bc04d866d072a2fd402e841f021e3f1a05fc21b16364e5416580f903ba11ac351821b051a4d8c3b7876d0eaa203c0628b0d16ba033c5fe86950cca0b9c35a8173017e1a4a067c28d0c0206bc5fa8033043e0d8c8c88bf0818b4e54165828d26c61dbc40c86a3043603e42338bfd053606d45ae40bd8016355c027827d01f2) (ReplayFast.packedGroup 6 0x13c106821512da013c1068215002e2aac027828f041a085414a884d0c021b2c02c935b08020e5c99381fb15420134476805f07ee0ca41b5805280b3005c0278295042a213407982a3051e016447681fb20ce10049ba804d001e0dc40834059890211fc02693270801014e3a48fe508021204993804c809f01a40358d5700b20b94029865b002e03c430086a508020b340bc806f009e05ec1c4820f0646216c258810b13f101be00b80f11aae016417286a5080205e484c89c31c1a45f413e800710b6085c06982a680d72554107895a80d303cc00b80f100d20164300811905da0a54151827d059a01ac1cb86e9264e255c88e804d00ba12c4201806f10b6186c2409295063a207c35386590f821eac2348a5680df1ba49b2906b032e0fca035c01701e21b2c30082a304fa10040b884c326ea0a9c026885b25da18d48da806b1232056a035ca3714660fec8f04069802e0a54151827d01e20b9c0298839080205c48be885b08fe048c02280bd096213449788a3680b328fc1078a0080a7289410789ec808b4f2c1f4854c802f006414a80450032005c009802908b204cc02981df0582368a029c6b908b10116079800f008a07cc02c8dc500a50166079864b00a6006400b8459008a0f642e781f308b203a426b842080a707dc022c0f3001e006400b80f3000e00a622a8b8d029a0ec200bc0f3053e00640799187002e0bec0298206802f006400b818102fa03cc5c680290022003c3289201037e0114400930100b2350403b402993020066073806b0012176c11e856f0032158c034884d01e609f4130813b053e021c0fb8a2511f2286c51b82ed09424c8c51a401981e601ac00481f300d608f42ed813b0012039c13081f705da23e42b78563010e192c007857b009a1b94691859900ea006403881bb0ece00a49c6406b801a15ec026840300b901a6372820f00d60034034808c80d7039c107806b13ea01bc046406b841e08f45008397080201741f4806b23621cb2037c20f13d2083c0258a01001201ac0bb85630dca15bc2ed806f03e6075424c83310eb218ac0f289eb018a27b2037c5db0ade05dc107856304fa098409d8825010e27b43b889f90ed2104c02e406b91f20b6c16e89551aae2802034c3e907ee425482f89f4807b169c2ec4001800228c200ec01d0af6461c0ba80b6804f00f418181ac800f001c0978314804701bc5b68c670b2206745ac40078076000c94b81ed000e008c034807b05ce0174166800f03a201ac737858106a619cc0538c6700de16442528855004e03fc01e83b50b2a049469682130da6116426b850b154d01ae173807280d300ec17380030046001c0f6929700d208ac118829d067501a6007804d162a319c50b846b125d00ee011800703da4a5c849803b00d20bb4007800b00d6013411b841f142e319c58a849b198901ae2bc856d053643dc049849b045d01a601d802303da4a5c17680690cde3742034c023000e4a5c034800f053627f411740698046001c94b800f0f1617e422b403b800e002c94b81ed000e07ec03482ed05420a6c011805d0dd601ac50b816116da319c04c859107ae003c01d406b837e10840a880970a5e06cc86240699892137c0c891b480af0804005809918ce1bac1ae800f03b5008e011834500d6001c0f69297001e07447548015040216041b8859118ce09f414d867516b21874633821f04560d8c1738b6b16da464482d8b688077180438d40238016001e0f692972126001c007803b068a3aa42a4844700d601a41008295000615942bd80230d8e137a01dc0c9000e00ec03c84d7013900ee0f680cb052a285c0fc86e7001e25dc064805d000e424c166807b00f20304210835309e6132c1e880570c72033c996803b01aa169c05180d7030a036479240d7801e10dc78c80d71ce22e3206cc31b06221df206acf3f1e2e3b64794913d1195033e31c835300f20fa402e800f0dce12c418180cf0146331c2d386cd077e3ffc32b8d7304b23a7a067c00f00f20734067906704524b0c5c640cf86a6427c997838280af032403c8421001e4a5c44581fb00ad032e064800700f2002436385db001e2cbc76582e280f30c2c03c40c9801e032c1b88107000e003c065837106e615540f68295142e117c06780c90b6220dc73b40cf801e07ec6dc40cb83da424c75492d7249611ac14a8003061d03260018b8c813b07b4001885680d31524020918301ae427c6d28d7504961aec08d8e18800f07b494b909300ba032400780cb24d20d14035806900823aa41b8801506a60274067902b1d6a3cbc6dd88010baa001a067c40912323dfc05140698082288c7548371002a460c04e8d4300d2456c0df40cb801e1162064c00f08b24a5c84992690082032400187f30e8e0a52064c2ed22f219a49d686c6818339a420f40bd8412250205dc209132102e6104862c816b082408640a9841212b204fc2091be50256104861281270824498408b84121382043c2090ccd0216104871e80ef0254535887d14c9018e6278aa880ab1b540bf403580c600d402a83751b0e0d4c69f800f1b2e231401b4063806a01541ba8d8706a634fc6bd81cb198d015601a8055002a361a02ac1f1009a0c4c03b83ef00aa365c00785470c9a11940a1855502b1015601a807703ee36540268d3f007e0c4c31c80631af619443258143010e))) (q (q (ReplayFast.packedGroup 6 0x240b440638012018a060c009171d028e00480a2817b00241b440bb80120d1a05bc009028902d6004898080fb002403e40b180120cea057c009222902a60048b3c814f002441e405180120142050c0091719027e0048b58813b002485e409980120d7204bc00913cd024e0049056812300242c8408d8012162a045c0091315021e0048aea810b002457c407f80122aa203dc00915a901e600489a680ef00245e8407380122f2a037c00916f901ae0048ae280d3002454d406580122d0a02fc00915bd016e004897480a70024548404b801222a2022c00911550106004841e807b0024212403b80122b0a019c009164500c60048bd2805f0024572402980122ce200ec00915b9006603880130032010400480288033355c3a5400d8012014a005c2eb00ad00260798009001e041c004801d0016005400680490206246410a83b2801303cc00c800903ee07cc0058049009a077402582ec805708ec01a400981e6001c0158009048500ae079800701e60cac005802b0091008e1c5896c800700bc258807912fa05c401183c100062c2c2da83fd160201dc26584d116122c3c36c84fb0fd2201c01e402f80f225f401183c100062c2c1fe8b0100ee020c01783cb161e131410985a7011229ec8158e4515de2e340d0803322f248ac0ee803b027e02c41e78278805f01e44be8b0100460f04001807716160ff45848421042613048158a7b0142169c1bc8b8d00622c3c16c8aff08e602e2011c0031616008c2048b0080472c0c011802f008a105406840458006319c03d8003161601940018b0b161e2c04044807e805f01e44be8aff00222c3c0018b0b00d22c02011d1b11606008c0228b030046097c584802f232e066c02f87e70eaa01bc582921d00d6016a037c33f01c2097202fc07912fa000c58586d3019a1e145828b07067e31ca02dc0031719011600184152722132c042402395fe000c0118030805f000c1e18b0a8047000c6338a8915de2c040c0807912fa000c5858089010a234c587400380de000c352932712fa2bfc0b88397160602441fb8b010106002c503805f015e1c344ab87cf19b5000e011897d161201bc58786cf008a2bfc48490dd0fca42fc44d8897001a130c4168b010106000c0fb82cd024e142c49c80fd005e03ec02d86f50de501be0258aff264e2c2402286d500e6097a022c4f3004625f40bc801d16022c0c04882e900de0114039c57d002d01be03784f3004625f400680031baa01ca022c06f001a002c0228b0501e60dcc62a404584be002c5038049039e17140224085907201dc5808b0b161e01e44be806984260224034407f95122bba03dc97d00f30e2c279802280ef2c045858b071606342c3d287d1101e01dc03c8b0f0826211457782cd028a07d203ccb0716162c045818d0b0f461f8c3f08b090f4a1f441bd807880ef2c1c5858b011606342c3d187e30fc22c243d287d10f3e0dec204807b00ee2c3c03cc4db12fa12ec6c8846718cd01de2d384b90779000e001807580e6319a001c00308422e340a09196800724b458483e9112e226c2e98003161e0bc457781dd233607c40ab8165000e03b2039c00b009101c600380f280470ce4584802315fe01bc0be882d026e0b348db84b105d62c3c8e487e30f9e085c5838b010c162c2c00e90ef1606104c577406f87f61044581801d1615008e01180f280d72694574406995de2a2453d406596121b6402b82cd05ce060c577403196162c240328909105a0d4c5c68c6700d613f401887e70fc6029440c87a300de0c9c23587f703ba2c0c57789a5232e01a4574897d018e2c3c008825f0c3a18f42fe80c280df01bc58280e100e225f4011908080e32c245c68c6700d600c40378b050212097c0d58065121220b427e87e30f460294585835300e205145448b03084616d43fb806d06b2001402080b5244a4bca038cb0b16122e34633806b006206ac0328909105a13f43f187a3014a0d4c57780c7161e2c7458184231ac21fdc036837906b200140208071160e198c04f8447015101c66858b0080df2c246338b0b06a60fd458e8b0280d70d4c241842904be0384084907108d60784045403198ce2c240328909105a0d4c0188b03084a480419391be80d3319c1a9802310b22cca018cb0900ca242441684fd0fd21c3c3f3879106a60f0404880af00f600c45858423022a0de403f831306d900c61a983c10061019636a86cf04be2c3c008c06500d2183c36f85030d22004430786df0096140c348886106a6355c26b842517f2001411b836521260912034c60f0dbe194c315804b0a061a444c6886106a6355c339801109ae23bc2128bf91ade36040028dbf1b7a08dc2f282392126181c03640578c1e15ac00b403982ca00e2028c01716fd010e20283248073014401c402386a600640298d5706a60064352817d05360a840e880ef21ee461c99180db01ba015c13480bb00462d140b6939d0085019615080168033002c34e82a1003101660c489e480ab125c02e4053802e162a027c041116a02148a5827a809303cc00b804900ca0a52024c8f9009e083402482e51aae013c00b86a508020c7c10a818f02f2213454b828f0c020674546917d1c1a23b400382a7042e4dda024c295009e0b3400b8215041a014c173896d031e2a5c07f805508020e5c550805d07e2003420d804880a7) (ReplayFast.packedGroup 5 0xbc41c805f003e013c017883900be000c36e828d26c61dc43f582db02ee13ec3c291d50962007423f82b310a201ea027c04f00a640dc024404f8092013c2c0806b050e19cc00b805f0d4a016c975876f103218745b48002809f19cc0bb804d0086005c035805f050e1874352805b25d61db440780030c0220c40d78481003a04a403d404b802e010e0908048806301a410d8a96804b003c5904017802e2ab410d802e802f005c048401f880e00ea00bc025002e19cc279807f013a000c018828d003e4752012c01702f20124208802502fa000c37e8081013d0096279801fa646026200bc0171a4a016a00bc05d02f2101c1b787e50fde203c3b980170122169c2618024802f01ac001801f00fd0056079801506ea003c00b80430b56000a021c017001e00541ba800700b2000a00bc017000e013a00bc00f1a0e000a00ac043002a003c00b8008802b03cc001804b0c9619440268ea9002a015414e806526220142032c8e925860d9c9804055802a000c05a8d1b1406095402a8b9480a3152402840558a92030470482b680a33824115404b816205d42a48051000604c4025405182ea000c08b804b9a36013200bc1d3002d010e03e80f2806300bc16e807e8033085410d80a28003005c02180510096000403980770d3a01e4001828f0032451401840198d3a01e40258077012601cc00c82cd05ce060c0374019803207da028c04b03d602bc039404b802e1b1c079404585c2000a021c2190001009634080028003009451c86a50146256c0128a39107228fc5188089144a472c2d38e3f0002010c26581a100e23912021c0a3004a28e441c8a3f12b628c42d38e3f02e201443698a370c461c8a012c001008a256c6ab805d147e010c51b8659014610440bc80510b4e009430080028087028c02182cd042627bc0d082d6808b011402181190279011602182cd00aa07c2021c04b014605e40f88055144a010c02581f1008a015605181dd2381012e051805100960b94173895b000628fc3008054809728940518179008a010e6ab8a3f0cb6010c02e4045944a028c36c818312b500ce1238002805301b47e880071f65000e001821b0066086c0508075024201143b080bb1072030c36881770096022c16f82ff0ee21c843b7875504be021c30e819910c6051c080808504c602cc014404b8d4a011606280a7000602a436e804500ca355c045804b012e060c042404b85ce031a022c0450116019c16680c70179011605080750192012c02280a902b60bc413e80bb010a02dc5864067819202a40be806725f609f46fb80ba8193048400b40c7816e07c2062c21b0005030e10d80648013)) (q (ReplayFast.packedGroup 4 0x1c00780030022004c6f880a50875004e0e08003002a003c00880131ad209040a540138382000c00a800f0022017400983b9110a309a009c0a51bf6004600a80f3001e000c008801304aa073401a4013802225dc001802704aa1c540ca8035006e1cdc3bf90b103dd0046009807103e6235422a400b8016010c555801109e6008c0b8807f10722ab43668017154a018c02e8083008a1c8a00bc00b002e2a7400884f30046132c0948aa30902002c0088839155a018c02e84c52061005e31c800b002213cc011817100fe20e455686cd00921d8454682830006018c02e8601033a0b842048083098a00c401481670d021c7420a8aa5105e48dc55084cb22f21eac0a48b408023002c00e801f059a01fc36c8011002e0bac173896d030600c2008c00b009200bc556858100222a72017c02f0039007e00e801f005f19cc025401f8016007c00e8aad000601fc36c80311aae02fc4b6401f80162ab4005801d00ae024403f841102f201240178a8d050618748028a9d003e3522017c1f103ca0a6c0c980950065007e33286470156079405c401d954e002e10d804f005e20e402f86dd003e002c02b808f00b60b3400e837d0075007e027802f1072017c36e801f059a0b9c175803100b603fc285803a803f013c017801f1aaa016a00fc06b009e) (q (ReplayFast.packedGroup 3 0xf54016400b819200040058009801e0022005c0c9000207cc0fb82b901620054001800d03a200145a880131b862354010801b00720074005400d8282074a002c04d000303cc00a800f000207040e880030536001409f8454800b0054013897706a64b0c252831b0f021c1c03080ad001a0dcc00240018032000200ec1f91a6d002e40e800a801b00345a64017801a4b42009c00d241900460068f0c800b003404d8004801b03cc009800d06a6003c00a80170006004466384a4802f000c0078011039a1782009c0f3000607040088013002a003c0e882550fda00ac4bb82890e4a00fc0238737004a1c141b280608027) (ReplayFast.packedGroup 1 0x324000808d0006005400080170099000e06480010012002c0648001057200540798003000a004c3888007001a004402e400d807a010428084ff07a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28826 : (runProg 6 (evenMask 217) (s28826,get4 s28826 0) p28826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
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
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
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
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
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
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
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
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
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
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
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
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s28826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R Z7771 u108 108),(R u1 Z3 1)⟩,⟨(R Z1176 u88 88),Z5221,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2042,(R Z5791 u102 102),Z2042,Z2042⟩,⟨Z2978,(R Z6969 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z256,Z4332,Z256,Z256⟩,⟨Z1396,(R Z5423 u90 90),Z1396,Z1396⟩,⟨Z2250,Z6079,Z2250,Z2250⟩,⟨Z3203,(R Z7107 u74 74),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z622 15),Z4568,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,(R (R (R Z5533 u90 90) u96 96) u102 102),Z1659,Z1659⟩,⟨Z2495,(R (R Z6683 u108 108) u118 118),Z2495,Z2495⟩,⟨Z3345,(R Z7240 u82 82),Z3345,Z3345⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5106 u90 90) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1894,(R Z5663 u102 102),Z1894,Z1894⟩,⟨(R u116 Z2693 116),(R Z6822 u68 68),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3641,Z7604,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7813 u118 118),(R u65 Z28 65)⟩,⟨Z1236,Z5244,Z1236,Z1236⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5815 u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u63 Z3036 63),Z7002,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4388 u90 90) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u76 Z1440 76),(R Z5456 u96 96),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2329,(R Z6175 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3234 63),(R Z7136 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z693,(R Z4610 u102 102),Z693,Z693⟩,⟨(R u106 Z1753 106),(R (R Z5555 u90 90) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2527 113),(R (R Z6733 u68 68) u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R Z7264 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z936,(R Z5142 u96 96),Z936,Z936⟩,⟨Z1931,(R (R Z5717 u96 96) u102 102),Z1931,Z1931⟩,⟨(R u113 Z2745 113),(R (R Z6846 u68 68) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3675,Z7645,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1296,(R Z5268 u102 102),Z1296,Z1296⟩,⟨Z2121,Z5857,Z2121,Z2121⟩,⟨Z3094,(R (R Z7029 u108 108) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z450 65),Z4454,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1493,(R Z5477 u102 102),Z1493,Z1493⟩,⟨Z2363,Z6495,Z2363,Z2363⟩,⟨(R u127 Z3259 127),(R Z7169 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4692,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1797,(R Z5584 u90 90),Z1797,Z1797⟩,⟨(R u49 Z2549 49),(R (R Z6754 u68 68) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z7321,Z3506,Z3506⟩⟩,⟨⟨Z970,(R Z5162 u102 102),Z970,Z970⟩,⟨Z1977,(R Z5741 u96 96),Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R (R Z6869 u68 68) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3722,Z7696,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4216,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1363,Z5300,Z1363,Z1363⟩,⟨Z2193,(R Z5999 u68 68),Z2193,Z2193⟩,⟨(R u127 Z3152 127),(R (R Z7052 u74 74) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4530 u96 96),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1519,Z5504,Z1519,Z1519⟩,⟨Z2401,(R Z6584 u108 108),Z2401,Z2401⟩,⟨(R u127 Z3292 127),(R Z7217 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),Z5068,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1829,(R Z5619 u102 102),Z1829,Z1829⟩,⟨(R u113 Z2636 113),(R (R Z6788 u68 68) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,Z7572,Z3593,Z3593⟩⟩,⟨⟨(R u86 Z1053 86),Z5188,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2025,(R Z5759 u102 102),Z2025,Z2025⟩,⟨Z2912,(R Z6906 u82 82),Z2912,Z2912⟩,⟨Z3756,Z7742,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z7781,(R u1 Z12 1)⟩,⟨Z1181,(R Z5225 u90 90),Z1181,Z1181⟩,⟨(R u8 Z2046 8),(R Z5803 u102 102),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2991 u42 42),Z6985,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u86 Z290 86),Z4350,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1403,(R Z5429 u90 90),Z1403,Z1403⟩,⟨(R (R Z2266 u12 12) u42 42),Z6099,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3215,(R Z7120 u74 74),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z647 79),Z4580,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5538 u90 90) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2504,(R (R Z6714 u68 68) u82 82),Z2504,Z2504⟩,⟨Z3378,(R Z7247 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5111 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R Z5678 u102 102),Z1912,Z1912⟩,⟨(R u116 Z2697 116),(R Z6830 u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3647,Z7612,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7826 u108 108),(R u65 Z34 65)⟩,⟨Z1274,Z5254,Z1274,Z1274⟩,⟨Z2096,Z5825,Z2096,Z2096⟩,⟨(R u127 Z3050 127),Z7009,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4409 u90 90),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1453,(R Z5461 u96 96),Z1453,Z1453⟩,⟨Z2343,(R Z6211 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3239 63),(R Z7144 u74 74),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z705,Z4628,Z705,Z705⟩,⟨Z1770,(R Z5560 u90 90),Z1770,Z1770⟩,⟨(R u113 Z2531 113),(R (R Z6738 u68 68) u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,(R (R Z7270 u82 82) u118 118),Z3463,Z3463⟩⟩,⟨⟨Z948,(R Z5146 u96 96),Z948,Z948⟩,⟨Z1935,(R (R Z5722 u96 96) u102 102),Z1935,Z1935⟩,⟨(R Z2775 u22 22),(R (R Z6851 u68 68) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3684,Z7653,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4160,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1300,(R Z5277 u102 102),Z1300,Z1300⟩,⟨(R u106 Z2168 106),Z5864,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u116 Z3099 116),(R (R Z7037 u74 74) u82 82),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4462,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1497,Z5483,Z1497,Z1497⟩,⟨(R Z2370 u42 42),Z6535,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3264,(R Z7179 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),Z4710,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1812,(R Z5598 u96 96),Z1812,Z1812⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3525,Z7352,Z3525,Z3525⟩⟩,⟨⟨Z978,Z5167,Z978,Z978⟩,⟨Z2001,(R Z5745 u96 96),Z2001,Z2001⟩,⟨(R u127 Z2847 127),(R (R Z6883 u68 68) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3729,(R Z7707 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4238,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1370,Z5305,Z1370,Z1370⟩,⟨Z2214,(R (R Z6011 u68 68) u108 108),Z2214,Z2214⟩,⟨(R u127 Z3163 127),(R Z7076 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4538 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1536,(R (R Z5510 u90 90) u96 96),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6611 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7221 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z753 79),Z5072,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1839 u52 52),Z5638,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2681 116),(R Z6808 u68 68),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3613,(R Z7583 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z1063,(R Z5208 u90 90),Z1063,Z1063⟩,⟨Z2030,Z5764,Z2030,Z2030⟩,⟨(R u113 Z2940 113),(R Z6910 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3761,Z7747,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R Z7790 u108 108),(R u65 Z20 65)⟩,⟨(R u24 Z1191 24),(R Z5230 u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u8 Z2050 8),(R Z5807 u102 102),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u106 Z3005 106),Z6993,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z4362,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1412,Z5440,Z1412,Z1412⟩,⟨Z2303,(R Z6131 u74 74),Z2303,Z2303⟩,⟨(R Z3224 u118 118),(R (R Z7126 u74 74) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4592 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5542 u90 90) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6723 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R Z7251 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R Z885 u22 22),(R Z5127 u96 96),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1920 u102 102),(R (R Z5708 u96 96) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2705 49),(R (R Z6834 u68 68) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3654,Z7622,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R (R Z7844 u108 108) u118 118),(R u1 Z38 1)⟩,⟨(R Z1286 u90 90),(R (R Z5259 u96 96) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2108 u42 42),Z5832,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3061 127),(R Z7014 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R Z4414 u90 90),Z406,Z406⟩,⟨Z1470,Z5465,Z1470,Z1470⟩,⟨Z2348,Z6255,Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z7152 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z712,Z4638,Z712,Z712⟩,⟨Z1784,(R Z5572 u90 90),Z1784,Z1784⟩,⟨(R u113 Z2535 113),(R (R (R Z6743 u68 68) u74 74) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,(R (R Z7276 u82 82) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z952,Z5151,Z952,Z952⟩,⟨Z1939,(R Z5727 u96 96),Z1939,Z1939⟩,⟨(R Z2779 u22 22),(R (R Z6858 u68 68) u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3690,Z7667,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4180,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,(R Z5282 u102 102),Z1304,Z1304⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5911,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u116 Z3115 116),(R (R Z7042 u74 74) u82 82),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4492,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1503,Z5487,Z1503,Z1503⟩,⟨(R u106 Z2380 106),(R Z6551 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3268 63),(R Z7189 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4724,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R Z5603 u96 96),Z1817,Z1817⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6768 u68 68),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3572,Z7416,Z3572,Z3572⟩⟩,⟨⟨(R u116 Z1005 116),Z5178,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2007,(R Z5750 u96 96),Z2007,Z2007⟩,⟨Z2855,(R Z6891 u74 74),Z2855,Z2855⟩,⟨Z3735,(R Z7716 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4248,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,Z5309,Z1382,Z1382⟩,⟨Z2235,(R Z6027 u68 68),Z2235,Z2235⟩,⟨Z3175,(R Z7097 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R Z4546 u96 96),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5522 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6635 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R Z7226 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),(R Z5093 u102 102),(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨(R u116 Z1847 116),Z5650,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2685 116),(R Z6812 u68 68),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3618,Z7591,Z3618,Z3618⟩⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5212,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u8 Z2034 8),Z5776,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2952 113),(R (R Z6915 u82 82) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3765,Z7753,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,Z7802,(R u65 Z24 65)⟩,⟨(R u24 (R u8 Z1201 8) 24),(R Z5234 u90 90),(R u24 (R u8 Z1201 8) 24),(R u24 (R u8 Z1201 8) 24)⟩,⟨Z2064,(R Z5811 u102 102),Z2064,Z2064⟩,⟨(R u63 Z3023 63),Z6997,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4378 u90 90) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1420 u12 12),Z5444,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2318,(R Z6147 u74 74),Z2318,Z2318⟩,⟨(R Z3228 u118 118),(R Z7130 u74 74),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z671,(R Z4602 u102 102),Z671,Z671⟩,⟨Z1735,(R Z5547 u90 90),Z1735,Z1735⟩,⟨(R u49 Z2522 49),(R (R Z6729 u68 68) u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3451,(R Z7256 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R Z889 u22 22),Z5135,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1927,(R Z5713 u96 96),Z1927,Z1927⟩,⟨(R u113 Z2738 113),(R Z6839 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,Z7629,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1292,(R Z5264 u96 96),Z1292,Z1292⟩,⟨(R u106 Z2113 106),Z5853,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3071,Z7018,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),(R Z4428 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1481,Z5470,Z1481,Z1481⟩,⟨Z2356,Z6411,Z2356,Z2356⟩,⟨(R u127 Z3253 127),(R Z7157 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4680,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1788,(R Z5578 u90 90),Z1788,Z1788⟩,⟨Z2541,(R (R Z6749 u68 68) u82 82),Z2541,Z2541⟩,⟨Z3496,(R (R Z7286 u82 82) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z965,Z5156,Z965,Z965⟩,⟨Z1943,(R Z5731 u96 96),Z1943,Z1943⟩,⟨(R u63 Z2823 63),(R (R Z6864 u68 68) u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3703,Z7690,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4200 u90 90),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1308,Z5288,Z1308,Z1308⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R Z5960 u68 68) u74 74),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z7046 u74 74) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4518 u96 96) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,Z5498,Z1510,Z1510⟩,⟨(R u106 Z2387 106),Z6571,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3272 63),(R (R Z7200 u82 82) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),Z5061,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1822,(R Z5607 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2632 113),(R Z6775 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3579,(R Z7469 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R Z1046 u22 22),Z5183,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2015,(R Z5755 u102 102),Z2015,Z2015⟩,⟨(R Z2880 u52 52),(R Z6895 u74 74),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3742,Z7734,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4322,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,(R Z5418 u90 90),Z1392,Z1392⟩,⟨(R Z2240 u108 108),Z6063,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3195,(R Z7101 u74 74),Z3195,Z3195⟩⟩,⟨⟨Z618,(R Z4554 u102 102),Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5529 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2477,(R Z6655 u108 108),Z2477,Z2477⟩,⟨Z3326,(R (R Z7233 u82 82) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),Z5101,(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨Z1871,(R Z5657 u96 96),Z1871,Z1871⟩,⟨(R u116 Z2689 116),(R Z6817 u68 68),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3633,Z7597,Z3633,Z3633⟩⟩,⟨⟨Z1129,Z5217,Z1129,Z1129⟩,⟨Z2038,Z5783,Z2038,Z2038⟩,⟨(R u113 Z2958 113),Z6961,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3810,(R (R Z7761 u108 108) u118 118),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R Z7774 u118 118),(R u1 Z5 1)⟩,⟨(R Z1177 u88 88),(R Z5222 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u8 Z2043 8),(R Z5792 u102 102),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2988 u42 42),Z6970,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4334 u102 102),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1398,(R Z5425 u90 90),Z1398,Z1398⟩,⟨Z2259,(R Z6083 u108 108),Z2259,Z2259⟩,⟨Z3209,(R Z7117 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),Z4572,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5534 u90 90) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2501 u108 108),(R Z6687 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3352,(R Z7241 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5107 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1896,Z5669,Z1896,Z1896⟩,⟨(R u116 Z2694 116),(R (R Z6824 u68 68) u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3642,Z7606,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7817 u118 118),(R u65 Z29 65)⟩,⟨Z1259,Z5245,Z1259,Z1259⟩,⟨(R Z2081 u72 72),(R Z5816 u102 102),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u63 Z3037 63),Z7003,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4392 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5458 u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2330,(R Z6195 u82 82),Z2330,Z2330⟩,⟨(R u63 Z3235 63),(R Z7137 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z694,(R Z4612 u102 102),Z694,Z694⟩,⟨(R u106 Z1758 106),(R (R Z5556 u90 90) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2528 113),(R (R Z6735 u68 68) u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R Z7266 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z938,(R Z5143 u96 96),Z938,Z938⟩,⟨Z1932,(R (R Z5719 u96 96) u102 102),Z1932,Z1932⟩,⟨(R Z2750 u118 118),(R Z6847 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3680,Z7646,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),(R Z4148 u96 96),(R (R (R Z87 u68 68) u74 74) u82 82),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨Z1297,Z5273,Z1297,Z1297⟩,⟨Z2125,Z5858,Z2125,Z2125⟩,⟨(R Z3095 u52 52),(R Z7030 u108 108),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u65 Z452 65),Z4456,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1494,(R Z5478 u102 102),Z1494,Z1494⟩,⟨Z2364,Z6507,Z2364,Z2364⟩,⟨(R u127 Z3260 127),(R (R Z7172 u74 74) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4694,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1798,(R Z5585 u90 90),Z1798,Z1798⟩,⟨(R u49 Z2550 49),(R (R Z6755 u68 68) u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,Z7331,Z3517,Z3517⟩⟩,⟨⟨(R u24 Z971 24),(R Z5163 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1978,(R Z5742 u96 96),Z1978,Z1978⟩,⟨(R u127 Z2840 127),(R (R Z6874 u68 68) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3724,Z7698,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z194,(R Z4220 u102 102),Z194,Z194⟩,⟨Z1364,Z5302,Z1364,Z1364⟩,⟨Z2199,(R Z6003 u68 68),Z2199,Z2199⟩,⟨(R u127 Z3153 127),(R Z7069 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4532 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1525 u22 22),Z5506,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6587,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7218 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5069,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1831,(R Z5622 u102 102),Z1831,Z1831⟩,⟨(R u116 Z2678 116),(R (R Z6791 u68 68) u118 118),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3595,Z7577,Z3595,Z3595⟩⟩,⟨⟨(R u86 Z1057 86),Z5189,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2027,(R Z5760 u102 102),Z2027,Z2027⟩,⟨(R u49 Z2920 49),(R Z6907 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3758,(R Z7743 u108 108),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3831,(R Z7782 u108 108),(R u1 Z15 1)⟩,⟨(R u24 Z1187 24),(R (R Z5226 u90 90) u102 102),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2047,(R Z5804 u102 102),Z2047,Z2047⟩,⟨(R u106 Z2994 106),(R Z6987 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4354,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1405,(R Z5430 u90 90),Z1405,Z1405⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z6103 u74 74) u82 82),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3216,(R Z7121 u74 74),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z648 79),Z4584,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5539 u90 90) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2505 u108 108),(R Z6718 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3380,(R Z7248 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5112 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1917,(R Z5679 u102 102),Z1917,Z1917⟩,⟨(R u116 Z2698 116),(R Z6831 u68 68),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3649,Z7614,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R Z7828 u118 118),Z35⟩,⟨(R Z1282 u90 90),Z5255,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2104 u42 42),Z5828,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3051 127),Z7010,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),(R Z4411 u90 90),(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨Z1467,(R Z5462 u96 96),Z1467,Z1467⟩,⟨Z2344,(R Z6219 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R Z7145 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z706,Z4630,Z706,Z706⟩,⟨Z1771,(R Z5562 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2532 113),(R (R Z6739 u68 68) u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,(R Z7272 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z949,(R Z5147 u96 96),Z949,Z949⟩,⟨Z1936,(R (R Z5723 u96 96) u102 102),Z1936,Z1936⟩,⟨(R Z2776 u22 22),(R Z6852 u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3686,(R Z7655 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4168,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1301,(R Z5279 u102 102),Z1301,Z1301⟩,⟨(R u106 Z2170 106),Z5865,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u116 Z3106 116),(R (R Z7038 u74 74) u82 82),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4470 u96 96),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1499,Z5484,Z1499,Z1499⟩,⟨(R u106 Z2375 106),Z6539,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3265 63),(R Z7181 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4712,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1813,(R (R Z5599 u96 96) u102 102),Z1813,Z1813⟩,⟨(R u113 Z2575 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3547,Z7355,Z3547,Z3547⟩⟩,⟨⟨(R u24 Z981 24),Z5168,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2002,(R Z5747 u96 96),Z2002,Z2002⟩,⟨(R u127 Z2849 127),(R (R Z6884 u74 74) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3730,Z7711,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4240,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1371,Z5306,Z1371,Z1371⟩,⟨Z2215,(R Z6015 u68 68),Z2215,Z2215⟩,⟨(R u127 Z3164 127),(R Z7081 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4540 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1546 86),(R Z5518 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6615,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3316 u96 96),(R (R Z7222 u82 82) u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5088 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1843 u52 52),Z5639,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2682 116),(R Z6809 u68 68),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3614,Z7587,Z3614,Z3614⟩⟩,⟨⟨Z1075,Z5209,Z1075,Z1075⟩,⟨Z2031,Z5765,Z2031,Z2031⟩,⟨(R u113 Z2943 113),(R Z6911 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3762,(R Z7749 u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7798 u108 108),(R u65 Z21 65)⟩,⟨(R u24 (R u8 Z1192 8) 24),(R Z5231 u90 90),(R u24 (R u8 Z1192 8) 24),(R u24 (R u8 Z1192 8) 24)⟩,⟨Z2051,(R Z5808 u102 102),Z2051,Z2051⟩,⟨(R u106 Z3008 106),Z6994,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4366,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1415 u12 12),Z5441,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2304,(R Z6135 u74 74),Z2304,Z2304⟩,⟨(R Z3225 u118 118),(R Z7127 u74 74),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4597 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,(R Z5543 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2514 49),(R Z6724 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,(R (R Z7252 u82 82) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z886 u22 22),Z5128,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1922 u102 102),(R Z5709 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6835 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3656,(R Z7623 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1287,(R Z5260 u96 96),Z1287,Z1287⟩,⟨Z2109,Z5833,Z2109,Z2109⟩,⟨(R u127 Z3062 127),Z7015,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4415 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,Z5467,Z1471,Z1471⟩,⟨Z2350,(R Z6287 u118 118),Z2350,Z2350⟩,⟨(R u127 Z3249 127),(R (R Z7153 u74 74) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z713,Z4640,Z713,Z713⟩,⟨Z1785,(R Z5573 u90 90),Z1785,Z1785⟩,⟨(R u113 Z2537 113),(R (R (R Z6746 u68 68) u74 74) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,(R Z7277 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z960,Z5152,Z960,Z960⟩,⟨Z1940,(R Z5728 u96 96),Z1940,Z1940⟩,⟨Z2806,(R (R Z6861 u68 68) u118 118),Z2806,Z2806⟩,⟨Z3697,(R Z7671 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4184,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1305,(R Z5283 u102 102),Z1305,Z1305⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z5955 u68 68),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z7043 u74 74) u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z512,Z4504,Z512,Z512⟩,⟨Z1504,Z5495,Z1504,Z1504⟩,⟨(R u106 Z2381 106),Z6555,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3269 63),(R Z7193 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4728,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1818,(R Z5604 u96 96),Z1818,Z1818⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6769 u68 68),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3574,Z7422,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5179,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2009,(R Z5751 u96 96),Z2009,Z2009⟩,⟨Z2859,(R Z6892 u74 74),Z2859,Z2859⟩,⟨Z3738,Z7717,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4314 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,Z5310,Z1388,Z1388⟩,⟨(R Z2236 u108 108),(R Z6028 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3177,(R Z7098 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108),(R Z4548 u96 96),(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5523 u90 90) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,Z6639,Z2454,Z2454⟩,⟨Z3323,(R Z7227 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z761 15),Z5098,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u116 Z1850 116),(R Z5653 u96 96),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2686 116),(R (R Z6813 u68 68) u108 108),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3619,(R Z7592 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5213 u102 102),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2035,Z5779,Z2035,Z2035⟩,⟨(R u113 Z2953 113),(R Z6916 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3769,(R Z7754 u108 108),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7806 u118 118),(R u65 Z25 65)⟩,⟨(R u24 (R u8 Z1202 8) 24),(R Z5236 u96 96),(R u24 (R u8 Z1202 8) 24),(R u24 (R u8 Z1202 8) 24)⟩,⟨Z2073,(R Z5812 u102 102),Z2073,Z2073⟩,⟨(R u63 Z3024 63),(R Z6999 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4379 u90 90) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1428 76),Z5451,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2319,(R (R Z6151 u74 74) u108 108),Z2319,Z2319⟩,⟨(R Z3229 u118 118),(R Z7131 u74 74),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z682,(R Z4604 u102 102),Z682,Z682⟩,⟨(R Z1736 u42 42),(R Z5548 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2524 49),(R Z6730 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R Z7257 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z917,Z5137,Z917,Z917⟩,⟨Z1928,(R Z5714 u96 96),Z1928,Z1928⟩,⟨(R u113 Z2739 113),(R Z6840 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3666,(R Z7632 u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1293,(R Z5265 u96 96),Z1293,Z1293⟩,⟨(R u106 Z2115 106),Z5854,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3087,(R Z7020 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z446 65),Z4430,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1482,Z5471,Z1482,Z1482⟩,⟨Z2357,Z6423,Z2357,Z2357⟩,⟨(R u127 Z3254 127),(R (R Z7163 u74 74) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z720 u74 74),Z4682,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1789,(R Z5579 u90 90),Z1789,Z1789⟩,⟨(R u49 Z2546 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,(R (R Z7288 u82 82) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z966,(R Z5157 u102 102),Z966,Z966⟩,⟨Z1944,(R Z5738 u96 96),Z1944,Z1944⟩,⟨(R u63 Z2824 63),(R Z6865 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3704,Z7691,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4204,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1341,Z5289,Z1341,Z1341⟩,⟨Z2189,(R (R Z5963 u68 68) u82 82),Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R (R Z7047 u74 74) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4520 u96 96) u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1512,Z5499,Z1512,Z1512⟩,⟨Z2390,Z6575,Z2390,Z2390⟩,⟨(R u63 Z3273 63),(R Z7201 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5062 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1823,(R Z5608 u102 102),Z1823,Z1823⟩,⟨(R u113 Z2633 113),(R Z6778 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3585,Z7473,Z3585,Z3585⟩⟩,⟨⟨(R Z1048 u22 22),Z5185,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2016,(R Z5756 u102 102),Z2016,Z2016⟩,⟨(R u116 Z2891 116),(R (R Z6899 u74 74) u118 118),(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3746,(R Z7736 u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z247,(R Z4326 u96 96),Z247,Z247⟩,⟨Z1393,(R (R Z5420 u90 90) u96 96),Z1393,Z1393⟩,⟨Z2241,Z6067,Z2241,Z2241⟩,⟨Z3198,(R (R Z7102 u74 74) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z619 15),(R Z4556 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5530 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2478,Z6659,Z2478,Z2478⟩,⟨Z3327,(R Z7237 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z768 15),(R Z5103 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1873,(R Z5659 u96 96),Z1873,Z1873⟩,⟨(R u116 Z2690 116),(R Z6818 u68 68),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3635,Z7598,Z3635,Z3635⟩⟩,⟨⟨(R u24 Z1130 24),Z5218,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u8 Z2039 8),Z5786,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2961,Z6962,Z2961,Z2961⟩,⟨Z3811,(R Z7762 u108 108),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3828,(R Z7777 u108 108),(R u1 Z8 1)⟩,⟨(R Z1179 u88 88),(R Z5223 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2044,(R Z5793 u102 102),Z2044,Z2044⟩,⟨(R Z2989 u42 42),Z6973,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4336 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1399,(R Z5427 u90 90),Z1399,Z1399⟩,⟨(R Z2263 u42 42),Z6087,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3210,(R Z7118 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z645 79),Z4574,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5536 u90 90) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2502 u108 108),(R Z6695 u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3357,(R (R Z7243 u82 82) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5109 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,(R Z5676 u102 102),Z1897,Z1897⟩,⟨(R u116 Z2695 116),(R Z6828 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3644,Z7608,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7823 u108 108),(R u65 Z30 65)⟩,⟨Z1260,(R Z5247 u96 96),Z1260,Z1260⟩,⟨(R (R Z2082 u72 72) u102 102),Z5823,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u127 Z3045 127),(R Z7004 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4400 u90 90),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1447,(R Z5459 u96 96),Z1447,Z1447⟩,⟨Z2338,(R Z6203 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3237 63),(R Z7138 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z695,(R Z4616 u102 102),Z695,Z695⟩,⟨(R Z1761 u102 102),(R (R Z5557 u90 90) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2529 113),(R (R Z6736 u68 68) u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,(R (R Z7267 u82 82) u108 108),Z3460,Z3460⟩⟩,⟨⟨Z940,(R Z5144 u96 96),Z940,Z940⟩,⟨Z1933,(R (R Z5720 u96 96) u102 102),Z1933,Z1933⟩,⟨Z2761,(R Z6848 u68 68),Z2761,Z2761⟩,⟨Z3682,(R Z7647 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z88,Z4152,Z88,Z88⟩,⟨Z1298,Z5274,Z1298,Z1298⟩,⟨Z2135,Z5859,Z2135,Z2135⟩,⟨(R Z3096 u52 52),(R Z7032 u118 118),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R Z455 u74 74),Z4458,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1495,(R Z5479 u102 102),Z1495,Z1495⟩,⟨Z2368,Z6508,Z2368,Z2368⟩,⟨(R u127 Z3261 127),(R Z7177 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4696,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1799,(R Z5586 u90 90),Z1799,Z1799⟩,⟨(R u49 Z2551 49),(R (R Z6756 u68 68) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3521,Z7343,Z3521,Z3521⟩⟩,⟨⟨Z973,(R Z5164 u102 102),Z973,Z973⟩,⟨Z1998,(R Z5743 u96 96),Z1998,Z1998⟩,⟨(R u127 Z2841 127),(R (R (R Z6876 u68 68) u108 108) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3725,(R Z7700 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4224,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1366,Z5303,Z1366,Z1366⟩,⟨Z2210,(R Z6007 u68 68),Z2210,Z2210⟩,⟨(R u127 Z3154 127),(R Z7073 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4534 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1534 86),Z5507,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6595 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7219 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5070,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1833,(R Z5623 u102 102),Z1833,Z1833⟩,⟨(R u116 Z2679 116),(R Z6792 u68 68),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3596,Z7578,Z3596,Z3596⟩⟩,⟨⟨(R u86 Z1058 86),Z5190,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2028,Z5762,Z2028,Z2028⟩,⟨(R u49 Z2921 49),(R Z6908 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3759,Z7744,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3842,(R Z7787 u108 108),(R u1 Z18 1)⟩,⟨(R u24 (R u8 Z1188 8) 24),(R Z5227 u90 90),(R u24 (R u8 Z1188 8) 24),(R u24 (R u8 Z1188 8) 24)⟩,⟨(R u8 Z2048 8),(R Z5805 u102 102),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u106 Z2997 106),Z6991,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z300,Z4358,Z300,Z300⟩,⟨Z1407,(R Z5432 u96 96),Z1407,Z1407⟩,⟨Z2295,(R Z6111 u74 74),Z2295,Z2295⟩,⟨Z3219,(R Z7122 u74 74),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z656 79),Z4588,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5540 u90 90) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2509 49),(R Z6721 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3392,(R Z7249 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5113 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),Z5693,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 Z2699 116),(R Z6832 u68 68),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3651,Z7617,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,Z7829,(R u1 Z36 1)⟩,⟨(R Z1283 u90 90),Z5256,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2105 u42 42),Z5829,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3056 127),(R Z7011 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4412 u90 90),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1468,(R Z5463 u96 96),Z1468,Z1468⟩,⟨Z2345,(R (R Z6227 u82 82) u118 118),Z2345,Z2345⟩,⟨(R u63 Z3242 63),(R Z7146 u74 74),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z707,Z4634,Z707,Z707⟩,⟨Z1772,(R Z5563 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2533 113),(R (R Z6740 u68 68) u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,(R (R Z7273 u82 82) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z950,(R Z5148 u102 102),Z950,Z950⟩,⟨Z1937,(R (R Z5724 u96 96) u102 102),Z1937,Z1937⟩,⟨(R Z2777 u22 22),(R (R Z6854 u68 68) u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3688,Z7661,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z113,Z4172,Z113,Z113⟩,⟨Z1302,(R Z5280 u102 102),Z1302,Z1302⟩,⟨(R u106 Z2179 106),Z5866,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u116 Z3108 116),(R (R Z7040 u74 74) u82 82),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4472 u96 96),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1500,Z5485,Z1500,Z1500⟩,⟨Z2377,Z6543,Z2377,Z2377⟩,⟨(R u63 Z3266 63),(R (R Z7183 u82 82) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4716,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1814,(R Z5600 u96 96),Z1814,Z1814⟩,⟨Z2594,(R (R (R Z6762 u68 68) u82 82) u118 118),Z2594,Z2594⟩,⟨Z3553,(R Z7357 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u24 Z982 24),Z5169,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2004,(R Z5748 u96 96),Z2004,Z2004⟩,⟨(R u127 Z2850 127),(R Z6888 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3732,(R Z7713 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4242,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1375,Z5307,Z1375,Z1375⟩,⟨Z2229,(R (R Z6023 u68 68) u118 118),Z2229,Z2229⟩,⟨(R u127 Z3165 127),(R Z7095 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 (R (R Z612 u68 68) u74 74) 76),(R Z4542 u96 96),(R u76 (R (R Z612 u68 68) u74 74) 76),(R u76 (R (R Z612 u68 68) u74 74) 76)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5519 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6623 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R Z7223 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z757 79),(R Z5091 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1844 u52 52),Z5640,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2683 116),(R Z6810 u68 68),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3615,Z7588,Z3615,Z3615⟩⟩,⟨⟨(R u86 Z1110 86),Z5210,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2032,Z5774,Z2032,Z2032⟩,⟨(R u113 Z2946 113),(R (R Z6912 u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3763,Z7750,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,Z7799,(R u65 Z22 65)⟩,⟨(R u24 (R u8 Z1199 8) 24),(R Z5232 u90 90),(R u24 (R u8 Z1199 8) 24),(R u24 (R u8 Z1199 8) 24)⟩,⟨Z2061,(R Z5809 u102 102),Z2061,Z2061⟩,⟨(R Z3013 u90 90),Z6995,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4372 u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1416,Z5442,Z1416,Z1416⟩,⟨Z2316,(R Z6139 u74 74),Z2316,Z2316⟩,⟨Z3226,(R Z7128 u74 74),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z660 79),(R Z4598 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1733 u42 42),(R Z5545 u90 90),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2515 49),(R (R Z6726 u68 68) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,(R Z7253 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R Z887 u22 22),(R Z5129 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1923,(R Z5711 u96 96),Z1923,Z1923⟩,⟨(R u49 Z2707 49),(R (R Z6837 u68 68) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,(R Z7626 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1290,(R Z5262 u96 96),Z1290,Z1290⟩,⟨(R u106 Z2110 106),Z5834,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3063 127),Z7016,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4416 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1478,Z5468,Z1478,Z1478⟩,⟨Z2351,Z6311,Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R Z7154 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z717,Z4676,Z717,Z717⟩,⟨Z1786,(R Z5576 u90 90),Z1786,Z1786⟩,⟨(R u113 Z2538 113),(R (R Z6747 u68 68) u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,(R (R Z7283 u82 82) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z961,Z5153,Z961,Z961⟩,⟨Z1941,(R Z5729 u96 96),Z1941,Z1941⟩,⟨(R u63 Z2814 63),(R Z6862 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3699,(R (R Z7680 u108 108) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4194,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1306,(R Z5284 u102 102),Z1306,Z1306⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R Z5957 u68 68) u74 74),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3124,(R (R Z7044 u74 74) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z529 15),(R Z4514 u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1506,Z5496,Z1506,Z1506⟩,⟨Z2384,(R Z6563 u118 118),Z2384,Z2384⟩,⟨(R u63 Z3270 63),(R Z7195 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),Z5058,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1819,(R Z5605 u96 96),Z1819,Z1819⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6772 u68 68),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3575,Z7425,Z3575,Z3575⟩⟩,⟨⟨Z1023,Z5180,Z1023,Z1023⟩,⟨Z2010,(R Z5752 u96 96),Z2010,Z2010⟩,⟨(R u24 Z2863 24),(R Z6893 u74 74),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3739,(R Z7726 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4316 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1389,Z5311,Z1389,Z1389⟩,⟨(R Z2237 u108 108),(R Z6031 u74 74),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3186,(R Z7099 u74 74),Z3186,Z3186⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4550 u96 96),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5526 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2475,(R Z6647 u118 118),Z2475,Z2475⟩,⟨Z3324,(R Z7231 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z762 15),Z5099,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u116 Z1856 116),(R (R Z5654 u96 96) u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2687 116),(R Z6814 u68 68),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3620,(R Z7595 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5214,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2036,Z5780,Z2036,Z2036⟩,⟨(R u113 Z2955 113),(R Z6927 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3771,(R Z7757 u118 118),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R Z7808 u108 108),(R u65 Z26 65)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z5238 u102 102),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5813 u102 102),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u63 Z3025 63),Z7000,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4380 u90 90) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1429,(R Z5454 u96 96),Z1429,Z1429⟩,⟨Z2326,(R Z6155 u74 74),Z2326,Z2326⟩,⟨(R u63 Z3232 63),(R (R Z7132 u74 74) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z688,(R Z4606 u102 102),Z688,Z688⟩,⟨(R Z1737 u42 42),(R Z5549 u90 90),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2525 113),(R (R (R Z6731 u68 68) u74 74) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,(R Z7258 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z922,(R Z5138 u96 96),Z922,Z922⟩,⟨Z1929,(R Z5715 u96 96),Z1929,Z1929⟩,⟨(R u113 Z2743 113),(R Z6841 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3668,Z7642,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1294,(R Z5266 u96 96),Z1294,Z1294⟩,⟨(R u106 Z2116 106),Z5855,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3092 u52 52),Z7021,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4436 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,Z5472,Z1491,Z1491⟩,⟨Z2358,Z6445,Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R (R Z7166 u74 74) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z722 u74 74),Z4684,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1791,(R Z5581 u90 90),Z1791,Z1791⟩,⟨(R u49 Z2547 49),(R (R Z6752 u68 68) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3501,(R Z7289 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z967,(R Z5160 u102 102),Z967,Z967⟩,⟨Z1948,(R Z5739 u96 96),Z1948,Z1948⟩,⟨(R u63 Z2826 63),(R (R Z6867 u68 68) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,(R Z7692 u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4210 u96 96),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1343,Z5290,Z1343,Z1343⟩,⟨Z2191,(R Z5991 u68 68),Z2191,Z2191⟩,⟨(R u63 Z3140 63),(R (R (R Z7048 u74 74) u82 82) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4522 u96 96),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1513,Z5500,Z1513,Z1513⟩,⟨(R u106 Z2393 106),Z6579,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3274 63),(R Z7215 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5064 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1825,Z5614,Z1825,Z1825⟩,⟨(R u113 Z2634 113),(R Z6784 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,Z7568,Z3589,Z3589⟩⟩,⟨⟨(R u86 Z1051 86),Z5186,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2019,(R Z5757 u102 102),Z2019,Z2019⟩,⟨(R u116 Z2902 116),(R Z6900 u74 74),(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3747,(R Z7739 u118 118),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u8 Z249 8),(R Z4328 u96 96),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1394,(R Z5421 u90 90),Z1394,Z1394⟩,⟨Z2247,Z6071,Z2247,Z2247⟩,⟨Z3200,(R (R Z7105 u74 74) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z620 15),Z4558,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u24 Z1617 24),(R Z5531 u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2479,(R Z6667 u118 118),Z2479,Z2479⟩,⟨Z3328,(R Z7238 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5104 u90 90) u96 96),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1892,(R Z5660 u96 96),Z1892,Z1892⟩,⟨(R u116 Z2691 116),(R Z6819 u68 68),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3637,(R Z7600 u108 108),Z3637,Z3637⟩⟩,⟨⟨Z1167,Z5219,Z1167,Z1167⟩,⟨(R u8 Z2040 8),Z5787,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2965,Z6965,Z2965,Z2965⟩,⟨Z3813,(R Z7764 u118 118),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,Z7778,(R u1 Z9 1)⟩,⟨(R Z1180 u88 88),(R (R Z5224 u90 90) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u8 Z2045 8),(R Z5802 u102 102),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2990 u42 42),Z6976,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u86 Z281 86),Z4348,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1401,(R Z5428 u90 90),Z1401,Z1401⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6095 u118 118),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3213,(R Z7119 u74 74),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z646 79),Z4576,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5537 u90 90) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2503 u108 108),(R (R Z6713 u68 68) u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3359,(R (R Z7246 u82 82) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5110 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R Z5677 u102 102),Z1911,Z1911⟩,⟨(R u116 Z2696 116),(R Z6829 u68 68),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3645,Z7611,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R (R Z7825 u108 108) u118 118),(R u65 Z32 65)⟩,⟨Z1273,(R Z5249 u102 102),Z1273,Z1273⟩,⟨Z2083,Z5824,Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z7007 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4408 u90 90),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1452,(R Z5460 u96 96),Z1452,Z1452⟩,⟨Z2342,(R Z6207 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R (R Z7140 u74 74) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z697,(R Z4620 u102 102),Z697,Z697⟩,⟨Z1765,(R (R Z5558 u90 90) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2530 113),(R (R Z6737 u68 68) u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3462,(R Z7268 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z941,(R Z5145 u96 96),Z941,Z941⟩,⟨Z1934,(R (R Z5721 u96 96) u102 102),Z1934,Z1934⟩,⟨Z2767,(R Z6849 u68 68),Z2767,Z2767⟩,⟨Z3683,Z7652,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4156 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1299,Z5276,Z1299,Z1299⟩,⟨(R u106 Z2167 106),Z5863,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3097 u52 52),(R Z7036 u118 118),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R Z480 u12 12),Z4460,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1496,(R Z5480 u102 102),Z1496,Z1496⟩,⟨(R Z2369 u42 42),Z6519,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3263 127),(R Z7178 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4698,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,(R Z5587 u96 96),Z1808,Z1808⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6757 u68 68) u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3524,(R Z7351 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u24 Z976 24),Z5166,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1999,(R Z5744 u96 96),Z1999,Z1999⟩,⟨(R u127 Z2846 127),(R (R Z6877 u68 68) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3726,Z7705,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4232,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1369,Z5304,Z1369,Z1369⟩,⟨Z2212,(R (R Z6009 u68 68) u108 108),Z2212,Z2212⟩,⟨(R u127 Z3162 127),(R Z7075 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4536 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1535 86),Z5508,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6607,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7220 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z752 79),Z5071,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1836,(R Z5624 u102 102),Z1836,Z1836⟩,⟨(R u116 Z2680 116),(R Z6807 u68 68),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3598,Z7581,Z3598,Z3598⟩⟩,⟨⟨(R u86 Z1059 86),Z5191,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2029,Z5763,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6909 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3760,(R Z7746 u118 118),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R (R Z7789 u108 108) u118 118),(R u65 Z19 65)⟩,⟨(R u24 (R u8 Z1190 8) 24),(R Z5229 u90 90),(R u24 (R u8 Z1190 8) 24),(R u24 (R u8 Z1190 8) 24)⟩,⟨(R u8 Z2049 8),(R Z5806 u102 102),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u106 Z3003 106),Z6992,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4360,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1409,Z5433,Z1409,Z1409⟩,⟨Z2300,(R Z6119 u74 74),Z2300,Z2300⟩,⟨Z3222,(R (R Z7123 u74 74) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z657 79),(R Z4590 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5541 u90 90) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6722 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,(R Z7250 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5114 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),Z5699,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2700,(R Z6833 u68 68),Z2700,Z2700⟩,⟨Z3653,Z7619,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R Z7832 u118 118),(R u1 Z37 1)⟩,⟨(R Z1285 u90 90),(R Z5258 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2107 u42 42),Z5831,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3057 127),Z7012,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u8 Z375 8),(R Z4413 u90 90),(R u8 Z375 8),(R u8 Z375 8)⟩,⟨Z1469,(R Z5464 u102 102),Z1469,Z1469⟩,⟨Z2347,(R Z6231 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R (R Z7150 u74 74) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z711,Z4636,Z711,Z711⟩,⟨Z1773,(R Z5564 u90 90),Z1773,Z1773⟩,⟨(R u113 Z2534 113),(R (R Z6741 u68 68) u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R Z7274 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z951,Z5149,Z951,Z951⟩,⟨Z1938,(R Z5726 u96 96),Z1938,Z1938⟩,⟨(R Z2778 u22 22),(R Z6855 u68 68),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3689,(R Z7662 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4173,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1303,(R Z5281 u102 102),Z1303,Z1303⟩,⟨(R (R u106 Z2183 106) u108 108),Z5869,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u116 Z3112 116),(R (R Z7041 u74 74) u82 82),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R Z484 u42 42),Z4476,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1501,Z5486,Z1501,Z1501⟩,⟨Z2378,Z6547,Z2378,Z2378⟩,⟨(R u63 Z3267 63),(R Z7184 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4720,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1815,(R Z5602 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2610 49),(R (R Z6763 u68 68) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3561,(R Z7365 u108 108),Z3561,Z3561⟩⟩,⟨⟨(R u24 Z987 24),Z5171,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2006,(R Z5749 u96 96),Z2006,Z2006⟩,⟨(R u127 Z2852 127),(R Z6890 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,Z7714,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4244,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1376,Z5308,Z1376,Z1376⟩,⟨Z2230,(R Z6026 u68 68),Z2230,Z2230⟩,⟨(R u127 Z3166 127),(R Z7096 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108),(R Z4544 u96 96),(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5521 u90 90) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6631,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R (R Z7225 u82 82) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z758,Z5092,Z758,Z758⟩,⟨Z1845,Z5643,Z1845,Z1845⟩,⟨(R u116 Z2684 116),(R Z6811 u68 68),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3616,Z7590,Z3616,Z3616⟩⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5211 u96 96),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2033,Z5775,Z2033,Z2033⟩,⟨(R u113 Z2947 113),(R Z6913 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3764,(R Z7752 u118 118),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7801 u118 118),(R u65 Z23 65)⟩,⟨(R u24 Z1200 24),(R Z5233 u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2062,(R Z5810 u102 102),Z2062,Z2062⟩,⟨Z3018,(R Z6996 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4377 u90 90) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1419 u12 12),(R Z5443 u96 96),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2317,(R Z6143 u74 74),Z2317,Z2317⟩,⟨(R Z3227 u118 118),(R Z7129 u74 74),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z669,(R Z4600 u102 102),Z669,Z669⟩,⟨(R Z1734 u42 42),(R Z5546 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2518 49),(R Z6727 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R (R Z7255 u82 82) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z888,Z5134,Z888,Z888⟩,⟨Z1925,(R Z5712 u96 96),Z1925,Z1925⟩,⟨(R u49 Z2719 49),(R Z6838 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3663,(R Z7628 u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1291,(R Z5263 u96 96),Z1291,Z1291⟩,⟨(R u106 Z2112 106),Z5835,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3068,(R Z7017 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z424 1),(R Z4426 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1480,Z5469,Z1480,Z1480⟩,⟨Z2352,Z6323,Z2352,Z2352⟩,⟨(R u127 Z3252 127),(R (R Z7156 u74 74) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4678,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1787,(R Z5577 u90 90),Z1787,Z1787⟩,⟨(R u113 Z2540 113),(R (R Z6748 u68 68) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z964,Z5154,Z964,Z964⟩,⟨Z1942,(R Z5730 u96 96),Z1942,Z1942⟩,⟨(R u63 Z2815 63),(R Z6863 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,Z7688,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4196,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z5287,Z1307,Z1307⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R Z5959 u68 68) u74 74),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u63 Z3125 63),(R (R Z7045 u74 74) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4516 u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1507,Z5497,Z1507,Z1507⟩,⟨(R u106 Z2386 106),Z6567,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3271 63),(R Z7196 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5059 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1820,(R Z5606 u96 96),Z1820,Z1820⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6774 u68 68) u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3578,Z7428,Z3578,Z3578⟩⟩,⟨⟨(R Z1044 u22 22),Z5182,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2013,(R Z5753 u102 102),Z2013,Z2013⟩,⟨(R u24 Z2875 24),(R Z6894 u74 74),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3741,Z7733,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4318,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1390,Z5312,Z1390,Z1390⟩,⟨(R Z2238 u108 108),(R Z6035 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3194,(R Z7100 u74 74),Z3194,Z3194⟩⟩,⟨⟨(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108),(R Z4552 u96 96),(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5528 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2476,Z6651,Z2476,Z2476⟩,⟨Z3325,(R Z7232 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 (R u8 Z766 8) 15),Z5100,(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5655 u96 96),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u116 Z2688 116),(R (R Z6816 u68 68) u118 118),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3632,Z7596,Z3632,Z3632⟩⟩,⟨⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5216,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u8 Z2037 8),Z5781,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2956 113),Z6960,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3774,(R Z7759 u108 108),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R (R Z7810 u108 108) u118 118),(R u65 Z27 65)⟩,⟨Z1235,Z5243,Z1235,Z1235⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5814 u102 102),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u63 Z3035 63),Z7001,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4384 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1430 76),(R (R Z5455 u96 96) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2327,(R (R Z6163 u74 74) u118 118),Z2327,Z2327⟩,⟨(R u63 Z3233 63),(R (R Z7135 u74 74) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z689,(R Z4608 u102 102),Z689,Z689⟩,⟨(R u106 Z1752 106),(R Z5550 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2526 113),(R (R Z6732 u68 68) u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,(R (R Z7260 u82 82) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z927,(R (R Z5139 u96 96) u102 102),Z927,Z927⟩,⟨Z1930,(R Z5716 u96 96),Z1930,Z1930⟩,⟨(R u113 Z2744 113),(R (R Z6843 u68 68) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3672,Z7643,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1295,(R Z5267 u96 96),Z1295,Z1295⟩,⟨(R u106 Z2119 106),Z5856,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3093 u52 52),(R Z7025 u118 118),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z449 65),Z4448,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,(R Z5473 u102 102),Z1492,Z1492⟩,⟨Z2362,Z6447,Z2362,Z2362⟩,⟨(R u127 Z3257 127),(R (R Z7168 u74 74) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z723 u74 74),Z4688,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1796,(R Z5582 u90 90),Z1796,Z1796⟩,⟨(R u49 Z2548 49),(R (R Z6753 u68 68) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3505,(R (R Z7292 u82 82) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z969,(R Z5161 u102 102),Z969,Z969⟩,⟨Z1950,(R Z5740 u96 96),Z1950,Z1950⟩,⟨(R u127 Z2834 127),(R Z6868 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,(R Z7695 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4212 u96 96),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1344,Z5299,Z1344,Z1344⟩,⟨Z2192,(R Z5995 u68 68),Z2192,Z2192⟩,⟨(R u127 Z3151 127),(R (R (R Z7051 u74 74) u82 82) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4524 u96 96),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1516,Z5503,Z1516,Z1516⟩,⟨(R Z2398 u102 102),(R Z6583 u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3291 127),(R Z7216 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5067,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1827,Z5615,Z1827,Z1827⟩,⟨(R u113 Z2635 113),(R Z6785 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,Z7569,Z3591,Z3591⟩⟩,⟨⟨(R u86 Z1052 86),Z5187,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2024,(R Z5758 u102 102),Z2024,Z2024⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6904 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3749,Z7741,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u8 Z251 8),Z4330,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1395,(R (R Z5422 u90 90) u102 102),Z1395,Z1395⟩,⟨Z2248,Z6075,Z2248,Z2248⟩,⟨Z3201,(R Z7106 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),Z4560,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R (R Z5532 u90 90) u96 96),Z1629,Z1629⟩,⟨Z2494,(R Z6675 u108 108),Z2494,Z2494⟩,⟨Z3342,(R Z7239 u82 82),Z3342,Z3342⟩⟩,⟨⟨(R u79 Z788 79),(R Z5105 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1893,(R Z5662 u96 96),Z1893,Z1893⟩,⟨(R u116 Z2692 116),(R Z6820 u68 68),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3639,Z7601,Z3639,Z3639⟩⟩,⟨⟨Z1168,Z5220,Z1168,Z1168⟩,⟨Z2041,(R Z5790 u102 102),Z2041,Z2041⟩,⟨Z2966,(R Z6966 u108 108),Z2966,Z2966⟩,⟨Z3814,(R Z7768 u118 118),Z3814,Z3814⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28826 ok28826)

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
private def s31396 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 9002857882564526833714) (lf 57349)) (node (lf 1564833) (lf 783712100156801052) (lf 1564833) (lf 1564833)) (node (lf 466977) (lf 860277698713649172) (lf 466977) (lf 466977)) (node (lf 13282128667113555558440) (lf 7453223270889304653832) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 40133852274697) (lf 878301993364799516) (lf 1098989367538286666) (lf 40133852274697)) (node (lf 8486322021408760414342) (lf 4832264236) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920488879339913230) (lf 1098968476817285156) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926621122665) (lf 6272631652368769122316) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706439) (lf 136350381572148) (lf 13892706439) (lf 13892706439)) (node (lf 104465350082702) (lf 954865381221548084) (lf 104465350082702) (lf 104465350082702)) (node (lf 12618104422856248573974) (lf 1098983324385181746) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3285391) (lf 7305649324896429572116) (lf 3285391) (lf 3285391))) (node (node (lf 10330428900450345598996) (lf 756683905725431824) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136309) (lf 1004400582565707784) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053717661) (lf 1004423676470984774) (lf 139103053717661) (lf 139103053717661)) (node (lf 3522875) (lf 7748434241857140441124) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3441021) (lf 9002893914660080746552) (lf 1204363)) (node (lf 6509830173) (lf 981870486713958428) (lf 6509830173) (lf 6509830173)) (node (lf 13222035588) (lf 1004410478975811604) (lf 13222035588) (lf 13222035588)) (node (lf 7852679251) (lf 765686710423339016) (lf 7852679251) (lf 7852679251))) (node (node (lf 1006739467) (lf 107213658587176) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999397) (lf 927843783054671916) (lf 57728185999397) (lf 57728185999397)) (node (lf 102157552558725185994768402) (lf 1004418176765280294) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599019) (lf 7231889365801174908940) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 1008913531397734458) (lf 5570207763) (lf 5570207763)) (node (lf 92487031319405306755432466) (lf 1117010363385823284) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16644751572) (lf 105015709335608) (lf 16644751572) (lf 16644751572)) (node (lf 3178773) (lf 6936804515414115024916) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 7822203192758487072784) (lf 14698111115) (lf 14698111115)) (node (lf 94300641405253634983526424) (lf 945830694914506760) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1585337444088922204) (lf 1004423677276291154) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3293511) (lf 9002857874867945439268) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 107212047810576) (lf 7748542341442337062972) (lf 4630814725)) (node (lf 1400995) (lf 954855485616783400) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 1098983322371915796) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867061) (lf 9002857859474782650376) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7453250302387237781643) (lf 113262784528428) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32438747504683) (lf 1135020364117164076) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045651) (lf 1004410480452206634) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599029) (lf 9002839847275296391180) (lf 16980599029) (lf 16980599029))) (node (node (lf 46732801155093) (lf 1008922877850550356) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 1008926169741606984) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407790235) (lf 990895278490615868) (lf 138003407790235) (lf 138003407790235)) (node (lf 3440927) (lf 7748515297854340235284) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663780156267462668) (lf 1008892084880637976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138001260109995) (lf 1004392886252634124) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 5460866824533992112136) (lf 1892547) (lf 1892547)) (node (lf 3277139) (lf 990882084955062308) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617368583) (lf 13086654488) (lf 8117513256112264724548) (lf 2617368583)) (node (lf 56628540203047) (lf 927833887450136616) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 891817740586237988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554908754132) (lf 8117513223126915891208) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 85771370446980) (lf 954870335063883822) (lf 85771370446980) (lf 85771370446980)) (node (lf 4094009387) (lf 954858784151732270) (lf 4094009387) (lf 4094009387)) (node (lf 121510330785941) (lf 1004406082942500914) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056383) (lf 891789699013197836) (lf 2056383) (lf 2056383))) (node (node (lf 1677910035) (lf 783705503086870544) (lf 1677910035) (lf 1677910035)) (node (lf 11437512781245968597014) (lf 12818645087) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 53332555767837) (lf 990899676537126980) (lf 53332555767837) (lf 53332555767837)) (node (lf 3309867) (lf 7231871364596804927524) (lf 3309867) (lf 3309867))) (node (node (lf 121508719730837) (lf 136347495268376) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094009373) (lf 1004411577950584844) (lf 4094009373) (lf 4094009373)) (node (lf 7986815079) (lf 6789068426640514777096) (lf 7986815079) (lf 7986815079)) (node (lf 3408225) (lf 9002956955159259398182) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155655) (lf 3309941) (lf 9002920932959310135346) (lf 155655)) (node (lf 1564827) (lf 85766739165212) (lf 1564827) (lf 1564827)) (node (lf 565315) (lf 747678908379611156) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 9002749773083725561864) (lf 1925227) (lf 1925227))) (node (node (lf 79791760605864921497911300) (lf 954870333855924252) (lf 1098999263142936668) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 119852807651372) (lf 31338833174565) (lf 31338833174565)) (node (lf 999912930287337614) (lf 1004400584578973734) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872528070710259417144) (lf 7231862344203410636812) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1140957193) (lf 107214598111286) (lf 1140957193) (lf 1140957193)) (node (lf 385065) (lf 116553870278708) (lf 385065) (lf 385065)) (node (lf 16577650887) (lf 882810542673657912) (lf 16577650887) (lf 16577650887)) (node (lf 3178761) (lf 738671709728833556) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 9150341744470226436112) (lf 1269787) (lf 1269787)) (node (lf 31339772715033) (lf 860290892048072712) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135030266232520860) (lf 1098987173548294214) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3440961) (lf 7231952429390097743908) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3383707) (lf 8117513249515194957880) (lf 1597587)) (node (lf 270353) (lf 837755297430192156) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 909832138022010900) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577896691) (lf 9002812823478508863496) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033287691) (lf 1008913530189774888) (lf 5033287691) (lf 5033287691)) (node (lf 7046766601) (lf 1135009369000722476) (lf 7046766601) (lf 7046766601)) (node (lf 120410953392339) (lf 105014501376038) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315707) (lf 765688909446594572) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 117660831105096) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177395601554) (lf 1117015860944044084) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 1099000916973879352) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375385) (lf 7748461254658811691028) (lf 3375385) (lf 3375385))) (node (node (lf 15944730714125) (lf 927820693310439440) (lf 15944730714125) (lf 15944730714125)) (node (lf 16644513974) (lf 1004423672310235144) (lf 16644513974) (lf 16644513974)) (node (lf 1843361) (lf 1098993770618060882) (lf 1843361) (lf 1843361)) (node (lf 3162443) (lf 8117450188125295378468) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 927848735286345744) (lf 990895279094595644) (lf 13221568645)) (node (lf 88255274414894044227608610) (lf 1116985074618040360) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 40136939708425) (lf 860280998322323492) (lf 40136939708425) (lf 40136939708425)) (node (lf 112434676557187077582389332) (lf 8117450172732132589576) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1946263563) (lf 119859854393388) (lf 1946263563) (lf 1946263563)) (node (lf 90067113590792198824411146) (lf 1117009263874179116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 64327135158293) (lf 1004413778987139114) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549853) (lf 7748479264659274694668) (lf 16980549853) (lf 16980549853))) (node (node (lf 83418980840614172431630340) (lf 1008923977362178134) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 8265105228598277226574) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029609626) (lf 1098981670956818492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195173) (lf 891794097059708948) (lf 3195173) (lf 3195173))) (node (node (lf 121506572230805) (lf 819747494782369816) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 765688908842614796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 6936606350433440595976) (lf 1925283) (lf 1925283)) (node (lf 3359063) (lf 801732000116785190) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208302727) (lf 113262784528408) (lf 9003002007648207601732) (lf 11208302727)) (node (lf 100617059377319) (lf 95661001654316) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982089117834) (lf 909817291058266148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147447) (lf 1098953083654569992) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 1116999921649516590) (lf 3154255887) (lf 3154255887)) (node (lf 4094009381) (lf 963865983540854830) (lf 4094009381) (lf 4094009381)) (node (lf 16443482325) (lf 891817741525762098) (lf 16443482325) (lf 16443482325)) (node (lf 137455464071358) (lf 9002920912068589207564) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 5838921751) (lf 1008885487810838544) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 1004379691844468744) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369941) (lf 122608700686404) (lf 8389369941) (lf 8389369941)) (node (lf 3162419) (lf 747687705076613156) (lf 3162419) (lf 3162419))) (node (node (lf 8117414157133615939732) (lf 4832264216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570745373) (lf 945860934504169484) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 7453151213295266594824) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 7231970447087142141994) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 8117414170323392626744) (lf 1138821)) (node (lf 1826967) (lf 1008892084880769052) (lf 1826967) (lf 1826967)) (node (lf 1614019) (lf 801722103908155412) (lf 1614019) (lf 1614019)) (node (lf 1925291) (lf 747672311913824264) (lf 1925291) (lf 1925291))) (node (node (lf 92918464454789) (lf 1135014318951071772) (lf 92918464454789) (lf 92918464454789)) (node (lf 2751782921) (lf 837769590141796396) (lf 2751782921) (lf 2751782921)) (node (lf 1843345) (lf 1004406082137194534) (lf 1843345) (lf 1843345)) (node (lf 16712130745) (lf 8117306059743079727116) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731940489) (lf 981891933365026870) (lf 9731940489) (lf 9731940489)) (node (lf 335889) (lf 136347495497780) (lf 335889) (lf 335889)) (node (lf 9076798001593970114710) (lf 891813887665029176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 9002758786880050085908) (lf 3326217) (lf 3326217))) (node (node (lf 6107389979) (lf 79169669398544) (lf 6107389979) (lf 6107389979)) (node (lf 3825639449) (lf 1004410478170505224) (lf 3825639449) (lf 3825639449)) (node (lf 778331) (lf 990902975072010314) (lf 778331) (lf 778331)) (node (lf 3178821) (lf 828752498369429540) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 107212047581200) (lf 7305793462074738245692) (lf 1409359877)) (node (lf 15100813469) (lf 1134992876326420508) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 945837291984273428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577880275) (lf 8117396129536604045320) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403029131) (lf 13086654508) (lf 10403029131) (lf 10403029131)) (node (lf 101716168335497) (lf 123151745351724) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092909203) (lf 1098969576328912934) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298289549712696230074) (lf 9002812825677532119052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013756563) (lf 136352529055816) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 9150539923744552026166) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357895706) (lf 891817742196850748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522841) (lf 7231970434992514236436) (lf 3522841) (lf 3522841))) (node (node (lf 33537319477269) (lf 1134986279256490000) (lf 33537319477269) (lf 33537319477269)) (node (lf 1531963) (lf 1098983321566609416) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 120953259155548) (lf 876647) (lf 876647)) (node (lf 3342667) (lf 9002902910864219226148) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 1008913528579162128) (lf 7748524331441874059332) (lf 11074183301)) (node (lf 11275640994) (lf 8264925063722461151272) (lf 11275640994) (lf 11275640994)) (node (lf 1477237857281687560) (lf 860288694903832612) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 112434676557187076642734132) (lf 7748524298456525225992) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3020136461) (lf 136352529055788) (lf 3020136461) (lf 3020136461)) (node (lf 102816082649227) (lf 1135024762163740716) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 1004423674591936554) (lf 64327135043605) (lf 64327135043605)) (node (lf 1139548161054572732) (lf 7305793435686459179020) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 117108525670533) (lf 1117012567442522202) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325524299813) (lf 9150548947436481200212) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057755) (lf 1004411581708681284) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326245) (lf 9002920916466635718676) (lf 3326245) (lf 3326245))) (node (node (lf 88521223348365) (lf 100059182366744) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124085) (lf 1004403881369075724) (lf 4094124085) (lf 4094124085)) (node (lf 7852597349) (lf 7748263089678137262088) (lf 7852597349) (lf 7852597349)) (node (lf 3539287) (lf 7305793449980110340134) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208417415) (lf 119859854393368) (lf 990900776652734534) (lf 11208417415)) (node (lf 127005875314855) (lf 927837185984806956) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241738821) (lf 1004418176631062564) (lf 6241738821) (lf 6241738821)) (node (lf 16712130775) (lf 6936642381429482881036) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301723143) (lf 107214866432052) (lf 5301723143) (lf 5301723143)) (node (lf 1433647) (lf 837769590141796404) (lf 1433647) (lf 1433647)) (node (lf 16443416725) (lf 945860937054306354) (lf 16443416725) (lf 16443416725)) (node (lf 8658034785) (lf 990868890815528972) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642887) (lf 702640710196887568) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 860277697908342792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 909835989198389318) (lf 139103322218715) (lf 139103322218715)) (node (lf 3309875) (lf 7231889378995314442276) (lf 3309875) (lf 3309875))) (node (node (lf 270363) (lf 136347495333912) (lf 270363) (lf 270363)) (node (lf 138551150198940) (lf 990868890211549196) (lf 138551150198940) (lf 138551150198940)) (node (lf 135255433986214) (lf 9002677715489687502856) (lf 135255433986214) (lf 135255433986214)) (node (lf 3260771) (lf 846770195413827626) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 7453367412465659838520) (lf 1138823)) (node (lf 1318945) (lf 6862972507520915324956) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 860290892853379092) (lf 1613893) (lf 1613893)) (node (lf 2072811) (lf 6936741458422261956616) (lf 2072811) (lf 2072811))) (node (node (lf 92368171745412) (lf 107213658357800) (lf 92368171745412) (lf 92368171745412)) (node (lf 3825541157) (lf 1008906378532012076) (lf 3825541157) (lf 3825541157)) (node (lf 50033483997203) (lf 891803992060379174) (lf 50033483997203) (lf 50033483997203)) (node (lf 8389615707) (lf 6936723446222775697420) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 107214866546746) (lf 1204243) (lf 1204243)) (node (lf 32439284424723) (lf 981901273039798324) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711950549) (lf 945860937456959544) (lf 16711950549) (lf 16711950549)) (node (lf 3375377) (lf 7231925398996240449556) (lf 3375377) (lf 3375377))) (node (node (lf 14698127515) (lf 1008885487811002384) (lf 14698127515) (lf 14698127515)) (node (lf 3825541145) (lf 909832137216704520) (lf 3825541145) (lf 3825541145)) (node (lf 1827035) (lf 1098989372571549770) (lf 1827035) (lf 1827035)) (node (lf 3342661) (lf 7453331372673524531236) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 89619861700624) (lf 882808888037507132) (lf 2483134469)) (node (lf 352291) (lf 819747494782402600) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 1004423673115541524) (lf 127008023109831) (lf 127008023109831)) (node (lf 16309182643) (lf 7305757404690416893960) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 107214866432044) (lf 13624270987) (lf 13624270987)) (node (lf 828755251310133384) (lf 963883575726948396) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8929206032956583854226) (lf 860290894329774122) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 14020102025499227619388) (lf 7453313345080875483148) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 15944596496403) (lf 1117005970372755534) (lf 15944596496403) (lf 15944596496403)) (node (lf 33538661834773) (lf 963886874261880904) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733373595) (lf 1004413780195098684) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473693) (lf 846758100785922068) (lf 3473693) (lf 3473693))) (node (node (lf 51131384569877) (lf 963849490866438160) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399648939) (lf 666609717040283660) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 1099000919389798492) (lf 942187) (lf 942187)) (node (lf 3457359) (lf 9002920925262728740900) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1006706695) (lf 10939105304) (lf 7748542345840383574084) (lf 1006706695)) (node (lf 1368103) (lf 981877083783725096) (lf 1368103) (lf 1368103)) (node (lf 5302214667) (lf 1004406082002976804) (lf 5302214667) (lf 5302214667)) (node (lf 139104933028053) (lf 7748542312855034740744) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 702640716170477700) (lf 878301994572759086) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 1135030259721961516) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16443416787) (lf 1099000916034355242) (lf 16443416787) (lf 16443416787)) (node (lf 974959) (lf 882782499758440460) (lf 974959) (lf 974959))) (node (node (lf 116558232961156) (lf 1135043458626453624) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339772796967) (lf 9298140915524447191126) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 945863686705791044) (lf 6241869853) (lf 6241869853)) (node (lf 3326247) (lf 9003001981259928535060) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682637) (lf 116553870049304) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860061) (lf 882782499154460684) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 6051198663690790535176) (lf 7852564517) (lf 7852564517)) (node (lf 3490139) (lf 909818391173873702) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852209159) (lf 89620667007004) (lf 945866979402203210) (lf 40133852209159)) (node (lf 127005875298439) (lf 1116988373152940076) (lf 127005875298439) (lf 127005875298439)) (node (lf 182525104832524) (lf 105014367158308) (lf 182525104832524) (lf 182525104832524)) (node (lf 16577781975) (lf 8117234002149041668108) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 116561319460916) (lf 11745239183) (lf 11745239183)) (node (lf 11142328842320922066958) (lf 1008906378532012084) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 134704470204565) (lf 1004423675128807474) (lf 134704470204565) (lf 134704470204565)) (node (lf 3187075) (lf 6567779561946705330196) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 9150287701274697891856) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515577) (lf 1004393985495842824) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 945864779774967878) (lf 139103053766813) (lf 139103053766813)) (node (lf 3522871) (lf 6789203550022498926628) (lf 3522871) (lf 3522871))) (node (node (lf 10551960966120767406094) (lf 1135009369000722456) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1564859) (lf 122604942589964) (lf 1564859) (lf 1564859)) (node (lf 66527500738633) (lf 6789140484234552836104) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211625) (lf 6936804531906789441586) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90117) (lf 3178869) (lf 9002893911361545863218) (lf 90117)) (node (lf 1826977) (lf 85765396987932) (lf 1826977) (lf 1826977)) (node (lf 1056825) (lf 738671709124853780) (lf 1056825) (lf 1056825)) (node (lf 108807751456828358694338600) (lf 7748371176069194350600) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 40134926016521) (lf 837759151358033948) (lf 990907373722501202) (lf 40134926016521)) (node (lf 8486322024707295297670) (lf 113254932578348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 1099000915631702052) (lf 13893198023) (lf 13893198023)) (node (lf 66528306077753) (lf 6567779557548658819084) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892968591) (lf 136352529055796) (lf 13892968591) (lf 13892968591)) (node (lf 104465350049934) (lf 1008908577555300404) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430134471) (lf 1099000916571226162) (lf 14430134471) (lf 14430134471)) (node (lf 3293443) (lf 7453223277486374420500) (lf 3293443) (lf 3293443))) (node (node (lf 10330428896601853558792) (lf 756683907067609104) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655849) (lf 860288693024784392) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266232520916) (lf 108864469794886) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3350935) (lf 801730900605157412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3506557) (lf 8117459206319666413624) (lf 1335435)) (node (lf 2214797329) (lf 1008892084880834588) (lf 2214797329) (lf 2214797329)) (node (lf 116561454579844) (lf 891817739512496148) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852679219) (lf 9002776794681489833992) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 927848736896958504) (lf 2885787659) (lf 2885787659)) (node (lf 57727112224777) (lf 954865381221548076) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438002440724053245970) (lf 990896932522786854) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599003) (lf 7305676342096147333132) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570453523) (lf 1135014320964337722) (lf 5570453523) (lf 5570453523)) (node (lf 102816619585683) (lf 1008926169741606964) (lf 102816619585683) (lf 102816619585683)) (node (lf 16644833494) (lf 101162049855544) (lf 16644833494) (lf 16644833494)) (node (lf 3277077) (lf 7231952420594004721684) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 8264925050528321617936) (lf 14698373275) (lf 14698373275)) (node (lf 136901614297257) (lf 1004418174752014344) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695200) (lf 115461539561554) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3342663) (lf 7305793448880598712356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 878301992559493136) (lf 9002920938456868274236) (lf 9463472261)) (node (lf 1466531) (lf 963862685005742120) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 1099000914557960212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528306044981) (lf 7305793433487435923464) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1155085) (lf 116561319460908) (lf 1155085) (lf 1155085)) (node (lf 32438747488267) (lf 963886874261880876) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132995624981) (lf 891817740988891178) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067245789) (lf 7231970430594467725324) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 46732801187861) (lf 1117009268907638868) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538930286629) (lf 1135026961187029064) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675210) (lf 1004423675799896124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490079) (lf 8117450179329202356244) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736230924) (lf 92361929850904) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001260109979) (lf 860278797688422412) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 6051162634893771505672) (lf 1892515) (lf 1892515)) (node (lf 3293523) (lf 9003001990056021557284) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4765048839) (lf 107214597963800) (lf 945863680867319876) (lf 4765048839)) (node (lf 88859811120685952419553314) (lf 963862685005971496) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 129207314800843) (lf 891802892548751396) (lf 129207314800843) (lf 129207314800843)) (node (lf 138555110105300) (lf 9002956938666584981512) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 85771571798148) (lf 981880387217866798) (lf 85771571798148) (lf 85771571798148)) (node (lf 3020251149) (lf 1116988373152989230) (lf 3020251149) (lf 3020251149)) (node (lf 117112149942421) (lf 882810542271004722) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023647) (lf 7748542315054057996300) (lf 2023647) (lf 2023647))) (node (node (lf 1677910023) (lf 79168327057424) (lf 1677910023) (lf 1677910023)) (node (lf 101717107957927) (lf 134153237332063) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 1004423676336767044) (lf 8389402717) (lf 8389402717)) (node (lf 3326251) (lf 7453232293481722200100) (lf 3326251) (lf 3326251))) (node (node (lf 121508719730829) (lf 138546786959384) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107757) (lf 909832137485139980) (lf 8389107757) (lf 8389107757)) (node (lf 7047274567) (lf 6936642379230459625480) (lf 7047274567) (lf 7047274567)) (node (lf 3440993) (lf 1098969576328986662) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3342709) (lf 1098976173398753330) (lf 155659)) (node (lf 1826971) (lf 927827290380140572) (lf 1826971) (lf 1826971)) (node (lf 581699) (lf 1004393986301149204) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 6272640657369000624136) (lf 7181262891) (lf 7181262891))) (node (node (lf 79791760605869319544422404) (lf 981891931620196380) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 123151745187884) (lf 22542605918217) (lf 22542605918217)) (node (lf 1843407) (lf 860288695038050342) (lf 1843407) (lf 1843407)) (node (lf 13872528070710125199416) (lf 7305649320498383061004) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10035172900632860393480) (lf 927848737836482614) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 385041) (lf 117653516124212) (lf 385041) (lf 385041)) (node (lf 14430036119) (lf 882806688410271800) (lf 14430036119) (lf 14430036119)) (node (lf 3211529) (lf 9002749779680795328532) (lf 3211529) (lf 3211529))) (node (node (lf 3959660571) (lf 783705503087034384) (lf 3959660571) (lf 3959660571)) (node (lf 66524279136297) (lf 1004406080123928584) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232471708) (lf 1098987168514957382) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3506497) (lf 7305739405685070168100) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 9002956965054864048184) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 8264979100320919928860) (lf 6509830161) (lf 6509830161)) (node (lf 47833655336967) (lf 909808494965243924) (lf 47833655336967) (lf 47833655336967)) (node (lf 16846332147) (lf 6936804508817045258248) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033385995) (lf 95668450738220) (lf 5033385995) (lf 5033385995)) (node (lf 57728185999369) (lf 113254932742188) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092925651) (lf 91266445205542) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846250203) (lf 9002776796880513089548) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161191059) (lf 119859854393416) (lf 14161191059) (lf 14161191059)) (node (lf 1089973376418857106) (lf 1135030259721961524) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278171) (lf 882810542942093372) (lf 51133398278171) (lf 51133398278171)) (node (lf 3424537) (lf 8117396136133673811988) (lf 3424537) (lf 3424537))) (node (node (lf 33537051025429) (lf 954842291477315600) (lf 33537051025429) (lf 33537051025429)) (node (lf 136351858475176) (lf 105012488110088) (lf 136351858475176) (lf 136351858475176)) (node (lf 843877) (lf 1098993765584724050) (lf 843877) (lf 843877)) (node (lf 3195211) (lf 882795693897973796) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 954870333050617872) (lf 9003002003250161090620) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 1134999473395957800) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 1004396186398179364) (lf 57729259986953) (lf 57729259986953)) (node (lf 112434676557187077582389300) (lf 882780300735184904) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3020005387) (lf 123156241842220) (lf 3020005387) (lf 3020005387)) (node (lf 90068884532267570048622626) (lf 1135023662652096556) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327672045637) (lf 945860936517435434) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549821) (lf 8117414146134136815628) (lf 16980549821) (lf 16980549821))) (node (node (lf 83418980840616371454885892) (lf 1117010368419266646) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325255864357) (lf 8265123242996786741326) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956382669815962) (lf 1099000917242314812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227941) (lf 9002902902068126203924) (lf 3227941) (lf 3227941))) (node (node (lf 103914386186381) (lf 1116985074618007576) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 860285394758287372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 7231754255613330292744) (lf 1990851) (lf 1990851)) (node (lf 3408215) (lf 828753597881057318) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355786375) (lf 116561319460888) (lf 1098986069003403332) (lf 13355786375)) (node (lf 96218610196615) (lf 819750793317302316) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053955576127045770) (lf 1004413778584485924) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986667575) (lf 6051198665889813790732) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 1135002774548742190) (lf 5301739535) (lf 5301739535)) (node (lf 3020201997) (lf 1008901980485648430) (lf 3020201997) (lf 3020201997)) (node (lf 14832803989) (lf 1004411580500721714) (lf 14832803989) (lf 14832803989)) (node (lf 8658067577) (lf 8117513225325939146764) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 1116971880478343184) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 860268901815189512) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820701) (lf 1098986074036666436) (lf 6241820701) (lf 6241820701)) (node (lf 3195187) (lf 6567806592340562624548) (lf 3195187) (lf 3195187))) (node (node (lf 8117414157133615939724) (lf 116553870114840) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 945832893937762316) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781959) (lf 7748299118475156291592) (lf 16577781959) (lf 16577781959)) (node (lf 3539297) (lf 7305757423382114566186) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 846777891995222072) (lf 1204357)) (node (lf 1564815) (lf 1116978477548273692) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 1004400583371014164) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 9002758780282980319240) (lf 16846250187) (lf 16846250187))) (node (node (lf 756683911430455428) (lf 92361929850915) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7046766631) (lf 100060390408236) (lf 7046766631) (lf 7046766631)) (node (lf 15034073232) (lf 882810541465698342) (lf 15034073232) (lf 15034073232)) (node (lf 16712114361) (lf 738667311682322444) (lf 16712114361) (lf 16712114361))) (node (node (lf 10805715085) (lf 1008913531129298998) (lf 10805715085) (lf 10805715085)) (node (lf 1369119578441187344) (lf 138546787188788) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 15101255893) (lf 1004411580903374904) (lf 15101255893) (lf 15101255893)) (node (lf 3178765) (lf 6789167512429386874900) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 954842291477250064) (lf 10537361555) (lf 10537361555)) (node (lf 8120639541) (lf 891817738707189768) (lf 8120639541) (lf 8120639541)) (node (lf 778327) (lf 1004423676739420234) (lf 778327) (lf 778327)) (node (lf 3195205) (lf 9002839860469435924516) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 734172510832263184) (lf 7453367414664683094076) (lf 2483101701)) (node (lf 123156108116112) (lf 9298140883638609985564) (lf 123156108116112) (lf 123156108116112)) (node (lf 98531217785703672605851654) (lf 1004418175557320724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577880243) (lf 828737105206640648) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 100066497314860) (lf 11476770955) (lf 11476770955)) (node (lf 101716168319113) (lf 136347495497772) (lf 101716168319113) (lf 101716168319113)) (node (lf 8929206034056162730178) (lf 1099000915765919782) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2072701) (lf 6936804511016068513804) (lf 2072701) (lf 2072701))) (node (node (lf 14161240211) (lf 954876383787122766) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579221) (lf 1135009369000837178) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439179) (lf 891816086688284732) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375389) (lf 7305757411287486660628) (lf 3375389) (lf 3375389))) (node (node (lf 51129505521685) (lf 9150404794865009737744) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064487979) (lf 1098953083654496264) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 122610311299164) (lf 942183) (lf 942183)) (node (lf 3391821) (lf 7748542328248197529636) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 1116999919636250640) (lf 8117459212916736180292) (lf 13221666949)) (node (lf 92370051022980) (lf 9297942731852075089960) (lf 92370051022980) (lf 92370051022980)) (node (lf 1663051) (lf 828752497765449764) (lf 1663051) (lf 1663051)) (node (lf 139104933028083) (lf 8117459179931387346952) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 80999653353768227677749252) (lf 138551552344108) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167055019) (lf 1008926169741606956) (lf 129205167055019) (lf 129205167055019)) (node (lf 12544308438262509764628) (lf 105014769811498) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1056887) (lf 7453367388276404027404) (lf 1056887) (lf 1056887))) (node (node (lf 85771907383428) (lf 1135026965952036954) (lf 85771907383428) (lf 85771907383428)) (node (lf 64325524299797) (lf 8265123246295321624660) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555816989) (lf 909834889686761540) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162407) (lf 8117513229723985657876) (lf 3162407) (lf 3162407))) (node (node (lf 103914654638229) (lf 102258474057752) (lf 103914654638229) (lf 103914654638229)) (node (lf 4094124077) (lf 860290892316508172) (lf 4094124077) (lf 4094124077)) (node (lf 7047258181) (lf 8117197971152999383048) (lf 7047258181) (lf 7047258181)) (node (lf 3359067) (lf 882796793409601574) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 123158389325848) (lf 9003002008747719229510) (lf 13355901063)) (node (lf 127004935774343) (lf 954858784151683116) (lf 127004935774343) (lf 127004935774343)) (node (lf 5033730061) (lf 990896932388569124) (lf 5033730061) (lf 5033730061)) (node (lf 16712130743) (lf 7231790286609372577804) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 13086818356) (lf 5301985295) (lf 5301985295)) (node (lf 3154468903) (lf 100060390408244) (lf 3154468903) (lf 3154468903)) (node (lf 134705007206597) (lf 1004418177570586674) (lf 134705007206597) (lf 134705007206597)) (node (lf 1056889) (lf 9003001976861882023948) (lf 1056889) (lf 1056889))) (node (node (lf 14429905047) (lf 702640711539064848) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 738665112055087112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 909835982755938374) (lf 123709890977949) (lf 123709890977949)) (node (lf 3359031) (lf 7305676355290286866468) (lf 3359031) (lf 3359031))) (node (node (lf 270359) (lf 100060390408216) (lf 270359) (lf 270359)) (node (lf 138551150198940) (lf 1004423672578670604) (lf 138551150198940) (lf 138551150198940)) (node (lf 66527500755017) (lf 6125057697579801018376) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309923) (lf 7305793452179133595690) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 7748515317645549535288) (lf 1204359)) (node (lf 2214830105) (lf 819740897712701468) (lf 2214830105) (lf 2214830105)) (node (lf 5704851525) (lf 1004406080929234964) (lf 5704851525) (lf 5704851525)) (node (lf 2064618) (lf 7231889363602151653384) (lf 2064618) (lf 2064618))) (node (node (lf 92368641532038) (lf 878297596123529256) (lf 92368641532038) (lf 92368641532038)) (node (lf 2751766537) (lf 1116992771199516716) (lf 2751766537) (lf 2751766537)) (node (lf 63228026216531) (lf 1004411579695415334) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615675) (lf 747674510937079820) (lf 8389615675) (lf 8389615675))) (node (node (lf 1543675923) (lf 927848738104918074) (lf 1543675923) (lf 1543675923)) (node (lf 63225878470707) (lf 1008922871206674484) (lf 63225878470707) (lf 63225878470707)) (node (lf 136354475983060) (lf 1004418177973239864) (lf 136354475983060) (lf 136354475983060)) (node (lf 3408145) (lf 7305712375291212873748) (lf 3408145) (lf 3408145))) (node (node (lf 12550627475) (lf 1116971880478507024) (lf 12550627475) (lf 12550627475)) (node (lf 8120639529) (lf 909801897895477256) (lf 8120639529) (lf 8120639529)) (node (lf 1827031) (lf 1098989367538212938) (lf 1827031) (lf 1827031)) (node (lf 3162439) (lf 7748479277853414228004) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 107212047745040) (lf 9002893916859104002108) (lf 4630618117)) (node (lf 417827) (lf 837761893560320040) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 105013293416468) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224480056519836713138) (lf 7748479262460251439112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 10939334700) (lf 11476885643) (lf 11476885643)) (node (lf 101166412513416) (lf 981897974504865836) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206034056095482002) (lf 1004406082405629994) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658288700) (lf 7748461250260765179916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29138736029715) (lf 963886881576763476) (lf 29138736029715) (lf 29138736029715)) (node (lf 64325524299827) (lf 981901273039798344) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855819) (lf 945860937725395004) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490077) (lf 9002857866071852417044) (lf 3490077) (lf 3490077))) (node (node (lf 51131384569869) (lf 1008885487811231760) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393267) (lf 1004384090159480844) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 134153237332072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162451) (lf 8117513238520078680100) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1543577607) (lf 13086588952) (lf 8117477227315245695044) (lf 1543577607)) (node (lf 30239724216359) (lf 1116985074618105896) (lf 30239724216359) (lf 30239724216359)) (node (lf 7181393995) (lf 882810541331480612) (lf 7181393995) (lf 7181393995)) (node (lf 1135043461982863572) (lf 8117477194329896861704) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 702640716170477700) (lf 837765199141748782) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053944578863022218) (lf 1135043453861691436) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14295916693) (lf 860288695843356722) (lf 14295916693) (lf 14295916693)) (node (lf 14093889000144529899614) (lf 9002893890470824935436) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 954848892909928580) (lf 702640708586242064) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 30239992635415) (lf 9298167937122211463254) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 945863680263340100) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162411) (lf 1098959680724336660) (lf 3162411) (lf 3162411))) (node (node (lf 121508719763613) (lf 117653515894808) (lf 121508719763613) (lf 121508719763613)) (node (lf 4094074925) (lf 1004410478438940684) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 6124985639985762959368) (lf 6778560549) (lf 6778560549)) (node (lf 3539291) (lf 9002920926362240368678) (lf 3539291) (lf 3539291)))) (node (node (node (lf 22541666164741) (lf 107212853051420) (lf 9002956974950468698186) (lf 22541666164741)) (node (lf 6715398561535624495238) (lf 1135002771930857516) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 182525104783372) (lf 90166933577764) (lf 182525104783372) (lf 182525104783372)) (node (lf 16577781943) (lf 666609717644263436) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 117660831105076) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 1116992771199516724) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002017000365523092) (lf 105015306682418) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 6789140490831622602772) (lf 3195139) (lf 3195139))) (node (node (lf 31337759285257) (lf 9297861653864642740240) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655861) (lf 860280996443275272) (lf 3825655861) (lf 3825655861)) (node (lf 139103322218709) (lf 1004418178912763974) (lf 139103322218709) (lf 139103322218709)) (node (lf 3277113) (lf 6936777502612443775012) (lf 3277113) (lf 3277113))) (node (node (lf 1319067) (lf 1008923970718318616) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 1098983321835044876) (lf 1564855) (lf 1564855)) (node (lf 66527500509225) (lf 6936714436824497684488) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309929) (lf 9002839868166017318962) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3195253) (lf 9002902918560800620594) (lf 155653)) (node (lf 1269911) (lf 819740897712635932) (lf 1269911) (lf 1269911)) (node (lf 1441222253529727008) (lf 1004392886789505044) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 13282196222757367775272) (lf 8117306057544056471560) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 40134926082057) (lf 107212853280796) (lf 9003002015344788996178) (lf 40134926082057)) (node (lf 1384489) (lf 116553870114860) (lf 1384489) (lf 1384489)) (node (lf 13893197967) (lf 1004396186532397094) (lf 13893197967) (lf 13893197967)) (node (lf 13872528070710259515448) (lf 6789140486433576091660) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7600842263877932630150) (lf 138551552344116) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 385069) (lf 1135009369000722484) (lf 385069) (lf 385069)) (node (lf 16577650899) (lf 860290895269298232) (lf 16577650899) (lf 16577650899)) (node (lf 3326211) (lf 7748371182666264117268) (lf 3326211) (lf 3326211))) (node (node (lf 10330428900450345598984) (lf 7822176171160722800656) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825655833) (lf 828737104602660872) (lf 3825655833) (lf 3825655833)) (node (lf 1008927827197329564) (lf 108858631249990) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375425) (lf 9002812838871671652388) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3539325) (lf 891813888269008952) (lf 1597579)) (node (lf 270361) (lf 1116978477548339228) (lf 270361) (lf 270361)) (node (lf 116561454579844) (lf 891794096455729172) (lf 116561454579844) (lf 116561454579844)) (node (lf 8255332403) (lf 8117369107938839773192) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033271307) (lf 954870334661230632) (lf 5033271307) (lf 5033271307)) (node (lf 3825541129) (lf 1008908577555300396) (lf 3825541129) (lf 3825541129)) (node (lf 102158438020455122562727954) (lf 990883183862710310) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980598971) (lf 7748398199865981878284) (lf 16980598971) (lf 16980598971))) (node (node (lf 10134659219) (lf 113262784528456) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 1117012562409111604) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16644833492) (lf 1098983324787834936) (lf 16644833492) (lf 16644833492)) (node (lf 3293461) (lf 7305739396888977145876) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 9150368766067990708240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416630952) (lf 990896930509520904) (lf 12416630952) (lf 12416630952)) (node (lf 1585337444088922144) (lf 115455701016658) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3424585) (lf 7453367401470543560740) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000343173) (lf 837759150552727568) (lf 8117513251714218213436) (lf 10000343173)) (node (lf 1351717) (lf 981877083783659560) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 860278799299035172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528305913909) (lf 7453367386077380771848) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140957195) (lf 117660831105068) (lf 1140957195) (lf 1140957195)) (node (lf 58827831894059) (lf 981901273039798316) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135158341) (lf 1004411579963850794) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599005) (lf 7305757406889440149516) (lf 16980599005) (lf 16980599005))) (node (node (lf 83418980732527781374738436) (lf 1135023667417153620) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538930286613) (lf 1135030259721961544) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191345281055680184474) (lf 105015977771068) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522847) (lf 882786897804951572) (lf 3522847) (lf 3522847))) (node (node (lf 86322065875085) (lf 783718697226534936) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001260044443) (lf 1004393985764278284) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990891) (lf 6272523563778688778248) (lf 1990891) (lf 1990891)) (node (lf 3342675) (lf 1098968476817358884) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9597689991) (lf 107214866432024) (lf 9002956971651933814852) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 1116985074618269736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439435) (lf 1004411579561197604) (lf 120410416439435) (lf 120410416439435)) (node (lf 2023543) (lf 990866691792273416) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 33538124898341) (lf 1135002771930906670) (lf 33538124898341) (lf 33538124898341)) (node (lf 134704470319253) (lf 882803389875388466) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023615) (lf 8117477196528920117260) (lf 2023615) (lf 2023615))) (node (node (lf 3691192343) (lf 819734300642705424) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669491) (lf 860264503768612872) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321693) (lf 107764958167108) (lf 6510321693) (lf 6510321693)) (node (lf 3359023) (lf 7748380198661611896868) (lf 3359023) (lf 3359023))) (node (node (lf 6936696433977169445004) (lf 95662343831576) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107741) (lf 909804096918732812) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 7231790284410349322248) (lf 7047274535) (lf 7047274535)) (node (lf 3473761) (lf 6936777505910978658346) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 7231970454783723536440) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 954848888547016732) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 860280997248581652) (lf 614467) (lf 614467)) (node (lf 2056427) (lf 6789149491433807593480) (lf 2056427) (lf 2056427))) (node (node (lf 79791760605869320014209028) (lf 1008913529384468508) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 136347495333932) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101190289) (lf 1004403883113906214) (lf 15101190289) (lf 15101190289)) (node (lf 16712130805) (lf 7453223273088327909388) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731956877) (lf 954870335600754742) (lf 9731956877) (lf 9731956877)) (node (lf 368681) (lf 119852807815220) (lf 368681) (lf 368681)) (node (lf 16577650839) (lf 1004410481391730744) (lf 16577650839) (lf 16577650839)) (node (lf 3260681) (lf 6789149498030877360148) (lf 3260681) (lf 3260681))) (node (node (lf 6107144219) (lf 79168327221264) (lf 6107144219) (lf 6107144219)) (node (lf 66524279136281) (lf 882810539452432392) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 1099000917913403462) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 7748461263454904713252) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 13086818339) (lf 990893080071340088) (lf 1089541)) (node (lf 794657) (lf 9150422815860589019164) (lf 794657) (lf 794657)) (node (lf 56630687883271) (lf 1004413777510744084) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443662547) (lf 7231952413996934955016) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033517067) (lf 107214061027372) (lf 5033517067) (lf 5033517067)) (node (lf 101716168335525) (lf 116553870278700) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410819158163) (lf 122606687420454) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846250171) (lf 6936777489418304241676) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013723795) (lf 123156241842248) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 7822257256844736544822) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033349713947) (lf 882808887433527356) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473689) (lf 828743702276407316) (lf 3473689) (lf 3473689))) (node (node (lf 51129237069845) (lf 981863889644191760) (lf 51129237069845) (lf 51129237069845)) (node (lf 136351858475176) (lf 74773770788872) (lf 136351858475176) (lf 136351858475176)) (node (lf 876645) (lf 1099000918718709842) (lf 876645) (lf 876645)) (node (lf 3244363) (lf 9002893903664964468772) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 963877532305375248) (lf 1098981670956892220) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 783718698971414568) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 860285396368900132) (lf 57729259970569) (lf 57729259970569)) (node (lf 112434528969722038816768052) (lf 9002893888271801679880) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1946296333) (lf 123158389325868) (lf 1946296333) (lf 1946296333)) (node (lf 90068884478223274941366282) (lf 1008923970718318636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 945849386612178986) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664395965) (lf 846753702739410956) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 83418980840616371656237060) (lf 1135024766928781398) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325255864341) (lf 9298140911126400680014) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 891820491177246788) (lf 1810525) (lf 1810525)) (node (lf 3260709) (lf 7748542319452104507412) (lf 3260709) (lf 3260709))) (node (node (lf 121506572230797) (lf 95660598984728) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 1004400582834143244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 7305541231908302716936) (lf 1990819) (lf 1990819)) (node (lf 3424599) (lf 7453331373773036159014) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 117658683621400) (lf 8117477228414757322822) (lf 11208351879)) (node (lf 127005338443943) (lf 837765192095219756) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173196812426) (lf 945860936114782244) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130803) (lf 6272559594774731063308) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239499) (lf 107214597963828) (lf 3154239499) (lf 3154239499)) (node (lf 4094009357) (lf 1135002771931070510) (lf 4094009357) (lf 4094009357)) (node (lf 16443416773) (lf 909832140035276850) (lf 16443416773) (lf 16443416773)) (node (lf 8658067553) (lf 945832894541742092) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642899) (lf 6198808649475800924176) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 666607518017028104) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369885) (lf 1098986069003329604) (lf 8389369885) (lf 8389369885)) (node (lf 3227955) (lf 6789167521225479897124) (lf 3227955) (lf 3227955))) (node (node (lf 8117414155484147122316) (lf 117653515960344) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685099164) (lf 1004418175020449804) (lf 12685099164) (lf 12685099164)) (node (lf 16577781927) (lf 8117233999950018412552) (lf 16577781927) (lf 16577781927)) (node (lf 3162467) (lf 7453331375972059414570) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 9002857885863061717048) (lf 1335429)) (node (lf 1826959) (lf 1134992876326191132) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 860288693830090772) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 6567806576947399835656) (lf 16846250155) (lf 16846250155))) (node (node (lf 79174032212100) (lf 92369915838504) (lf 79174032212100) (lf 79174032212100)) (node (lf 31338833174537) (lf 954863182198259756) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728595) (lf 882796792805621798) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 9002749775282748817420) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10805715081) (lf 1116999922186387510) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 981897974504865844) (lf 1466419) (lf 1466419)) (node (lf 16711868629) (lf 909828286174543928) (lf 16711868629) (lf 16711868629)) (node (lf 3244301) (lf 6936741465019331723284) (lf 3244301) (lf 3244301))) (node (node (lf 10537361547) (lf 963849490866208784) (lf 10537361547) (lf 10537361547)) (node (lf 31339638497305) (lf 891787499385962504) (lf 31339638497305) (lf 31339638497305)) (node (lf 778319) (lf 111057654505546) (lf 778319) (lf 778319)) (node (lf 3260741) (lf 7231970443788607258660) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 878287698908119056) (lf 7748515319844572790844) (lf 4630585349)) (node (lf 303139) (lf 783718697226567720) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 990896931314827284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846315731) (lf 9002839845076273135624) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624254603) (lf 107214597963820) (lf 13624254603) (lf 13624254603)) (node (lf 101166412513444) (lf 138546787188780) (lf 101166412513444) (lf 101166412513444)) (node (lf 8043744303020015894674) (lf 860285396771553322) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329235005) (lf 7231952416195958210572) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161436819) (lf 963883583041880142) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864371) (lf 8043735281518988918842) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139091) (lf 1004411581171810364) (lf 138003542139091) (lf 138003542139091)) (node (lf 3391773) (lf 7453331363877431509012) (lf 3391773) (lf 3391773))) (node (node (lf 33537050976269) (lf 9297996761853464100880) (lf 33537050976269) (lf 33537050976269)) (node (lf 11585104750433446281242) (lf 1099000913752653832) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 843843) (lf 1098999268176199772) (lf 843843) (lf 843843)) (node (lf 3359055) (lf 8117477209723059650596) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221798021) (lf 107212852920344) (lf 891820485338775620) (lf 13221798021)) (node (lf 92370051022980) (lf 819747494782468136) (lf 92370051022980) (lf 92370051022980)) (node (lf 6107553867) (lf 1004403882979688484) (lf 6107553867) (lf 6107553867)) (node (lf 136905641320661) (lf 891787499989942280) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 86321394720907) (lf 95668450787374) (lf 86321394720907) (lf 86321394720907)) (node (lf 837765199679471754) (lf 1135026961187029036) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832804051) (lf 1098983323848310826) (lf 14832804051) (lf 14832804051)) (node (lf 1007735) (lf 7748515293456293724172) (lf 1007735) (lf 1007735))) (node (node (lf 954848892909928580) (lf 1117015865977405536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 64324987297813) (lf 9150566961834990714964) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241869909) (lf 909834883244310596) (lf 6241869909) (lf 6241869909)) (node (lf 3211559) (lf 9002956945263654748180) (lf 3211559) (lf 3211559))) (node (node (lf 121506840682645) (lf 4832198680) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094124061) (lf 1004406080392364044) (lf 4094124061) (lf 4094124061)) (node (lf 7047258149) (lf 630578721601978376) (lf 7047258149) (lf 7047258149)) (node (lf 3391835) (lf 9002893904764476096550) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 136352529055768) (lf 1098987168515031110) (lf 13356032135)) (node (lf 100617059360903) (lf 981880382318559276) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241738765) (lf 990882084351082532) (lf 6241738765) (lf 6241738765)) (node (lf 16577880279) (lf 7453151215494289850380) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 113254932578339) (lf 9731956875) (lf 9731956875)) (node (lf 3154436111) (lf 954863182198259764) (lf 3154436111) (lf 3154436111)) (node (lf 121510330671253) (lf 990896933328093234) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056865) (lf 1098955282677825548) (lf 1056865) (lf 1056865))) (node (node (lf 963870385950048390) (lf 7822122127965194256400) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 1004392885984198664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766869) (lf 1004413780866187334) (lf 139103053766869) (lf 139103053766869)) (node (lf 3424567) (lf 765702103586127908) (lf 3424567) (lf 3424567))) (node (node (lf 221207) (lf 1008906378532012056) (lf 221207) (lf 221207)) (node (lf 138551150198940) (lf 105012756545548) (lf 138551150198940) (lf 138551150198940)) (node (lf 66527500754985) (lf 6272631650169745866760) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342691) (lf 882798992432857130) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 8117450199120411656248) (lf 1335431)) (node (lf 2214830097) (lf 837755296490618908) (lf 2214830097) (lf 2214830097)) (node (lf 97926681115941660810297348) (lf 882810540257738772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449731119) (lf 7305676339897124077576) (lf 7449731119) (lf 7449731119))) (node (node (lf 92368641532036) (lf 107213658423336) (lf 92368641532036) (lf 92368641532036)) (node (lf 7046766629) (lf 1135007169977434156) (lf 7046766629) (lf 7046766629)) (node (lf 63227757748243) (lf 1004413778718703654) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255135803) (lf 6789167508031340363788) (lf 8255135803) (lf 8255135803))) (node (node (lf 1812111379) (lf 954870335869190202) (lf 1812111379) (lf 1812111379)) (node (lf 92484965266054652776169490) (lf 1135023662652096564) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15034138836) (lf 990896933730746424) (lf 15034138836) (lf 15034138836)) (node (lf 3457297) (lf 801722104512135188) (lf 3457297) (lf 3457297))) (node (node (lf 14698111123) (lf 1134986279256424464) (lf 14698111123) (lf 14698111123)) (node (lf 8120639513) (lf 1004413776705437704) (lf 8120639513) (lf 8120639513)) (node (lf 1827023) (lf 1099000918181838922) (lf 1827023) (lf 1827023)) (node (lf 3211591) (lf 8117414159328276348964) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 783715955024183312) (lf 8117459208518689669180) (lf 2483200005)) (node (lf 1351843) (lf 92363808931880) (lf 1351843) (lf 1351843)) (node (lf 1035945575865442498) (lf 81370840555540) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2007157) (lf 8117414143935113560072) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 13086818348) (lf 13624369291) (lf 13624369291)) (node (lf 101166412497032) (lf 1008919572671741996) (lf 101166412497032) (lf 101166412497032)) (node (lf 1744981) (lf 882810541734133802) (lf 1744981) (lf 1744981)) (node (lf 14020102025499227422780) (lf 8117396131735627300876) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 29139004497941) (lf 981901280086278228) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 1008922871206674504) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 1004418178241675324) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522845) (lf 7305793440084505690132) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280084) (lf 7822347307946563190800) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399583387) (lf 860277698176778252) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 134148204068959) (lf 1925351) (lf 1925351)) (node (lf 3195219) (lf 945846088681275428) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2617319431) (lf 95668450738200) (lf 909834883848290372) (lf 2617319431)) (node (lf 56627600613383) (lf 7896026211044618059816) (lf 56627600613383) (lf 56627600613383)) (node (lf 6107521035) (lf 882795693293994020) (lf 6107521035) (lf 6107521035)) (node (lf 138555110105330) (lf 909801898499457032) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 79174300680324) (lf 107214061240366) (lf 79174300680324) (lf 79174300680324)) (node (lf 8633913991695749628042) (lf 819750793317351470) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785989) (lf 1004403883919212594) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056439) (lf 7453376395475658784780) (lf 2056439) (lf 2056439))) (node (node (lf 116558702747780) (lf 756683904919994384) (lf 116558702747780) (lf 116558702747780)) (node (lf 11437512781245968695334) (lf 105012756471820) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6510321749) (lf 1004418178778546244) (lf 6510321749) (lf 6510321749)) (node (lf 3195179) (lf 6789149506826970382372) (lf 3195179) (lf 3195179))) (node (node (lf 103914386137229) (lf 119852807585816) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074909) (lf 891817738975625228) (lf 4094074909) (lf 4094074909)) (node (lf 1892455) (lf 6272559592575707807752) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 8117513239619590307878) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209157) (lf 783715955829489692) (lf 990902975675990090) (lf 40133852209157)) (node (lf 8486322024707362447522) (lf 100059182432300) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695823) (lf 122606553202724) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 9002677717688710758412) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 119859854393396) (lf 13892706443) (lf 13892706443)) (node (lf 855780147877691534) (lf 1135007169977434164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 97863514972210) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 6936714443421567451156) (lf 3219847) (lf 3219847))) (node (node (lf 84626873552489231146975240) (lf 756683905188560912) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772813353) (lf 1004396184519131144) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890928797) (lf 990900782491205702) (lf 123709890928797) (lf 123709890928797)) (node (lf 3359035) (lf 7231925407792333471780) (lf 3359035) (lf 3359035))) (node (node (lf 1319063) (lf 1117015860944044056) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 1098955282677751820) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004680) (lf 7231862342004387381256) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342697) (lf 7231970451485188653106) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 548869) (lf 3277173) (lf 8117477217419641045042) (lf 548869)) (node (lf 1269903) (lf 837755296490553372) (lf 1269903) (lf 1269903)) (node (lf 1597507) (lf 860278798225293332) (lf 1597507) (lf 1597507)) (node (lf 13282196222757233557544) (lf 738665112659066888) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 79790579942186610048679940) (lf 927848736091652124) (lf 1098993765584797778) (lf 79790579942186610048679940)) (node (lf 2751782949) (lf 117653515960364) (lf 2751782949) (lf 2751782949)) (node (lf 13893165199) (lf 860285396503117862) (lf 13893165199) (lf 13893165199)) (node (lf 13872496543863466164280) (lf 6936714439023520940044) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1187857) (lf 878304194132918326) (lf 1187857) (lf 1187857)) (node (lf 3154485265) (lf 113254932742196) (lf 3154485265) (lf 3154485265)) (node (lf 14430134423) (lf 1004406083345154104) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 8117306064141126238228) (lf 3350935) (lf 3350935))) (node (node (lf 10330428900450345582600) (lf 8264898028930557345808) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8120639543) (lf 1004403881100640264) (lf 8120639543) (lf 8120639543)) (node (lf 9298167940976811344028) (lf 122608834904134) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3408193) (lf 6936804524210208047140) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3359103) (lf 8117477220718175928376) (lf 1335443)) (node (lf 6509830169) (lf 1134992876326256668) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 1004411578487455764) (lf 1630279) (lf 1630279)) (node (lf 7718199347) (lf 801715507442368520) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885804043) (lf 963877533915988008) (lf 2885804043) (lf 2885804043)) (node (lf 7046897705) (lf 1116994970222805036) (lf 7046897705) (lf 7046897705)) (node (lf 102158438020456222074355730) (lf 1004423674323501094) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315739) (lf 8117333081340843999244) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094675) (lf 116559171977288) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376620322978) (lf 1135026961187029044) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 1098979471933562936) (lf 1794139) (lf 1794139)) (node (lf 3326229) (lf 7453313349478921994260) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 819734300642934800) (lf 1286173) (lf 1286173)) (node (lf 136351858475176) (lf 990866691188293640) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843421) (lf 122609640210514) (lf 1843421) (lf 1843421)) (node (lf 3457353) (lf 7748515306650433257508) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074084997) (lf 107212047974416) (lf 945859282820808764) (lf 11074084997)) (node (lf 88253503491431971867082756) (lf 1008898681950535720) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259987013) (lf 1004393987374891044) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727329169461) (lf 7748515291257270468616) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 24740957888523) (lf 119857706909740) (lf 24740957888523) (lf 24740957888523)) (node (lf 58827026554891) (lf 1008922871206674476) (lf 58827026554891) (lf 58827026554891)) (node (lf 46734814781461) (lf 909832139498405930) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598973) (lf 7453331359479384997900) (lf 16980598973) (lf 16980598973))) (node (node (lf 83418980840616371656237074) (lf 981902379597906006) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 64325524332597) (lf 8265096221399022469198) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029675162) (lf 1098983325056270396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178789) (lf 9002893894868871446548) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186389) (lf 92362466721816) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 860280996711710732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 6789032397843495747592) (lf 1925315) (lf 1925315)) (node (lf 3490133) (lf 6936741474914936373286) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10134560903) (lf 13086818328) (lf 990899677141106756) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 7822347321140702724136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398212802) (lf 909832139095752740) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121147479) (lf 9003001974662858768392) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973579) (lf 1008913530592428078) (lf 1140973579) (lf 1140973579)) (node (lf 24741897609229) (lf 7822239238048180518958) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832804037) (lf 1004410480989077554) (lf 14832804037) (lf 14832804037)) (node (lf 1827007) (lf 909804097522712588) (lf 1827007) (lf 1827007))) (node (node (lf 5838675991) (lf 954842291477086224) (lf 5838675991) (lf 5838675991)) (node (lf 101717107859607) (lf 630578720997998600) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 107759119622212) (lf 68725987057693) (lf 68725987057693)) (node (lf 3244337) (lf 8117315080136474017828) (lf 3244337) (lf 3244337))) (node (node (lf 8117288054694580748428) (lf 100059182432280) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570810909) (lf 1004413776973873164) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449927719) (lf 7305577260705321746440) (lf 7449927719) (lf 7449927719)) (node (lf 3490145) (lf 6936804527508742930474) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 7305757431078695960632) (lf 1106053)) (node (lf 1564823) (lf 963856087935975452) (lf 1564823) (lf 1564823)) (node (lf 680003) (lf 860285395295158292) (lf 680003) (lf 680003)) (node (lf 1925323) (lf 6936723444023752441864) (lf 1925323) (lf 1925323))) (node (node (lf 92918464454791) (lf 1116999920441557020) (lf 92918464454791) (lf 92918464454791)) (node (lf 3825541159) (lf 138546787024940) (lf 3825541159) (lf 3825541159)) (node (lf 1695889) (lf 860290894061338662) (lf 1695889) (lf 1695889)) (node (lf 136905775554745) (lf 7748371178268217606156) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956873) (lf 963877534855512118) (lf 9731956873) (lf 9731956873)) (node (lf 368657) (lf 123151745351732) (lf 368657) (lf 368657)) (node (lf 135804116164807) (lf 891817741928415288) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293449) (lf 6936723450620822208532) (lf 3293449) (lf 3293449))) (node (node (lf 3959644171) (lf 819734300642869264) (lf 3959644171) (lf 3959644171)) (node (lf 3825639465) (lf 882780300131205128) (lf 3825639465) (lf 3825639465)) (node (lf 794719) (lf 945866978798223434) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 8117396144929766834212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 113262784528419) (lf 9003002001051137835064) (lf 872488965)) (node (lf 10805813393) (lf 1008892084880998428) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768226848834) (lf 945860935041040404) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443662515) (lf 7305739390291907379208) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722763) (lf 10939170860) (lf 9597722763) (lf 9597722763)) (node (lf 92919941079177) (lf 119852807815212) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410953375891) (lf 1098983323579875366) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846119099) (lf 7748434228663000907788) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161207443) (lf 123158389325896) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286643) (lf 954863182198407222) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961242) (lf 1004410481660166204) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490073) (lf 9002839851673342902292) (lf 3490073) (lf 3490073))) (node (node (lf 18143888187405) (lf 1116971880478572560) (lf 18143888187405) (lf 18143888187405)) (node (lf 16644513960) (lf 122604674154504) (lf 16644513960) (lf 16644513960)) (node (lf 942181) (lf 120959097700444) (lf 942181) (lf 942181)) (node (lf 3260747) (lf 891802893152731172) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221601413) (lf 981891930814890000) (lf 7453376426261984362564) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 7822203205952626606120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1477220814650114056) (lf 1004400584444756004) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 112434676543674628493180980) (lf 7453376393276635529224) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3020038157) (lf 136350381572140) (lf 3020038157) (lf 3020038157)) (node (lf 90068884532266470469812234) (lf 1117010363385823276) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045589) (lf 990896932791222314) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980353213) (lf 9002857861673805905932) (lf 16980353213) (lf 16980353213))) (node (node (lf 117108525670547) (lf 1008926176385433690) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538661720085) (lf 8265105231896812109908) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321755) (lf 891820484734795844) (lf 6510321755) (lf 6510321755)) (node (lf 3309861) (lf 8117477200926966628372) (lf 3309861) (lf 3309861))) (node (node (lf 121508719730843) (lf 3490021400) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 860288693293219852) (lf 1548349) (lf 1548349)) (node (lf 1089999768120737954) (lf 7453115184498247565320) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3490135) (lf 846767996390572070) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355835527) (lf 117660831105048) (lf 909835983359918150) (lf 13355835527)) (node (lf 100616656707719) (lf 95662343831596) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 945846088077295652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130791) (lf 6789068428839538032652) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723147) (lf 102265520603188) (lf 5301723147) (lf 5301723147)) (node (lf 33538124849165) (lf 8043735274921919152174) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295802005) (lf 1004413779524010034) (lf 14295802005) (lf 14295802005)) (node (lf 1056893) (lf 9002956940865608237068) (lf 1056893) (lf 1056893))) (node (node (lf 12282159239) (lf 702640709660016656) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 1004384089891045384) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890978005) (lf 1099000917779185732) (lf 123709890978005) (lf 123709890978005)) (node (lf 3277107) (lf 6936741473815424745508) (lf 3277107) (lf 3277107))) (node (node (lf 8117414157133615890572) (lf 123151745187864) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16912982202) (lf 990896930777956364) (lf 16912982202) (lf 16912982202)) (node (lf 15503777959) (lf 666607518621007880) (lf 15503777959) (lf 15503777959)) (node (lf 3195235) (lf 8117414162626811232298) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7305793459875714990136) (lf 1597573)) (node (lf 8191210140627507527822) (lf 783712100559470620) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728707) (lf 1004403881905946644) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 6789167505832317108232) (lf 15772246187) (lf 15772246187))) (node (node (lf 756683911430455428) (lf 92363473387560) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727112241161) (lf 963870381587218476) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618231379) (lf 1004410480183771174) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 6272640659568023879692) (lf 2056315) (lf 2056315))) (node (node (lf 720655664502898824) (lf 1135014320695902262) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 32439284441139) (lf 1117005965339246644) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711950551) (lf 1004413779926663224) (lf 16711950551) (lf 16711950551)) (node (lf 3293453) (lf 6936777493816350752788) (lf 3293453) (lf 3293453))) (node (node (lf 12550643867) (lf 981863889644126224) (lf 12550643867) (lf 12550643867)) (node (lf 66524279119897) (lf 1004411577682149384) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843423) (lf 122609103339594) (lf 1843423) (lf 1843423)) (node (lf 3293509) (lf 7305757420083579682852) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 878294295977984016) (lf 8117450201319434911804) (lf 1409392645)) (node (lf 319523) (lf 92362466754600) (lf 319523) (lf 319523)) (node (lf 98531217821735768159698950) (lf 990873288258060308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846315699) (lf 7231970428395444469768) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 102265520603180) (lf 11476787339) (lf 11476787339)) (node (lf 92919873962120) (lf 954876376337989676) (lf 92919873962120) (lf 92919873962120)) (node (lf 8929188018558074372242) (lf 860288695306485802) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14020102025499227619420) (lf 7305739392490930634764) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1220629) (lf 1008919579315667022) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 954876376337989704) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139083) (lf 909830485197799484) (lf 138003542139083) (lf 138003542139083)) (node (lf 3440925) (lf 8117414150532183326740) (lf 3440925) (lf 3440925))) (node (node (lf 51129237020685) (lf 954842291477479440) (lf 51129237020685) (lf 51129237020685)) (node (lf 11585104750433446215706) (lf 860268902083624972) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 843811) (lf 1098999263142862940) (lf 843811) (lf 843811)) (node (lf 3440975) (lf 909817291662245924) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1105927) (lf 107213658325016) (lf 9002902928456405270596) (lf 1105927)) (node (lf 11074289796) (lf 954855485616848936) (lf 11074289796) (lf 11074289796)) (node (lf 7181295691) (lf 860290893927120932) (lf 7181295691) (lf 7181295691)) (node (lf 139104664576213) (lf 9002902895471056437256) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86321394720901) (lf 107214061076526) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053944579064422562) (lf 1117015860944044076) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14295916741) (lf 1098971775352168490) (lf 14295916741) (lf 14295916741)) (node (lf 1007711) (lf 8117450174931155845132) (lf 1007711) (lf 1007711))) (node (node (lf 116558702747794) (lf 1135030264486920288) (lf 116558702747794) (lf 116558702747794)) (node (lf 1499191) (lf 8265123247394833252438) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 1004413780731969604) (lf 8389369947) (lf 8389369947)) (node (lf 3309863) (lf 990873288862040084) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638221) (lf 113254932512792) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389107771) (lf 882810539720867852) (lf 8389107771) (lf 8389107771)) (node (lf 7852564549) (lf 9002641686692668473352) (lf 7852564549) (lf 7852564549)) (node (lf 3440987) (lf 891803992664358950) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 138551552344088) (lf 8117513259410799607882) (lf 1122313)) (node (lf 127005875364007) (lf 1008901980485435436) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241689613) (lf 1004423674189283364) (lf 6241689613) (lf 6241689613)) (node (lf 16577880247) (lf 7748299120674179547148) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 113262784528436) (lf 9731956871) (lf 9731956871)) (node (lf 25841409253391) (lf 963870381587218484) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206549) (lf 990889780932476978) (lf 134705007206549) (lf 134705007206549)) (node (lf 3162371) (lf 6272631656766815633428) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 8264843985735028801552) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 860278797419986952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733455517) (lf 945864786217418822) (lf 121510733455517) (lf 121510733455517)) (node (lf 3506487) (lf 9002776810074652622884) (lf 3506487) (lf 3506487))) (node (node (lf 188431) (lf 1116992771199516696) (lf 188431) (lf 188431)) (node (lf 16912982172) (lf 76972794044428) (lf 16912982172) (lf 16912982172)) (node (lf 57731273269289) (lf 6567779555349635563528) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178857) (lf 891806191687614506) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 882806689014251576) (lf 1597575)) (node (lf 270365) (lf 85766739230748) (lf 270365) (lf 270365)) (node (lf 14228693186) (lf 882786897200971796) (lf 14228693186) (lf 14228693186)) (node (lf 1990771) (lf 8117333079141820743688) (lf 1990771) (lf 1990771))) (node (node (lf 1138699) (lf 878301994170105896) (lf 1138699) (lf 1138699)) (node (lf 31338833158153) (lf 102259413696556) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020456222141603906) (lf 945860936248999974) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599027) (lf 6936741460621285212172) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 981891933633462330) (lf 3422724115) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 1008923970718318644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136354475983060) (lf 1004423675531460664) (lf 136354475983060) (lf 136354475983060)) (node (lf 3490065) (lf 9002812830075578630164) (lf 3490065) (lf 3490065))) (node (node (lf 12550627467) (lf 783705504831881232) (lf 12550627467) (lf 12550627467)) (node (lf 66524279021593) (lf 945860934235734024) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843297) (lf 990907373118521426) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 846766896878944292) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 878297594512916496) (lf 891816087292264508) (lf 4630683653)) (node (lf 1368227) (lf 927833887449907240) (lf 1368227) (lf 1368227)) (node (lf 963883583311200390) (lf 122605479460884) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727597867093) (lf 846751503716155400) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624500363) (lf 113260637044780) (lf 13624500363) (lf 13624500363)) (node (lf 1400875) (lf 1117005965339246636) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 882798991828877354) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020102025498824769596) (lf 828739304229896204) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 46731190542357) (lf 1008922875703066708) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412517) (lf 1008923970718318664) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855771) (lf 990896933999181884) (lf 138003407855771) (lf 138003407855771)) (node (lf 3359007) (lf 7453367392674450538516) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280076) (lf 85764859985944) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393259) (lf 738667311078342668) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 134155384815720) (lf 1990887) (lf 1990887)) (node (lf 3227987) (lf 9002956954059747770404) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4764803079) (lf 107214061027352) (lf 9002920942854914785348) (lf 4764803079)) (node (lf 30239724199943) (lf 9150404808059149271080) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979607051) (lf 1004410480049553444) (lf 58829979607051) (lf 58829979607051)) (node (lf 136355885498580) (lf 9002920909869565952008) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 85771571798154) (lf 927837191689322542) (lf 85771571798154) (lf 85771571798154)) (node (lf 3020251173) (lf 837765192095268910) (lf 3020251173) (lf 3020251173)) (node (lf 134705007206611) (lf 860290894866645042) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056415) (lf 8117459182130410602508) (lf 2056415) (lf 2056415))) (node (node (lf 1237015) (lf 79167790186512) (lf 1237015) (lf 1237015)) (node (lf 11437512781245968695318) (lf 107764958093380) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057749) (lf 990899682979577924) (lf 68725987057749) (lf 68725987057749)) (node (lf 3244331) (lf 6936723459416915230756) (lf 3244331) (lf 3244331))) (node (node (lf 121506572181645) (lf 123151745122328) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107765) (lf 891789698409218060) (lf 8389107765) (lf 8389107765)) (node (lf 7449944167) (lf 6567707497755597504520) (lf 7449944167) (lf 7449944167)) (node (lf 3375457) (lf 945847188192903206) (lf 3375457) (lf 3375457)))) (node (node (node (lf 22541666230281) (lf 107212853116956) (lf 9003002010946742485066) (lf 22541666230281)) (node (lf 8486285992611741450374) (lf 102258474123308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920488879339945998) (lf 1098983323445657636) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2039929) (lf 6125057699778824273932) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 123158389325876) (lf 11745222791) (lf 11745222791)) (node (lf 104465350082726) (lf 102259413696564) (lf 104465350082726) (lf 104465350082726)) (node (lf 12618104422856248672278) (lf 122607492726834) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260675) (lf 7231862348601457147924) (lf 3260675) (lf 3260675))) (node (node (lf 10330320810210796666888) (lf 6420223621556246741008) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339772813337) (lf 860285394489851912) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218653) (lf 990900776048754758) (lf 139103322218653) (lf 139103322218653)) (node (lf 3391803) (lf 7305712384087305895972) (lf 3391803) (lf 3391803))) (node (node (lf 1319055) (lf 756690502258327580) (lf 1319055) (lf 1319055)) (node (lf 499769) (lf 1099000914021089292) (lf 499769) (lf 499769)) (node (lf 13282196222757368004648) (lf 7305649318299359805448) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3285391) (lf 7453331380370105925682) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p31396 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42462089090884b1044212514f8482453a89dc3f92275452e20b914aa20717bc88151218c164482234c41508d1441631c9104a1ef105487b50fb882a43ea855c579215542ee02990ba85ff0ff417f4251847a094216ac24105a90b6612082d885af090416b45438b32150a20fc411083d11be20a846e88cf105423350a78486429a1b8c3fb06e10dd61fd837486ef0fec1bb44b3882e12ca1e6c3f907990f1e1fc83c6850308fc140427d847e09f2141c23f05050b6e12082daa13f02dc84f432584860c92194c243065112ee20b84ba896b105c25a427b847e09ea221c413088514462cd851086df0fec1b7437387f60dca196c24306590c9e12183268657090c19542dd84820b72220c413088110f6209843c887f104c21f446b882a11aa236c41508d912e620b84b88a9716642a545478b32151a2a2c5990a8915262cc8548a137105484d4445882611128a0c417228144be120912ea1d7090c87550d387f6434a8c3c04f084113e602984f8a21f047c18f910f029546160c091838fc61cae408872aa30304ac0ad517f807e10728bec14b222e10723e7c05302a51dde3bb87e90f9d1dd6408877484ab09ec0078254a2f719348bcc41d0f2e20228bbc4eb02ad45d63928808a2e717b434a51718c32173a8b7c1a102b9111603a85ef088945b607f80fb00551076204841ca2d7005c07151698b82007c13f51678b1e1bd42d151658d4615e436844b7882e12da181c3fd01f20c0a8b1c04701c5458610f83d5031606f28afc4c920c1457626884c920c51cf63c7873ca2b7064434e84970a5d456635283c68b4b163c2d244238092108a8abc7e3101f2044407515587360e741c389c8a2a7454c8aa81b9037637028aacded036a374a8a9cde31b9206dc71e514d9eb241a4263908494bf102401f8149222e107225bc639096d27de52f89f6945b453451683d3142545466218dad098e35ba25bc135096d453e20a86170b9d45361f083d5154d0f261fc83c88127011c03480928ec71e0c3b14a5f87320e1452f442580aa10924fbc9f70706272a8a5c12b0971452600b801f0125451e89f9142a28b166c2cb851ea28701a414051418b32166c259513f8bda1ba218fc23b063d44f620b812b096d44ee35283c8a273105c25b51378bc6017c301808b226b1fec387c7dd0e1d0f2e1fc83caa2670fe435283caa263065c0f5512f8c2e02fc16d512d87fa0c0a895c5d30c050b2611c80a3059144a611c80a3059d449e22685d3083944968509125070a0e7457d5125a14227c41c389e6a24701440a95121847202b41674257847a095a3cbc7dd0f2d447e090803d06aa132486590c702911c963ee87248f83176411a87c10f761ffc40b874d100609341cf864c84af013412b511d8d96197288dc6cd223313a433151178f321c9e3c18726a22b015407151139cc2399c2628e48a15317bc85451118dde1012887c7690e41443612986e8a217104c2ce859b0889442605682cc8ed3205c3b45107847a014412a5105826a12ea385c70b0f25440e1b190a8a20301340714469816a11a287fc59b215a00ac0c982168ecb20a43b250fd8fc21cd640f873484a71a8434f85ce81c708f412940df81be0044071427f847e09fa87dc0b508d542a611f90a8a1f3063429850f7816a11b287ac78b0fcf1fa43f350f380961eac01550f18d3a06441da46ad87f21ab437450ef8b320fe435786e8a1db196436850eb8c7204d419441ef8c52173c337865e83db07b40fd81eea1d30d04268811f0295439e2ea824ca1cb022440cc7490e17206438550e38222036a870c6a50dd1437e3e488290e514376151824aa1b71be43c850d9853a0b7c12550d7846a0d44172824ea1ab03640e281d1042d434e33e817306e5434600c8011219f044404a50cd899204840a550cb8bb20d5412750c98296431e3a687238ffe1c8a862c1670cce061434490c38e5e1fa440950c189e2055a0aec6a30a8d055e0ae801302ad027605980d881370274007809aa13b105484e50bf8f56054a84ec617017e11aa3d5c127024a085a3a9c7ab0ea50c061fe830089131674244475984864272383c7070eb11ea63ab87a18fba1e823cdc8170f511be637c879a8ff31e6c3d5c8170fed13e620884f88eb7205c3ad47018ed61eaa003c7010f81000600380010f3b178c21946fd8dfa1fe23b7c7010edd1dae37e879c8eab1d5440c876aa17b20643aa44f989f2108a17ec3fd05f91d763aa88190eb942ee27790b98822108a85bc8170ea510862088420a16b1db43afc80d0ebd42ce11e8256a16304ac26d815aa15f1f9438ec8010e3942b60b68171005505be0b7816b005542ae35181990a8d42a603a8280a14f04a419450a5811e024401550a387260dec1c78a5ea1430e4c1bd839113ed427e11f82fb05a94276094862f0651409e0fe820503d5406680c901d08e6409a80cc47508ee406284dc195033211b284bc1ff040e07aa7fdc3630751092e11a824a9ef33de484b8ffaa1333ab4743833f1d9d425e84b8fa1066240027bccf79068e0cbc1a18f84a12f0cd41a58f7a9ff7425c7bccffb06760d447bc4ffb9f260cdc7fd50979f0e3fe419f9014a12b0e441c98874a12701b40388216a123013c212508f8096056a846d08d211e00bc0198e6aa11f42346ec80391b8142360188037007a370a845c22d0809) (ReplayFast.packedGroup 6 0xcd4923c3a5191549169208c8707f6441c60383331916490e34983a6a4830fe41fd8327064a47bc3178013180e038c6578355188948fe1fd83fd00d209ea91ec3df222148ee1ef83d715fd1e163b98784a36b46d412544b18b7e11042584637848208fc17f44b189621442319c6370c6548e62d38492a46f00f41235235819a08740df51df81e6477a919c66702ce1402918c08b10332064126522f83461abc2a351478dda451a916c0f501ee00aa915c67b06ed48a637a922784561692912c66b02d20d82911c1670cce13fa910c5db0839487e90f82a905363e4290fce33053a37e290ec5a524361de43f550f3816609048795213871a484a90dc38d02ca19a41b0521982e6144290bc227030948563338684952f05940b38a96a4270594906412f826604bc10b4a338ac615942a78a32a423012404c520f8022006404c520d8de246f611391bca417003c00c80e0a41308941ef86ef07221012903c3f9032e085a902c1970795480e04091e8a1cf05a48735201a3de3de23bfc77f0f0d47fe05991fd8c220b62899c3eb226547ee0cb913aa3f318bc32f51f78afe08c489851f580ba099a8f9c081030947c630a82daa1af088486b436f808a02520b5c16b06dd1ee63dc87e4a3df04a419251478b46451c35d51e7897613ea8eec167010210a407581850e521ed43e491e70901473e20b84150a894706081912ca35318bc88e50e78cd60d7a594c01b02a51ede8e087b6964b01742f290e696431bf43f74b1782060c02588c07704b20aea57dc7ab02b12b8e1fc91dc951b0114874802a94b701cc28585eb08852896094815893e3171432f49af808e42ca481c7d50fc124068da841c8647240c48089af0922123c5948b11162e1bd41168a8d060a0c345718a5b07fa03e4896826b04d22bec1918a25045e27c406a80d721fe2c848d489f78f921f7c2d249f1935e0c8c512822f151a0c1457180f9225a0c3452d826915f61244594822d0dea2c9408b89f1224a168c0b289f70fc50c8e4d78a8d060a2b8c07c912d061a296c1348491165208b437a856507c2473c2d1427584ea0c8c01551ed8326065485251eb826e06028ccc193032a00aa592d1990a9a153c59251e982ca06128f3c6d90a0144ce0cb9132a30716948c18186a3cb04ac26d8158a3c719d437451e188aa477e30e847ea3bb1aa41e486338c661ba28edc0512165476637e8748a3af01ac04a4b25964a07aa8eac6f70e8e093a1dbc18b0d360eda8e8c61105ad46668cc89af09222ca4546830515c603e4896826923a226bc2488b2923a708b437a85a4a3a31bd41e791cf8fd61e34892908aa39b1fd43c351cba26e1e1a8e4c7a70fc9471e0818492a38b09a41ba820d2259470e36d91c18f9a14024fbc07713ed46fe1158081237b16948c18184a3770dd489251b984b20ada4d7ca8d061e26ba8dbc24d236b1d443cc51b38d3a115429851b1880a1cbc0c251af81e612028d6c6af0a9546ae2a585490952162a8d4c4290cd6469e0b48500a34b012c06d47338fa61cca8d1c06904fd46860cc8548a33f17bc221519d83461abc2a4519b8e621f6a38fc71f0f15466652d830d1519465e3c587e70b49465607c8300a32706fc87e85a2a3231a8c2a4518f8dee1e42397c72f0f15463638e8738a2b7001c3ca51558d3214ba8a3c7f50fc144de3fa86bca24f004c89c511f8fce462a884c7970e8543e63b18744964b066459250e980ca019c10b50e78e061d0a86cc5d722f5435e37685670b45435609a86390655432e3fa86be904320844fbc72b030920ae02590d49053112c89b4827847e451a3e0c34b0f81207e2c8915a903b00d489348178d421ba2408d15513ed203611a911e900f182c88448018b2243e23cec40b0f391ffe01e90ca8fd3176486b47dd846a439a3ecc03f21d11e3e2ea90d8863b08ec18e4247846a091a165c23905950b3e11c82ce859b08e41664461881a1182217c40b085d10d6205843484cf08dc1334263846e098a132c23704c9093611a824c849308d4124424f846a093a190c23b0641128e20784a28863102c2184433881610ca21bc40b086d127e207849e894f103c25344a1881e1282298c5910a6111fe2ca847e8e831e3c3a0478d8f1e1e323c0c78f0f011de63c787788e631e3c39841f98fd207e23e3c7e90f8d1cee3f4873a8f071fa43ec471f8fd21c7a397c7e90e5d00363c1800c8ea31e0c3a847118f061c42381c7dd0e051c5e3ee87168f871f743e147b990021ee23d3c8010f4d1f3640887cc8f4b20443d247f5903e20723eac81f0fa91ece40f87b28eff207c3bf47f190521fc2382c8290e091f4e41487d28f9320a43e447b590521ed23bec8290ef91dce41487728fe71ffc403477b8ffe1dea3d6c80d0f591d9e40687668e2b203438a47ed902e1fb237bc8170ded1eee40b87ba8db720ac36d47f1904e1b6a2ddc7f10b751fbe3f785ba8fdb1fb42dd47458fea16ea3a1c7f30b7507e63a181f88e831d140fc473f8e8207e2382c73f03f10036382800c8e071c0c00646ff8dfe003237dc6fb00191bde37b800c89eb014c27a90b88a5f164429744ff8b2613fa280c5930a0112062ca8480894b103c25245a38b1e168a2d0c58f0b4145be2cc916ea31708b48b35189855e458a8acc3f922b1108e208842282bb16640ae4093855e024a8a1c23f2285)) (q (ReplayFast.packedGroup 6 0x151c02b801900d210cc236845717314ade9438d4d1aca307495b86cb1a564ae45c692ab07fe342295cc5e307f60a8c019844b049a1d2437e86030cfe44941d48d08a56f35949438d4d25522e3401992a6a5530fec1fe8069050616fc2788660a54f178c151844b252f33b4126433587f24a7c19a8c5b19c64a9c19b8d6b24b234aa19ad29f250e0fec94b8c7918c23134223833518a24aac5b88035256e31fc31183410676300462b92a90d661b3c63984cb083a1e543f992690c914aa61fc92a8a56f4a5c94f8c4d066a49fc62852af82121bdc38980d2a55b18b409584e522710cd61fc833506660cbc63f8c0118ae1b2c954c3f103c20774639847717794a5e1fc92a925360cdc19e8331252e4abc1f792aca56b12f420e52b38146034a958c00f00360562957c6cb255b49fc68252ab856248fa94bd2ab00824a1c6c48dbb1a8e310469285e3088e49341588bb100be4a5c20e84bd02ae07840ee8db508ee2fea955c28507f60a741d28d20a5374a7c9438d01253633ec9558285054648fc5bf52aba55a0104955824aa55b0fe46228cb505ca496466f52ab888e1d3c3a487970dfa107493184bd0cfe197c331862d0d9233c425f8cf4a553010494f92870c7a0cfc1a58cdb19d233ec223924d050a4aa43a787490f2e1bf420e864524c54aa63c78c45196949361fd924ca54f316c952c33f19c54a8e3a486fd24c52406480824ca543017c0bd808aa53f0fe41fd83fd064e0c942df801b05054a6e1fc83fb25354a761fc83fb1ad6441c671529b99d2441c6c45299a50e0fec1fe85dd0bc60a0c0348b92998f331c3c9529787f61e643c987110ea21bf404587dd0c060e5c33f83a91a494a56019833f0fb94a4e1419291801e1082947c01321714a3633f83a919b54a2637b8747049935c62de846a8f3b2bcc20f879d08410ed61da9120974b31e41568d2092cb0e1c4b2479d897a4a1c1fc83fb07fa003c0088013005a014c0248055009e09ec14182850b7a16fc2ee82dd065a1e745d28d831986308c6308ce90baa0b9c08f833d04961d3c392814b036e139c6be4ba587f20ff416e8ba518762dac6008c0d0baa112c173824b19db1d24663c6fd0c012e961fc83fb065a0ff416e84bd198e2dc45bd8b7f05ce047c19e82470e9e1c940a581b709ce2e92663c3f907f60cb41fe82dd251211b46638475014a35c4676844b09ce36ba676c23500be102c1fc83fb065a33b437c86f7086a048408f84fd097633c26b8c4e718e503263a3874f0dee1c94064814a8f3b0fe41fe82dd17ea2edc5ee8bcb16ca2ef4946844b067a017c23587dd08fa1d1c37c879c8f871f0c3a74ced8e121d1c04480cf246e092c19e85d519f5331e6148d71198e2e646338ced081608e417380a300be0cf408f928b246d4a365fa8bb717ba2f2c5f18b65177a2f1c205823b067a047c02f80ad0fba4a2e381874ea5131b8410484d709ce151a943c3fb07fa4a162f78075050549ae01e834902f649aa941c5bd2503006414152758c1e43da939c09524e3006406d526d89064272217c5e3085d495e29990f6a49301ac2215245834e1acc1f950b589ce42e2657c4f3083d328e2799090993f0fe41fd81350c720cb2647c5a70a49000e0018005059e42d41904c8787f20ff49364c4587f20ff48e84c0782920e743264bc383ba0fb2579cc9f07f2328c1f78ca315e6311412b8bc3180e0fe41008209191e07940da927307f20fec6434ca3980e2bcc62283f907f632a46478ca3190f0d4c19c8caf190e441e317832699472bcc6228ca31953095c1fc820104121b3c93a4ca395e6311412b83f9040208246478ca303ca28741e98a0299470fe41ea83e114fd327e57991db1889324e2d3858a991700840ac47158e2a1d2a579d249190e2bcc1988c8b067e49fc6574b77a48a0932579d2572492321c883828507f632a42ea9271192601043ee874f0e9a1e5c3f98af3089a2ddc1d4867f0d2632bc311864d09a212f42628c07193e011492d4af387f20fec20e8af315fe12f418d927f195e13442658c071946055c1d481e10cfe323c91d864aa4ff0fec93ec693075149ee0ef908ea4f318b493bc6c90cc149d60f383eca4e728741eb8a26a4e3441c122926fa4ba0ada936c0b305a949ae0a490c70fb949a633f83a8a4cf112c2f1805f0869499601e8149218e0932931c4470bc644aa92fc6270246128a92dc12b02b1495e12282b5220d49562768422a4970fec4f4caf3070a27a2924d107050a0fe41fd832721d647bc3178c9f180e32bc2648355007a1764126874d0fe6495c33f83a9224a322a923c24f248b1934920c7f30e99441e8838c4524960fec9248a5507fa497a883d24907f60ff49229261190e4454649925b24920fec6579107180e495401f84d12482188c18f87710ed21c9440181490c9a0e74923526187f20fec192801301c549069208341190d493692683a6a48b491452a925f86122b7292dd25b195149760248420a4b717542e98c45222a324a92cc6cb07dd495e1fc83fb064e187c317864d195d49561fc83fb0232047c1928c86a4930fec1d292488eef1ddc2805249a492493c64552538706295a928c62d2295493e1c18385138d49361fd86e5074a1a52925d241190e0fec9255249a482321c1fd9249188a492e198833f1916490c6575249a482321c1fd9245195e) (ReplayFast.packedGroup 6 0x327c11b92990fba1d1c3a7874d0e4a1e5c3f98d9909a2207420e84471b5220045cf8d772337010c871c11123ad20063dd81210c4243340a487ed09461294326864f0436059c22d86990ab22004341919b030936a63dd8051046e2fa45b28bdd0242188403587ed0946129427e845b087e120c5f14d9987f20fec6cc910717f536660208051051a1f743a787970e4a36646d483f907f60ff405982dd0b8a0c9a6d4c409193e0fe41fd8ccb19aa0484263862f0296207419681a716f6004c01090e29b330104028828d0fba327c1fc83fb1b32441c6d44d9980a217941fc83fb0242131c6cc8326976304445d84d998c3e18bc6cc52999aa6010402885e5193e0fe41fd83fd06aa0c9419381190042187c2e2862f05ba2fec66a8da9098e1e3c6ccc40900a208dc3a387bb0fda1294305852724ea36626a9c31507f20fec6a991ef253a0d5460e4d53993e35642078bd700a217941468315046e0fe41fd83fd064a47bc193929d0232008460e861f0b8a00f426482dd0fba32f43a387bb0fda1294305852724ea354a943c2f319794a0e04491350c014486034836e9a9b18b489c4ba586960d5460a4b9383ba0382579c5a703d11e7633f864c8e170d2c126433587fe315a13dc035083a1c2c04440518f3a2bcc028833484ab182c87c912080a32e9412a929b250e09ec14282ad172634246a68b8d00be112c94187fb0e1e42cc0168051011605ec60e5283a50e353494d8b8d0896178c1568d09050a0954301868325312e4e943929b17264a0c13d82ad253e42cc01a928725362e4c13d82ad050a014402692ab256e04245db92a117b94ade044808d00be05ec61152ab9a1e2f3c02f92c2a53f4a6c5c190b325360b545bd821304020ff4028804d16d62d9408b929f05c62dfc19992a9931a0c2c5344b93888e11345c952838e221ff4943827b050a0ab49418d651a1d4a0e38887fd25054a9e1fd9124a5070fec94192a38cfe4492941c27b050a0fec1fe912b0bba360e141800f216535962f18600974b3114669929b17492eae2de861a974b09ec1228ba521662eac109820100a2013461d8bf5022e05ec171810912bd09ee1fd83fd04f6003c07142d587f20fec1fe82d725060b5212ad2a704aa35949644255847e0fec1fe82ad04a935969538d650bae36ec9438d8325362eac22483f91a424a7c67d92a325894a9e11f83fb07fa174c2e8825525334a6c1568d092532311465e82130402095c859929d17ae045c02882e3131a0ccc60e52a3865e4aea94dc2af247d4a668c48b8d02124a5e12b8bd6866b1e7419a924fa49e17542e98c5aa49f35942ed8c78866b1e7419a8af2a4970ff46c4c30b14692c9e088836e8c97183c87d44358d92196a19ac435066a316c3258b270d2610d419a8c5b250e318463c8447249631426bed24f14a92c9e1fd9125164d192e63c83fb18fe192c1918683164f0ea4628464ba53e313463f8623047631e41fd86e50cfe1a541d2928718c24aac5b8805f006a111c2f18409050a498c3fb87fb0df21fb438784330c12022423e84570212319c87d8bbc886b0cd494383fb0dca0ff459384351b0635346c484090082192c33f869525562e4c151844d049a1d3c3a487970dfa207489584bd098a13442ee8d7718460a0c095800f02b1192e94383fb06461a0c1d48d0e886b35f421a864b07f644941d48d208c9710d46dd929f19f6188c02086e50cfe1a549558bab00be11246928285049a1d3c3a6870f0f2e1fcc044841d0c96042425e84cb09a21acc5fa8daf1876077c6494d2587f60e9221ac3fb086a349433f911924870a141d2511980824a8c1264d2587f60ea221ac4470bc6010420583fb0dca1a5419191192486017c151824d0e8e1d3c37c8797086a207427e84bd224a147c69285a709963472921cbb10d062e0a88cc041247e0a1494b4d7d8dca35946b592b9171a4aac6848d318d2a330e3418322964f0cd494383fb07fa4aa401e8b271a9a359495c85e3171a48fc03492ab050a0a0c684824d0b7e1d2437e92430d960ffc6954b27a55200f431e8335250e102494d8b271b064a6403b82a3089a09343a78797103a311425e84cd198635f488c8d30a53300f494383fb07fa2e4c94c923f00d24aac14282831a1e09342df87490dfa4b04921c65d173319fc2ff4b278c7a4a6c08f803d07f60ff45cc844708922eac91f806925560a141418d21049a16fc3a78725257a1b841048661097a13a426c814b1b5e151c2b68559164d2e661fd92a7256e2e6414282a1247e490c5c152b7807a0fec1fe8bab247e01a41428283049a16fc3a78797083a12f426686610d9236ba953c05f254e48c493f8d20a2331a4c3649118a46300f40bd829f24614aa631e8335256e4a6c95492bf08924a9c96392c9988a334a963c3f925764b1692c8d44a587042404452a780824a9a95fc0770c7a4a6c0208409066a4a1c6c182a3089a09343a78797103a12f46228cc324fe34c694383fb07fa4aec69886cb0cc20af42df827ca5770fe41d98afea5534a1c95f92bb18462e4c95592a91a1e4b0636583ff1a614afe61d8bab25564aa469092bd8d960ffc6a252bba56e2e6414282a1247e49fc5c14b99888e4a640208409046a1b8410483fb07fa09343a3874f0e921be43cb86fd083a498c25e867f0cc6197c36485bf0c3e171431682830fda))) (q (q (ReplayFast.packedGroup 6 0x2dfc60a8c231b5e13446008dba9847014461a8c01152a310414384c5185e176c0208051049a315c3a385b10bba17a43cd8c230a0610f4221847d003612d42938533185202b42304c1580a20a342f28c6d182a30d462b8c011881315e2ed80410812014411b8623067e13141268c2f0e8e1fb4304860b24ae30a260ac0510bca0a342ed80410996310493f8c1506b20cc41268747216e315a636c051051a176c02083fb067a1334268824d0e8e42dc60381e31b6a49f402885e51a3a0d6462bc2f304c5301e1fc83ec96ff321c60684cd09a2333c6008cd48583321c1608c0d190e32d419e8b7e973f0fe43a7874d0e4a1fcc0a592450c9d2dfe1fe8ae1060a2a12160c2c100a22bbc6078d0106aa0ff41798ae095cf303c68083550bb601042048051051a09343a78797083a20742238b7f233633a2160caef152a0b7c16043198bb60104028828d236e2b9a160c2c100a20fe41fe8aa314e60c64596c2c304bd2b9e2ed8409103a2e7c5b54a95867e0cf4620425f8bb60104204823704b6097c94442c187f20fec1fe8b2d15ce0b0454a46e782461b9a600c3f903c61b341f846e78c4e1292162c33503f21b9c6958bd30082176c66f8c19067a2b943a38409190e32e416284c7099a134469d8d3f24f2351a162c051046e0fe41fd83fd15ea2c04570831b05891b9e19a81f9040208243738bcb03ca0cdc5b28c0084c3014411b83f907fa098412f87450dee182404f82dc98030fe45deca7f07aa280a5b2c2e5188a2f1a373c33503f21b9c0fc8ce3066e01441fc83fd190e32f456ec3b315b90e861ac83a096bb0b946438cb4966b183c30d4ae59aee0142373c3f90dce2cd4607833716020ecc5724b3587f20d3c58083d315091b9e3738c0f09a234042638cf10c5a133493b8cf48dcf1b9c57284c709a213346438cd5199649e46674aff8d26198a572cc8718191b9e19b83b307f2106c57f43f38f1a205219ac1f918b60cd41f98c5718a23134572833b0dcd2b961fc83f318ae07e46268bbd190e31241d9805107fa2b761798ade87e707e46268c5b066a31445de83f907e62f0c60043f3977a2b7408f8ae510122bbc63f862306820fca577c3f924b12b961fc872515ca496463f4ae587f21f640d383ec87e7175c01f83f90c9e1acc1f981a703c6052c63987230f2a10742388c67016a183c63c846b088e120c6304061846e029c030800c95bb2bbc26286e7a4fe31fa19acbbd07f21b9c572833515ba31b42638c0103ba0fc256ec33515ca0fe456e83f103c631ca572c33515ca2bbe63683f915ba31cc0f183ec95bb1334600804b15b92b9626284bf18fe1b346394a1b87f20fec57883d514352b760ee90b08dcf31340288359177a1b9c2eb8c7f15ca0ccc56e8c0095cb321c62483f915ca0ecc92c8c5695cb0fe41fd8af08dcf31340288359177a0fec3738c0115ba2bd462686e7177a300456e84f118fe2b9426d8c6c95cb188c028835907f6048c18f876910064a8c3264add87f20cbc5e18c568dcf1b9c5de480184c616cc18f46e7989a0ccc028835907f60ff46438c4905e62b720fcc1f910021b9c5de4a178dee1c82373cc9f07f20fec1fe832523de0c9c01085c50c5e0b746248a1707de31b462d8c01098e0fe437383fd07da078c8558c7309f649d46338529166a2bbc1608ac4942f0fe42e283fd05ba312463f8c6d18b63004263805118ae0d4c17983f907fa2b8456f84fb07ae0f545728581142d204e0bd8812900335640fc8801252e10246cc8c9f00a2311412b8be9178e13145ae8bcf24c20a141598b6517ea017440e85e505e61e445b0d0b704c92d761fc8b5d19520fba5aec3ff17a5204e2268a5e900331fc12b8bfa83f30c540fc85db0bb24a720fccb61219e368c4098d9910022d848678bb7193e2fa4263812116ba01041aa862116be093460381f8a19f0fe41fd83251b53004c01080dc9763006406e4ba5808649ca5b0c8130082366464f805116c20de41448bb1185e35646208ba5098a1884126874d0fe6441a5d8c05116c20a244098041069209343a687f31b52475c0288041020e0a241a4824d0e9e1c3c87190cf0c5e2ec28ebc4d1219e187c883c64d0cfe4a9a867c3f907f60c9a6d4c05100820a241a4824d0e9e1d343f987250e8e1eec64f8be90242131c0a58d5917f6188425184a50c9a193c27e855b0cfe148c2d38bee96c3204c6cc880116be2d826d1cd5917f52d8661d8041193e35645b08da31b7607e61aa81f9049935661fc83fb220d2d7e1438050902736644008c9f062a01445af8d59183a00f48678da923ae35dc0fcc621099204842078051046e1d1c3a7874d0f761c943f984a3094a43340a4864d0c9e199c0b386990ab6063410d86eb0d124314409805d0f0607e437b80a90a61475e31084c9007a04840288289049a301e3a7874d0e4a1fcc60350e380ba05ec04350cf86aa4a726d4c315253936661fc83fb23dd0b1613082c50fd935de143824c90030fe41fd91ef1001354e341864c9003354c64f83f907f620046178bb71aee13146cc4d778082102402885e5051a0fec6bb8b6b00ba113440e87910f321e4c85b87510dfa099c3ee912b070219fc1d48c149b33441c6204d7787f20fec192801b0086433a5cfc0430082014414687dd0e9e1e5c20e844721c6308a400cd530082102402885e5051a) (ReplayFast.packedGroup 6 0x1ffc17386111c3103265f185d906aa01540248bdd0c12188425e802d081e1f143a284a3073e178c21680c90ffe0b9c3088e20873f003c2de84fd0886183c0248e4f08ea2e7a063c02d17c6176425e8adf06aa01540248bdd0c12188420787270ea243340a487ff049a06bc0db82e7018e00340b187c10b761fcc003864f0c9a129434c86eb073e208435e47c1850a16f4024800f04ba1f045f486111c2a12cc7054be99c622bc470b47c18c4212f4024802d001e1f0425184fd085a110c5cf4be380aa01243078bca97bb08d411c86111be92f2e7008bb788ea2d925cfc4e71ca52dfe2738e1e96cb139c7024b0396060cfc1a08dd89607377c1aa8df685bb01245bf8e5f00aa38240298df10242107c25e802d0026004424a860f08da149c16e875b0f76129437385b90b5e187c7148adf1c822c0c5b28e2322520ec419542dd883e004402480551c12014c6f88121005a004c0078747173e0cf41a78e291c822d9416e4b9f8e4212f45cf814a96ff012420f847516fd0b7616e8e68973f06dc5bfc4e71ccd2d961738e2316c7184457e4adf85de2b7a5afc14b094a1eec3904b5d8886379a596c35105de093a581c61115e248bc16d4afd87720b6a578c6cf15c12b9e1a981b521992b96351854295c3184430d42dd8baa093c125833d06920a141468e291c6a384c1b182dd0b7e0a0256fc34f036a43241274add8c1e11aa54ac61708d9286e8ec824a9003160c0cc858a8f3b160c2c5876d8332152a3afc5250ce2147237dc3b9065510ce2f1844b00be10ca259c36305010d6e2f291f48637178c2258602863342f437d42dd86920ca41b18e3485970d8c19442c58cfa4862161c3eb23ed099e01c80331b95098601080e084bf0a1c12540ed866a07e413084bd058601042ed826701da097c5e58bb717a62d9419e811f049e1d1c3a787690e4a052c0dc83d517de0c8426f862717d1097e162825f066e0cf460c425f858a176c02084bd04be3064572811f0e8e1d3c3dd8725029612f426c84e91a760b2c69f425f858a176c02084bd00a20fec57287470e9e1eec392825f06b20c6408f814b24fa0b7218cc05107f20ff440042c58bb601046078cdf069e2b943a787250eda06e43ce425f87f2080410483fb058903b62ed8041097a0fe4100820907f60c6c3af80ed19be2d746808ae50e9e1d3439287f304be0b1650d8af103d216041eb8afc84bf337c60784bd06b6097c67890cd0c420b1212fccdf181e0c6466f8c0f097a05341fd83d704bd0d6e1fc8a7e863306e4259425f870a4a3432840ed8bb6010425e805107f20ff418c8c411a8e2d8c08f8ae50e9e1c940a581a7037206c40d58a1b1b6a0d6c1ea8adf07ca097c58280ed0af61d0458187eb22cd0c6602883f907fa0c6460c8801990e2b7460643198c46176c020805107f6047c18c8ae50e8e1d343b487f3063e19341ac867f0752341218cc11f0c46176c020831915c91d7e18d85db00822f2c5db8bd316ca2fec08f824f0c460c663a3874f0e9a1da439287f306421f64162c3d90c9d099e1618261097a0cd40fc82c515de0c645e58bb704ce2fea18ccaef097a0c6c3af874d0fe61d3c39285db00820fe41fd831907da0fbc0d386b30296047c6808cdb224a19fc328479d89d233d23b6c4bd0296048426c8cf08ebf176c0208ae485bb12f426c84e91a323474165c5590dcd0b1619a82c30bb6010413084bd03f20b145e58bb7023e0cf41338bfb0596431c16e42678c460cf408f826700a10b1619a82c304c212f40fc8aef06360c641628ae719f50b165778c8700a20ff41628cd505be0bcc534475587e61a12162c11f058a014218cc31b063230ea259c4d519e90c6e54a8c0f06aa340216ec3f907f6093414283ef0cb20e9a165c4bd07f20fec0a581a705b90b0e13084bd066a07e46718bd7183a0b2c16142dd87e219641d442cb823e0cf40288aef1ad60b163118267850e099a161cce300a2307416183591a12047c19e803d1a560b1457285ad0b5e321c65e82e5076648dc190825b0eda1d7c16542c59a56338c60e811f067a00f425e83fb0e9e1d3439287f3029606e46af84e91ad60ea42ec86230f390b0e0288287007a0cf408f805105ba0c6a130c33503f20144162826119c62f5c60e8c87007a0cf408f8cbd05862d7c179831b86361d1c12685af0b560c7c3aa8262863742dc3b4880085870cd41618bd703f2338c02883591a120c6c6b586930d96198a18dc4cf1abe078c60342dd990e4a1a161cbd7058607e4671833d07fa2b82161cc87058332f4179805084cf00f42ec8b9f04990986162833503f2014402085db05822f2c5db833d023e0b0c5e38261179e0d64144824d0e8e42dc3b4831f0b66187c313826717d2015c0318bdd07f20ff42818443227216f401082dc84c3098426684d117de2fec3668afe84c307e45e582c3178e047c19e85db0082102402883f907f60ff457a8b0115c20c6c12d824d0e8e1d4413042c3823e0cf4161805107f20fec1fe8af516022cb457042c3823e0cf42ed8041098e13342688be917de2fec31682c3179e0c76349911a858701441ac8289049a1d1c85b87690f360c7c18e85b90b66098c13382c300ae018c5ee8503087e12cc23e85270a6611845f142c185822dfc60784cd09a233d46008d0096ff0b045bf8c151846133461d4c238582)) (q (ReplayFast.packedGroup 6 0x69c60a40618c461c9c2eb840906821f6408f864f0c9a086c0c6825d06420c7c2ad852f07b205943eb87db0eea1e043a0921b00c20eda077c5970b3616342cc859d16ae2d2c0b4922301de337e3e6873e99b713ac8a24cd590421932667c4db17b900362cd859d088a10fc6568057046e0032665c06b2215303e26884c5181e30fa65ac4d70b32166c6364ca98d26451264fc59b0b3a179a5dbc355176d31ce1a085970b32424463985830b0a35a435981a70bae193c8ba87d897d3165c2cc8be898ff1b2461ac4e9186931f636485970b3213dc2c14c798b2e080c10585990b0a1a6c0f24c738b36166425e84d1099235a46d38c6da172004c25a4c5789ce107a271c4e317b930ee2e284ba986b165c2cc8582985f16642ce80bf0c2e11ba614c6cd0b0d308e317832a98331b342c44c158d661622607cbdd1b4d03c602a842081df03bc07886f6981b473435c4c07a3b6095c0f34c018b3616643f84bfb8b3616642ce843d087e16f400c846e97df014c2778158979b165c2cd8522979745d43274bb784ae31f25cfc77d1b2d1f0610a820324ba461c08b46bba39a1aea312d291087d0ed61798264873f2fe431285d3073e2f543e08bb7177600fc5cf841d0f221e643c990b70e4e1d4437e83b50cfe45145e58bfb17fe13a45f981b902960d3c19c834517822f345e883af07523fec5f74bfb8cfe2f541a98683049a2f445e083af07520ab45f7c2b306ae2f141ad8b689797166c2cc81190242047c5f68bcd0c7212ea5dbcbf917962edc1cf85970406082c2cc815703d62fa63648582976f2f2c5ee8bed17f21f0431285d30b2e166c5ff8bb7098a10743c986fd076a2f8e33f851e97bb166c2cc8b5c97972fe41cf8bd50c4a174c101820b097a13ac27884db17e607ac5ff8bed0d6a18845db841d0f2a1fcc327835106762f045e6812922452ede10886e3008200d45e08b6922c60acc1578bd10d2a46ea5cfc4bd09a2131c5ff8bed16ff18b48a04b6b83ca16125aec12b09691fc620b9104873f0e7c3e0c28504a20a745e046638d9e07842c3439f8fe218942e987c10efa1e443cc8793073e1da43dd87270ea21bf45f983b5101a19fc5dd8b5d17a22eec3318bff16d62f045b8c35504992dae12882ad178a2d962f286008cc716642ce86cb223a446c33185c50c5a18bc5f984bd17da2f34373852908ce2f9a5aec67f0d062ffc365911d0cc6187c316862f097a2fb45e6812106660c7c1c6814895fb165c2cd88218cfe148a40dcbe1088a2f12406c4eb0d351fc6020803f1782476c5dd47c18efa0e7c5f9869b097a13ac20e803f17751df62cc859d0ec3183c233469b8b2e166436785828c4b166c2ce844d088e2da45f085e780d610fa1dac5d30b3616749318be1088a2f142f28603089a10fc0358b68873f11c423b8be685ef1404225868885bb1abc0d183ca84bb189434d832084ab158c34291570b4506be11f823d0569032603a919e818f012402a80530026004420f82dd018e03245ba8b71035e2c0c273842d1c0a1254917846d08ea38020d7c0550092014c6ec81210c4212f4016801104aa38042368527094a1f1439381ae84ab01540248bb6835f43340db8b6481930b74310841f097a00b411a85d9073e03241aa8adf035e0c5412a82e70ffe1d1c3a7874d0eb61eec39287f3094a4334327864d035206dc37586990d7a208c40d87830efa0ed42984255835e00b41cf82dd083e12f40648355018e1884027804900a6004417b82550e4a43345bf82db0772139c8a942558bb2202412e41af805a0e7c16e85d9083e12f40648355018e18840248011035e0b9c12a82f786aa176431081b70296186c39286b31012193a12ac4bd04aa2dfc16d83b106421da4401825c835f00b42ec84bd15be0d5411a862100921ffc40687470e9e1d3485b87690f761c943f984a509464334327864d0b22059c0d781a9036e1a64375866704aa0c8418f838d218a061439487730efa1f2438287f1244a0edc28082f70bce0a342ddc06304c909562738e2481930e7c16e85d9018e188420f84bd00920154029802d0022095458182eb019109561cf82dd0bb2031c310841f097a0124029802d002209542dd8de106960326064824e8b7700440298049018e09541cf82dd0bb2188420f84bd005a004c00785bb049603263a387bb094a149c2368de90a5203222ddc2850ec212cc2dd47618b7e0ca41b185bb850e376a1cfc12100a6012416e841f018e0e7c1a88de30022048c6ef8b6f16d6004c24a861b0d9e37b423a8de908da48bc216c63306550e7e00880530092188409081231bbe17640168255049e1d343f984bd0bb2097632786b30c35095617782e71bc62bf46ee40c7883e0124029860f018e04846f484750193139c6f640c7883e0b7430785c50c12188425e804900aa014c0168013001e103c0638dd91bd208d42ec80a5073e1d1c0648b0306a20d2c19583291bc637841d883b906c637746ed82e72252092c12a876104ba1c0a1cfc5bd0c12103c3dd87ed0dee128c27e842d16b9032612782e70c223772063c41f0c1e012402a8bcb05ba176420f80c7068208ec3048621097a00b420782eb0ffe20343a3874f0e9a1da43dd87ed0e4a1fcc18f84a3219a193c326838d073e06bc37585e32189031e25e804900aa00b45ee8be30bb22b7c0648751018e) (ReplayFast.packedGroup 6 0x354c67f4b4b8bba1fba40dc5dd0fde17942f182cf0542138c60582110dc60dcc2cb859b19d6047c40d87e9169649aa40dc5e50bc6326c2ee821500d20a0c1808c2f1ab2165c2cd86e30a46147434a84ed09d242c469d47ef8b36167421e47e98b3616745cb844516f1138e2cb859b05ca0fd6278851c85cb165c2cd86e30a5d0b3e2cd859d1a261114646409d85464a52001c39f04c61a6c7128ca3001a16642ee85b70b6a16ac2f285e319de33fc3e792751ab2000c64d8c892216015c00c806b1bbe2de401992950e8e1d3c38787970112041c04e8c85015a1bdc0918ca109c62f7495a8d3a813b012c36f820b0c220b6c04e81dd0791000e025800d0dbe166c105859d088a000c30880b305b62e4c1e440038bc633ac19f859924ea35642d985b10dbe082c1e68cc5015a0fd469a83b305ca0b3c001875b0e8e1fa21fac5970b3207741fa86cf19e20b7c5448a8b0aa6280a3e7c59b0b3a206a1cfc69b0252328c10a87ef06c6429c8f785bf073e0ee41808283001e054c0ac81dd09de2eea1cfc69b06c647bc0948ca30dbe080c10583cb1a36387c1cf8bdb03d61f3a847c2b12285346e68d91fe8e1342dc3844ddf851a0a8c5bc47ef8fde1a6c09490c504c6377c84750c58d36328c1cf8bef17b5423e09486df0416012c0a981df03ba0f2c368832b1ccf171430d4ddf8d3604a46518203041618448ff82d705b2387c1dc80111bbd368e02089009a3702cc025812904860d8c85385cb005609ac1d24cef8b3616746d14c7d83ba054a131c69b1c4a328c2cc8263178249d427c8c7d18d6317c2388c768fdf085489642638d36399c13187ef18fa35a468f8331068633e46a18c0f82520774278908e8fdf1a6c6518e1f17e5098e733800d0baa1a6c65185990fde2eec93a8d1b218a35646ab8041097e10743c887990f2642dc3a886fd219e43746078d39051a0cdc1258cef05ca1d6466483570c2202cc13182d8a1bb166493a86cb0f1e2b8466450cf9ab2175415083310686180c6778d390cfe46a2131c2f104c5346e5f484f11ad2346c198834319e634f4863c12903ba423a6b4c6931ad14316294869b0b2e16642788b3b0aba2d0285ed0bd06620d0c67050bd9a0e0cdc66e50b58e221e8a733c69b001a399c85a867f0baa13e469d829d0c061ff43a8824905d20b7c6978bf9198142d6733867f0d36328c0068599073e49d414e80410baa09343a486fd0c06356463e90b188e233c2733c69b1ad3165c2cd84f10a352fa62728bdc97770e7c5ed47ef89f21a6e7128ca3001a2eec60287ef17d21a6a616c363064d2fa62ea87ef230e308402090b50b3249d4616841d08e212f45f48c388fdf35a48c38c208d37328c5dd800d1c4a30546108c050082310c733859924ea30b420685d5046a302c85a841d08e212f461c869b18360d4458a90b10fdd2c562cc859d08b6115c58a50b58f2642c637e85d518160a743004ffb8b32167405a846e9c4b095c7124e678b361664310862318661fc46094e5f83be165c2cc8e3189d61612702ce051c4a077c2cb85990b0a13ac7024e259c0a328c70f8bba9c4707840ab4e1f873e385e27a8bda9c2b0e44709c1811c171cbc2024e059946381412b8bba9c0b381412b8bf29c0b3814238825721762f6a702c77d04ae2f9a700c4d916fd137e26f8b7e9bef07842c44de9998a11146424d699ad2111c6134ddf83d6054a651c77d194537762cb85990cc533d601c85d505d60a741254ca3994633d427587809bb71b3c2c44dbf8bca017414b82649b77175486e4db58baa092a614c1e10b2e166427b8c289b67184416d4da789c22f726d1c5e50bc6365e623844518c9361e223841c9aef139c63c4b6b8b2e16642798bb716d533d66518cf5185935a62cd859d089a10fc0358b6e99eb030c101820b19ea07946b484e70d3533d667a8d6988e6308267ac5970b32139c2c24ca399ea328a605c59b0b3a17942f18c0b088a309a6afc59b0b3a1892636c4d718d933d667a8d3f89de1e0267accf508ee34fa6acc59b0b3a17942f18c9d088a35d26a3c5d3089a0a8c3014d3f88ea355a69dc59b0b3a17942f18d1d992e11146a84d19808a34261588d0180d2026267fc59b0b3a32cc2228d8c99eb364c3c084ef08e6358a029c053217133c62cd859d0bca178c65384451b01328e61c8475185931ce2ea8039049d1b9e29486e6987f04a41954c0f9a720cdc64e8d1719de0d8c3ac4bf98d962b825cfc2b322c511a62cc859d08d10036006878109d236cc60a8d6908e22e7a5b5cca30b2e080c105859909f22daa5dbc6cd0b0500362cb859b0b3236fc60a8d690efa175c6cb847108e636cc5fc800d181e16142c181a703be1acc61f803f176e2ebc6d38417220a450467f861f18e52ebe3108bcb2199003660a8d690efa365c2398bf908e236cc6df85d70b2e166c25e8cf5187e2edc26a8da70c42335467a8c3f182a35a43be8d9708e236cc6788baf09aa369c0908dbf0c4200d425e85d70812200c404880b0f761e5c252841d08ba11240064cf5982a35a43be8d9708e213ac6d94cf1982a35a43be8d970b3a165c2398bf919d304442494ce3809e42d260ac5970b3a1f063e084928dff001c37f4b5789ce14725a5c4bd0a391f5e25e87818b2e166c28e452f8d2a148a006c00d1b0d0f668ab8688876f1664866864f04bb)))) (q (q (q (ReplayFast.packedGroup 6 0x48408f827b16f218e405344e38b36167440d44b3854617541a4926b001248c202dcc9f00b616f42cc859d096604443e7846724ba35d42398d508967165c2ce849284f7166c2cc8119024212ec5bc40e78b361664310862316f24414053408d8bf6193202dcccb1936016c8c48c6480b7016c05380e7059e332c64d827b011a0d2c1a18ca30d3633fc69a8c0f0f9d09ee02d80a701ce0b3c66586e304f6354492a8b4a84f7332c09d87cf049311cc3be8d748277165c2ce8ce881431324326405b9996326c0348003042a0844371823b062a016c167837305020a0c14282af18ca0c042ea8331185e35d420680a119fe04ec01e824d0e8e38045bc8627162a1fb209dcc9b055e31942ea8285062a08ec0018ca30d361f3c5f48b790c4e04ec0ee90c0827702cc6178d75081a1b7c1058d3507920ba412487470fda182416d40a1859e1b8c31e8d3080b7332c64d908f00b62964632405b80b6326c15880690b3616642ea833d007a0a7412687470ed21b6c30f862716f212ec009809880b7326c68c869a800717742f285e309c6000c3f48ccb0142389434d8cef0276029c02d833f059e35a467f413b8bba17942f180030fd2332c050869b01ce0b3c2f98c6d09e233fa073cccb17b902862f285e300061fa427185dd193602348c48cee811b0cf41a480a709660b3a02dc4e306620ccc64240038bbe34ec2268ceb0006178c2f2808d19fe177c69d844d006a138c2f085ab0b66165c2c6859909a20d0420e87910f321e543dd87270e221fcc0538c0116f2028409084a3028a12940d3818d00b617d432486b30ab6162467840a18bca178c0468cff09c60d040538c0116f2177c69d844d006a16ac268841d0f221eec2d9813b094a05e42f185e50bbe34ec0468cff09c613441aa8cef027602840bb858d0bc216cc22680350b5610743c887bb0682029c6008b79094614043e887410a5a1df46ac40a78b36167429740a1889a00d42d5841d0f22178c2f285b50b6e016437b80e7014209ec3e782852201023667585e30bca177c69d844d006a17842d585b30b6a16dc2cd858d0b3a35a4605808d097a13a426c841d19e22de43c881210f76128c25285290a56356461789fd02f205dc28087d10e82016437b80a71bd127f62f285e3011a13645bc84e919e216cc25e8ceb1ad2302c09085df1a76113401a85ab083a1e443dd84a50a56128c3cc87110e4e1a4c2f085970b1a05142a9805b0bea27f2046cca919d5016e046808b043a016c02c8cdf0a0133ae2f185e509c608442cd86e30b3a0b3c2f98cff19d6389434d8cef09e20cc4636844506ea34063ac8c8899d7178c2f282cf0be633fc2ef8d3b089a00d42d585b302f633ac25e84e909b210746788b790f221e6409087bb0e4e12942ac814499d7178c2f285f319fe0aac2ef8d3b089a00d42d58b7f228a2de433f84c7083a1e4c37e86068bbf138c2f185e50bba1fbc2ef82cf0be633fc2768c6d069210946774c6d89c6178c2f28ca31c4a1a6c3e78cef06620d0c67590c71a6917ce271834b069a32122efcd090bba1fbc27185e30bca17cc67f84ed0d26197c3178ceb067a177a2f9c4e30bc617941aa85df9a0233ba271c5e30bca177427185f31a761fbc64d8c6d0fd2177c684cd3f0d3531b60248d088bbf178c2f28d1319fe17cc69d85e10bbe16ac2d9859b0b1a16640188d7b19de17dc3a3874f0e9a1eec39287f31bbe31b45bc4ddf824213242518149094a193432781670d021a648e14d7b8bca178c27185f31a7617743f78d019a02326a68dc1b90d6a2eba689c5f31a76138c2768ca89a030ab488a45f7854609322f9c5e30bca17dc2f984bd09a2131c67f8b7f16f117ce27185e30bca17cc67f8b778d262f3236dc35706c633ac08f831e8be717dc01f85e30bca138c2ee859b0b3a17cc67786db089a10f43f48a5999360acc0238d008db717dc01f85f319de178c2f284e30bc2177c2d585b30bba166c2ce917b0d0217d436d843d19351b6e01f841d0f2a1fcc327917b06f2166c2c6859d088a0ab452c86db0eea2ddc675835d06c629525bbc03f083a1e443b4811f063e486c52f4a59855a166434c8a588be716ac2d985f28bef178c2f284e30b5616cc712869b19de333c6b4804116f233fc26285f38be645ec20e85f5236d17ce2d585b30be617dc5bb4cc5a4820932642ce2519dd2f7664d84b3856201a4259481b9a6a1114648480983be1612297cceb088a3222271c5e50bc60b3c2cb859b1036300429787e909c600c45bc812110112de62cd859d194211146bd44e389c61a6a5a5cd3119fd14be2cb859b0dc614bc40d8c010bc6327c6bd84e318162de45a581210b66165c2cd8bdd0e8e1d3c3dd8725094a052c2ac851d09d233c25eecc010bc6327c6bd8b79169604842f285e3193e326c03485ab0b2e166c291851d0cb213a46788bdd029606dc3e7804304ae0264677828504992f762d987210f7612942a7855716552de625e84c7084634ea5a5cb4b007a33ba5a5c5e50bc6389401b803f0f9e461c69d481b8bca178c2ee82110dc60dcc2718c0b1696326c40d803d006233bc5ee8b96903717942f18b4b1936084437183730bba206c6778b7917bb0abc8a14b7989c6302c2f185e5059e2d2c675811f0b2e166c3f488098a3a05ec2f185e50b5616cc25e8813029234ec39284ed1012) (ReplayFast.packedGroup 6 0x1802131c05b00be166493a8d5708161be421984590ded05160308e250fae08ec0738e010366016c6ae812123122e442258031035a34340bd92a10e1a1c8c0a2825717b606dc63f8d628477039c0d9823b04c646241548b9084c70a1488a423b81ce018414e8c5e81cf016c2e9844704c60df413d80e704760a841c48c591782328c01b81b50fae04841a2917c87130aac02d84470ba606cc71287d7007e048420e87990e4e46245c58b69068a0e52073c3f501ce0e7c13d837d04c6016c22385d300061f5c01f8121083a1e643c987270ea21bf418f860307120eaa1fac5970b360ede1fa869a81cf0e7c13d837906fa098c02d84470ba606cc0018e2523121f5c01f8121083a1e643c987270e221bf4950860316d219fc88d80e7036e0eae0a2839702950e7e153827a8713165c2cc81a718322f040db8c7684f709ec349823b050a0eba13dc23b036609ec62a918905522e1a13dc29d047708ec020827a8477098c02d84470ba60e245e08e250fae00fc11d4395836a052a1c4c05b088e000c2e98ca3006e1f5c20e87930dfa2bf4301437d84c6016c22385d31c0206cc0018bed194600dc3eb841d0f261bf43008e0106fa0a74638437da3120aa45d1431f86920932131c05b088e098c12b831f06fa31fc63b437d8b3249d42388c6a863f0a7401f827b80b6111c2e987d7047710743c986fd000618020d9c05b0476328c34d8bc5199e32840d9827b182a325c223826284f732cc26284c1192e338c65341b384761a6c6518bc51c4a311c13d8ccf1942175411a805b0816000c18f8cb30c420df41c48c97088e06cc8bd841d0cfe1e4466d87bb0fda329c3048ffb193a0e7c3738c88871313bc848437d863e32cc11d869b19462f147128c4704f6175402d86e30d2a32348a282a10d0613bc88c8c96863f08ec34d8ca3178a3894623827b0baa016c6b48c8d05420c7c64b84470366240218fc23b0d3613c46519091178909ee025827b19660cfc1a88c89192204a463e427b84221b8c6b48c8d06ea0cc4680423b87560c7c65983b70c3e08ec33f865e847708ec60a8c970ba61f5c02d84470712297c1db831f19660eac0d9841d0f261bf413d8ca10b361664931837d16a2126c5aa437d84221b8c3498c8d06ea0df45974389863e32cc1d587d700b6305464b84470366174c20e87930dfa08443718395228a19fc3499263191a0dd41c48af4876f0c7c65983ab0fae016c60a8c97088e06cc2e9841d0f261bf410886e3076e451433f869324c632341ba828524a62bd21dbc7d700b6305464b84470366174c20e87910f7608ec13d8ca1094a0eac3cc87270b2e16641ca8145034e15641db8587194d0e5618f8cb307561f5c02d8c15192e111c0d985d3083a1e4c37e91450cfe1a4c931839519190ede3eb805b182a325c22381b30ba610743c887bb047609ec65084a5063e32cc2ac86c9194d0c7e1d587d700b6305464b84470366174c20e87950fe609ec65085970b36188418f86b317c6192218fcc15192e0eac2cb85990b060c7c65343ab8fae016c60a8c97088e06cc2e9841d0f261bf43ca87f30f321c9c13d8ca100060eac65384e919660edc1aa8c4704a20a1430043b78c42165c1db43ab982a325c18fc4710efa327213dc7d700b632d464b85d30366111c65a8c970b36166420b91051912165c13d84d919660d04311882122f509ee65a8c970b36166420b91051912165c28d8b7f228219fc659861f068245ea11dc59b0b32048408f8ca10fe232220d9c03f0082389462340ef8f421d3a073cd1f1752027601892a080b7027425a805b0ba614bc02a90b900b6174467f85d30b69029e1a98d1a80b7016c04e80f109690186276878080b7027425a805b0b3a166c222852f04ae1df43e784731939016e29784090f0212f402d87e9103a1e543f987990f22113404e84b51c4a09ec0188c9b09c633fc0308d8109aa2de407380a701de297c1a682cf035b0ab412840ef993610243c084bd00b61fa440e87930dfa113404e84b51c4a000c0bd82cf055a0d8c2db83aa81cf102440e87910f761da422683411026297c0bb852a80c333fc39387690a5e102425e827b026e166c2c685990a9a13ec20b8495220a039c053823b06821f648bd8a5f0c9e0c7c0d681b300c2159c07744e3993614bc2048781097a016c3f4881d0f261bf43cc87270f22027425a8e250062000c26c8b7909d2138c6c085df02f60b3c15680e3002217841d58363014d17863dd85990b3a08ec31386e70fda35d4304846e8bbf09ec0a281b704ae1f3a2dbc67f055244aa271c05b0fd21134001867f0d2644ac15582ce896b166c2ce8d96813b1e0425a8b7909c633fc310805b0fd200cc15185d50b2e166c25e809d089a14bc277869b06aa09343a687f319a902762718cff00b61fa401985d50b6e17dc04e83550696029c1cf82ce8b6f016c3f482a30baa000c67644e380b61fa415185b719461a6c3eb87cf048a13c46b482cf057a138c52b45b78fae016c3f482a304f649ac5bb82ce8b6b13b429744b5896a380467f44b58b36166420b9105014e16d42db84bd09a212d4947852e8b6f016c3f482a3252a1d343f9833f0c4617542cb859b19a916d6667869a8a5f166c2ce8d1c89c7012c1a1833109c6029c0ee812902b514b621f800f217114ae313831f09464894335877684f7)) (q (ReplayFast.packedGroup 6 0x96415a47c787c60e7488846bf901e1fd487a44d38ad2106c0a086470d7e134c3e388228d7f15a432386bea2f70e7465049c5861a0c144e247b7885219ac3db4a4d861a0c1452644a98a4612a429251758a563f4a8abc165228d454e14e82871c21451e37691bc9ff71bac90483df0c823fea8a2c39d0726273a8a0c7f50d6d44d626b8510a2530f945085123861229ba36ac30914ed09563758563044e451c36a8254895312a41624f6985520a4414d8f68a1eb190487a511d8ad2106c23d511b80d202524d1c305134525861828960a2331bd411285630b46441e3f5878d241144162bc91a0a1fb020486f50d7861629ea85ac30b139938161858a769b131bc42d2498b819a28224bfd18522cd05fe09e822307ce3814084817e872b0e544bf830d0612262a4bfc39512fa0c144bf439586220c3c6c441f582e60dda0bfc13d07ce435c2b387e30fc21cac39a817f03ea0e527c1c52f0a72112c0e044ff82d213fa644cf831912280a7c1c13d027e2a12384c709199d3dde7bb82e31d293606154829b1b0114be2978d819b023e0c7e24d3580be499c85a80888383070469a50f58d721b5434250e5a1ca3a1416f8e9ca1cb0bac1718f6ca1c70b8c7444f8386820d547c14e27867e389a3dbc7b7090143860b29004a1bf059c28090dda1be0612867c56707ca329a865c38718f9432620d856b1dad16d601081950b6914060b385009c973eac14d8e4aa18f05941af50c587b632d2861c6f12181140621486670a014306113921c9b0314bc78445398a723602590c457164142c615b8269215f0ea415e4fa387ba32d2564c51315912066226844b1f45021e40c8086a157017c64e8d64a14f1eac0ba508b8cd20e34344500b8dde36ea802c6f52379382e112813d07ba382c0c14ffba1961e1a7d8d0c303093dfe2f484369e3b00cc437844b00be439278dc18521861a12780c7f7216e07c277bc17306e939a66e28ea308963aa2711c4eb1c45395e2268990849b01041264b6196c21d1a714c01b01292c0e2248ff68b7700cc0208e1a83e708ac2d290af021507c62f485ba8387087c1f29110838309145818df1067a38a20c3c1c103e2070a0c1c18703e6060a72ac1f50379387e28c81569c131dd41af4e058ace435c87e81c29c0313f42914df38a4a148c26a85109ab3066c85249b3808635640218c0b05f9269e153828f1ed125ae3798dba92cb25ac4b2838d072e269a4b5c9b306460dfc4b54de980e20a026efcddf1c660a4c7064ddf85520a447e54dbb844a46c26cbc3411ded36067d88f0106823dfa6bdc0b501b9356607d80dc9aa7112c7454d3f80ea09fa69dcdf30526381a66ac0fb19a91d4e2f28dbf0ea6180269acb031c111e1637982250f0934c672b8e69088e393268fc4291ca93476039850b0885346e113866902ca1bc42d287e31a271cac3ba880f1a251c2601887089a270d7c0c083410d09342637586410d0934063788cff844e1692678c16523791d763ae826499df0bcc51a4ceb8162072c0704be980222fa2674c39d15651e1690d87850809336e51f8cdb1479337e8e485a499b710a45214c918de23242650c2251941335605982fc932b144c4ca4ccfa30a1692665c4290a0132d61168ca0995b083408b4ca7a31643d44364ca18dea465c4364c9da26a022264dca85159619045644c97825e12ea648c3d90b4932361348374991305045064c8589d2149263fc6930a4931f6334868898db455c2d24c4781f20bf260cc1111bf52f765ee8aa987be0f445544c0f86460e444f04c0b8166037250bca1702952fa600c809497c7191c3228ada83f707ec103811697bb2a3c1eb8a7e978b00d4226870980ba36fc3848088975f04445bfc04301b92de611781e496ab111c7624b5180d611025a5c22f022d2cbe2648bae962b089c8c14275848609d2573c5d11aa5029e26180a695bf00e456f4a598446480a413d23f104d138e09884e2837f154c0df45f78baa17da18fc03d063d05162e9814494af0fe487049fd806e2b9a4fbc0f323c124060c891b290df00cc6dd435b852e0d6a133c04104cd2076204881c900f08e440347ff846a1ffa436c6f52115208609b8e049037139492848138b3242aa0d9c1b319591c7e075822922221c7c08547e9860a0c2444a47cf87de1e861fb819707991dde90f8299054e381a386c53308d91b9e0f0815a8db701140ac43a185120cc41d045478aee151a1afc66906bd192605980af060117d62d187b90901151e25481990a8d17ce1a4834d1c111786039843e8963006c0b684b08bbf01bc10b45b7854a487a2dac15903cd163611780f7042d161e2f282648a7314e419f833d1e9514e678d8355200914be297900b06aa3c72297c33f067a3d6a295c44d08923f5a271c20b041210b224dc22503010fd611f84130bde094a1dbc86d10de173a1d5c0bd0a7211b21cfc0b305b506fe0c681be872b08840de41bf844206fa1c4c6f1242909ee6ce8c2f19b1098e378822713ee488a11dc3550682313a0a2c44722fd039e2cb859b076e0184073814518be17547008d5d04761f5c090803d04c62f6c56f8d2f0d9609ec1be8349067a343467386930c5e19721bec03d2192093213dc5970b32069c0db8d6309d2161a131c0e7028a018462f8e011aba08ec01e81210baa08d402d800302762e4422582630fee) (ReplayFast.packedGroup 6 0x19c434a4f199eee0bac16f8eaa9c37005401180dc9bff424c1414b039efa0d5419f8f188e73461c85d81e68e6f113458141f79fe63fd42258e1a82fb088c09e80cd030e1cdc39c872b0e3a05f40fb810a988f311c4c680d112e1311e06680cf1405262e067898a903337fc40c8c469c4f17bc2204e079bfe0a747134dff9c0e37f42238dfea3e30efc8f84f7d9dfe0d047be52dba25a4b6c17f52358c660c9a399c9010e6648d2923c5d9248d4b7600c80fb050244b287ac63f21e92d3684e92dd08d52d0e5a18429169918d631a86310dd14b9e33a86e90c6a14427d3c4c11f4d4b962628fbaa5c70d541be52e18996134478352df95ba427496ec0fb0601137626e841ea5b703ec16d462b8c5618a437452d98562026a96bc6a507994b563c587e7244d19b6337866d0b9d194e8b8866d0ca61a528f9c22323e5119623284889ed7030c0f24e839cd60d047414d979b2e3daa969c22f16f24b4636781e6a59f079c06180ec9c170e4470552cd8bd61ba2599d23b1665421e064912ca10312fc2659086a08f18dc015916d00d244b27e5c28705323f2a599c3d1166538ee84090890a52421a580d035208e113471d4aa396022a141e88aa296030f6c1e98b00a5974b1c964ca8107be2ad2963c3db07c62c4a45dc8bb117a00aa35dc3df0dde1aec90452c58c26119a961c0e7001905362ed84c7024249920a3c14d000a051a960c2350516017495fd28b048d4a0e2259282a36319cc8d850c7871a431a8d7c61d235d12c633a84b08bef00cc2fb51058d46441277bc67d1ded34fe2f78d3ea3f70fac8fd52bd9d7e3adc2238eb4a577004c00d8098803b005400e80989f373e6c2628fa0a2f33f14743515da2ba41aa328c5d7007e13448bc8650a1f3182c87c8806a57329241c38a38a56f270c1ce8a48a2df28e452389c3242629226e3cdc7089a3ad28a9c085030937366e684471ba941d6226844920e93f167ca84731f313da68b78adc9cc7132c25f8e62978b0bcc5e24d3b9ed2454c69d4f298bae3f12708c4e70da10a367918f2f098a3ca2144c28d05420a24708428d851a38ca706c2a305163f2a146c28d1c1940ae01a90d8978b0a5c5e2501ba0361344263902aa0374084264901aa56b4ad46f28deb098a37c295ad2b509a2131c73152b59c9a132472352ab8c46193a130c01304c13f3e310864e9c1f3f3c71f8dfb051a383a7e7cfcf1f3e0a5c7af4fcf85160a8c7e752a7807e134486c52a38e2a091a514ca2907c20f5454f4a2994120f4c51451358a4a44d429152a1802a008c0704ce999d2275248ad26312294a7e7a984c51e85498e1ce9262a53b01f40c24ee188923b82515d29d14560f4c508529d87c20f545524e09a2b2382489d4c6d87c20f544e949c1845a089410f89c0922b245443a468789ce10921c4c6f118da0e221f9c64124120fcc3435215a1aa0b127d8c1671f62485212ac3df04a94a6e2758524a53315ec36847878ae6468235fc7890d7e1e1a94ac2bd06ce0ada947c5690836169c834528d8c5e13a432f518da31a042a1ecc6f107b13dfe0318f7ea513010c04a422b845632424d8c9b107be0f944b849b192f60f744d852878616217a0f9c6f1010246fc0fb81f2a4e3003c938527383d613ac0f242f981e60be2935c4471ac9498e1c38862a4c3111c29c4915870a24526acc47108ee3b9a0cfc19f1ab1337e66f8450a4b305cc1d452578de61012929c62f065132b60fe8caca12b4254191839d10c1384e0b38e1294330f741e88a18a4a341a4844844720e541c6838844920cd491605880af042d01be0378440a4830714070521d86560dda4f2c30513c9475e1ce91d69b130f6c191447985da11e2689c563194d0bde1ce82f692c30c3c4b049a5860a0c3c4d24709844e36243f1880f0de2059490e870924251cd60b286691a2515862b0873487b3362433383d8a47f153427d523182ce4012912c6f51629488e36586608f7310a42d287b9235d4866364861aa40726bc15d4e55827a0f7472a42f782ce199c11286f307ca44446dd87890f9a203c17b4e558436395420251f7861622b2539ca730616264a86bd0d7133939563c4878b0e561cec72a4bbd87220c8a462c41708260b144624a07940e2ef28f0c3dd10f5281e1ee83d1140d475e2b28ca69c13067c16c45678dda04f42b3473f9c121cfa3aac39d241219043aa50b5a16a257a8e4d0cf1339470e1e7917a96231bc458845678ace1cd610d85a30fc61f8439587351cab39540c050fd844643f28dec017004a0382709c2251c2546ee1bd8fa2a36f145464451b3882e104c46282c5116946c613483a31ded384e09e83dd1c251c263848c7ca353090c20b86390b9d2c468608b112425467e42c885b0b9d234646788d10b9d233646588cd0b9d36066c081c0889f106c2275197808602627d7c16704c648542648cce988f3ebc2248faa8eef090411f8c468d1732244e789d9028626fa343c68b0da61a1a2dbc5b70eed267e182899e949f0c145275185861229ca53cc99b061629e2837ca6f06162642702ce051331413e727906f089a413a8c1c199097145fe1848a68933f0c3c4cf41bf8442459c3f080d10e6a06fa8bec0b705b1294e8be8305061a294a8beca7b0612292a4bfc22702ca25fa3dbc0f302d21eda527c30d149d43d6323832294a30c141868a508feb))) (q (q (ReplayFast.packedGroup 6 0xdcc32f89430052005c4358159072e07b40f48257043208bc1188a4f109625043ae925686e7473c49e85cb0052005c1b9890d065247ec48e831710d605641bf81e9046225041e8886d0efe43c21b9c5cb0052461419586a50052005c0ac8372a32f05640f651858052005c0ac81e903fa461453483a311490dce33981ed00521b441b988a50746465c0f481fd06ea29a41348c2323fe48128cbc205032e308c53443738da219cc0149185232607a461182050d260dca8c2c22f0622212a891d2b7236940061ff8e84930f0c3c4c34fcb862226427c2d30506013d8e188896e99df0ce4501444f99de113a77cc0c92382179a677cf7d0135293e52783511a85293e5278f0b06763be2527c33906a63e12408c6e90a76167a3d2c6c50dd11b562418adc889f113c04d459f8c6a12e2227ca4f00d60264023920f232e1e948fe848f089e0fec0288811075a43946778cb6889f293c36a859f00d602640248045193e01dc21385e7088217ac374844f17561b143608f618a0613ea36acf610922294436a4f6189224a927aec6c71755293e0358099008e293a74dc5eb0ce24922527cd3f149e3a6c7b149a79f96269c7ae4e9b80d6120c22085bd241e11aa527cd3f0222271452784731ec1293e0359210938b27141439000938b3a6c14e8e7e8f4b123c92e84910bce14540358099008e34fc03b8427089e3d843d28a4f23091e963d2841b14991e9620d9122889f4a944e28227261615748b387e30f4a113c5268a3ca617293c520517f861a45fa5c6c53b09f52c0e5818b8ca5ab183437449c5938a270a90bc165071a485a968c0f30c3a17d2952ca51148d429e2ed90a6a52f26341888a36a42b173c308830093132624186899aa3c718448ca51b5948e27fc8678a4aa34f1ed48d750dd8cd6059c86e91a6a14f01048da841ca037470484e4ff98c223fe27b0d01b1ec20a4c7d5501b853a0a1c7e94f639ec60a741438fd89ec73edc1498f62a0030a4c74943218c460c827aecfcb1eba0a4c7c84fcb853a3f2a0d5c1ab023a052a7fccdb305ae02dc8964da38bb6368a7b5c16721ba48ca794c095008e0ad278fc611073d3c7678e8f1f12fa02144af4f1f810602044e14f1d947a264403f89d483eb19f40fa4b8d971a3eb224ec05f081e1be437b849d24cd262e4c589909e2f184c29b846c9b7f120c7134db98a6e4b126d0c4830842003c0088d710881364e17982649ad711f42194d63867e0d441aa8f169a87350c19e834f2001350e79d83371e3d34ae90a90d299f30e148f44cd185463c7227cc4f9058132f61fc820104120fb496883ee98ef0bcc6df4c5b862e3fe261cc59b23c50cb6319832c895b05cc33e90d306ee09a41d7419d833a12b42a24b2d8bb22cb260ec01108412d7e11781e89207048456f834f0b5e2d7a344c1650e8114c62a784550b46240c2984295852a0a5c3444bf99cde131c75a428da0360a325f9c60f08d92f5e85382169787172430d4ba98dba14425c6c2451606400c19e8f468e2b174c794424f8072093c38a80d294d319cc1b94319a3320792132c31904c91dc61fd83fd14d20c5c53542c187f20ff43b88c45197a0b041708aef94da0f4453447b79ed607e23b8cd2b188a32f43b882df1726316a3b8c0510ee22e34148805d1a5631141608cbd15de35ac5c98c5b00661edc16680ec97270fe4100820923b60fbc1f6825725a12d8e241896997d22b723b8cd2b0ee226bc6958c4505820ff465e82e318b62bbc6b587b7183a0d5453447b787f20fec1fe8a6923de4a923b8c3f917ae4a5c5e180ec8edf089411489688ebb1bc496a46bf8c3a1eda046c6bf1ac6023463b877d1b26095c2398bf28d7f02340788c76811b1afc04691871ac502363b78ba90eba176c046800d16c2000c676886e8edf04ec35fc6bf17521dbc92e8d628edf2fcc239877d1b251afe03b82150b2e080c2ce81170925023635f808d05d22fe46a1475d889a0032046c08d0d7f0b7c668408d811a0bac5f9408da30e02cc6d08d63011a2d8c67c408d972636e435f875d09a20d5401e85d91b660ec419087710ede1da43cb874d10061074046800c9727368461c82eb172533162ec8cc51f9d2e4e5f980b300962e4a6d0c2e91a851afe090811f0d7d2d8614e800c8ebb188c31086bf99f230046d045b18dde0e4c35f91108b5b0484264862109490b3605185b10b5a16ac3ae82cc8b63092c5b087470b621d6c166431b8baa0a8c43791d906352d865b0824aa60b34fc0818e26a32747ec0cb913103d2012c51247d58faa1f2a32ac6550b9d088611091928343068498252ef80864bba984c6a725ee1522983c1a30d5e0f2297bc41525ed4c160ce802aa397472c2025303841a1442980c2070a9546b60d191ac8d4f1a9c35585cea5ff176426086b506a23f3a8adc5d722b54bf605e846ca5f700540138154a5f318343078542a5ef183c2e752f58b2a1644056860b08c14bce2818d8e8e170a8438552f186aa17da270c4e12295456e262841d22b616442c98621093d02361aa808d0fb945de0ef9176a5df02d401552ed84ae3202217c5950b2610ba975d15b25d316442c98121094143e602f8430a1270a0c2df832684bf176c12f4ff5805e022239fc23921f1046e08e811b023e1cfa7f9c3fb0ce61ba254ac0bf15293df624780f9225a389e03a8e269eef) (ReplayFast.packedGroup 6 0x104c20a857b0a26252c4988095010210a47288e4e8457046c248895504560a5684a8cb48457046c2e585c70b82063e4688d8902371d541af855105ee15d435984bd0826105c3ae82c5045634043ef87d30716046c083848f052a11e468087e3101e1dd437884110826105c1c686691a36422c86386850bf2112c22686230c9e414440187bb24bd046e68087e3101e1dd43f582270826105c16286f10b1e1acc25e870902ca0e348608d1b10f608dc02e80310926431c845838d0b36101c8e7894701ca084c37486650d121a1408d86230ba2193c40187690dee063c190470992120204421438b85ee1d541af8413082e1d74162822b0e12484c1c5884309264844185930a871715d49098911082a123c485854f08aa396c2c0838a8e1334043ef87d30aea007c00b8077012a484c24784799222242c2a78901120e1f9c1c5d17b116a0f84440422b85ee15d43aa835f0826105c3ae82c508f220c4992886310ce08ac3848856845717ec1c5822a8e130bdc2ba875506be104c20b875d058a11e400f8017012a170424992110506005c2d0d0b3056d11e643188710de2123c434854f08aa16843f087b3070e329c23c885a852b219c68087df0f6a1f8c40786f110ce24244928165071a19a4860908b242621ec14a80310e1234d48d749478826105420b888d8dba358a43dc227199d21462e981450bc644223aec5230eab154417b85750b96007c2e384110b82005c20a857b0a26251c49483b70922122c4268095126a020422a8e5b1c8a11dc3ae8ee686bf154417b8413082e2524162891310e60d7c112848f126e0e340b28575129e16443aa87732436096418188e701e61c140c68191111a4c0c490475595ca1ca40c0887b1242214447f83d10ea921ee3f3888d10a304f447f47e78b020fac3f3435f90e6104c20b82c512260e340b28575129e2144111835f0e522964497435f90a24c4c2c887730e0a21ec1af8191062a47ec490486d8b0213ea0dfc3e1037d15462a8886d10c121ee4468851031a4c4c38245758aea2212436c5511c0223cc436931b091623da436c4911081154670085510b96171c2e0919f061e4c722a8c2f70de60e5c709866702ce08943aa87c70fc615441e883db079e21ec45c87e7804a005c35281970da213c40f68b5f01b91f1e1cb872b101e06041a986848eab089437983970822105c2028e150f121e2c09b880f0fce1a1431e84fb0aa315342c0857b2316223224dc5cb00520ca444091fb120d0bde17b88d305ee24144ac8877072e245c2e5865d0822105c3798e55044a0f6c44884051c2a1e2c09b87e709f615342be918b12ad0bde2e5865d212a1d54436832310c208943e387890f161cac3f3855111fe126c43f851311e60bdc47d449b8822105c2be84fb0a2604dc24d88fa8aa3462c2a890cf11fa4c7c43f486d8eaa1bbc84a93230b961974436887524121e243c5872b0fce39544478d09263e25544a88551231539560148411002e105c0d38e5502a648fa684c4bd0822105c80484fb0a2604dc4a5849b82ce126a436d1b3264a342440a878d10da0c3c98e8872a64b172c2e385c10826105c3338669076e0b1443151b3844a16c23aac6ef0b96171c2e088b110b623448d98754a6470f7c1f188b08f7318743dc53218606239a98fc57723092b9620984170cce19a45724e518826105c72985291ca1413e2088413082a413a98ec49110614c6e0408223073a437a989c0eb01d24c4a98cc5c70c354c5e209841712160b1449a51b38cce19a48d943218cd2431c1908684965f00c42e88b2e922f104c20b816702ca245a8a0d1410fc14c5621491aea62724dc90888e6a013250c2be888ea00711cc8214eb1a0123ac42399002a623082c374424d8bb609321b8c67306e11cfe179873ea31b01042628cc4894f164c2c884a6830f061c10e918c874319fc1d051d5846a00e405291d4a3c3478445846e78052005c37342cd80720b32987c8a70852228a986c5db049525369088492922f245c162894ca617217c90988d8a60700942e382d92265358e98184889a8715c4442492b9ac6350a48cc415082e24648d6892aa60b104c20b816502ce2b9648982c51291221620a841715c920d641a88849dcf104420984151dba3b4c2238ee6a54b15cc8c252118826105435e50298822105c80e9029098a40ba902c20503fa07a241fd20506220c2441f5205906e0c2c44d51f789923d0a8e7c413082a12228dac55d0aaa253a41ac855003e104400b8835012a46d23bfc77f0052007c20880170922238441a8885012a21540aa91b5810237ac8da8e49098e37b28dac4c3097e37926f5c411082e37ac73084cd1c8d23863ae88e0a32f00a42088017082a105c492892b0aaa115483b905b098e05647a751858332473a470c2310922425c89888e0a1e3106c87849538ad215544a950f18822104c8338e491277112c82948e1804a171c16d8301104b209441d8305107d209618791f68eff222410c8197040e00942e388c305b60c1418088e08ebb009400b849101b91af608184888433086447c4373921a0b1449d42198052005c8cb8219128a0f7c014801706e62504118815903d10dce2e582190cc225148e7893d0aa2412c37685510d32095c35e8f9d104a0d2c3c6886c8433172c1b9865f04320dfe35286d08433172c014832b0b96)) (q (ReplayFast.packedGroup 6 0x401465a83df122d100671784471c650ede0c68413076311242269024852b046c33991c5002e231414a885b02ce0894456818d00ee061439487b5071a123c460931511790e3600f801701290dce0c684110826405c7168f8905364c3a0efc66b071906f643581bd0aaa350c438418d83be06341b9830f10610dce0c685cb0b8e17048cf42a590ae0c2442f41df89220ec424784030802077c0c685cb0b8e1704209841710ae21a443982a7054a0e0c66f886308520dca1d8c18d10b60c1442f830304d2218c1bd886086e70b141db4295a1660af20efc867031b077c24883790b960634014832b02360a541b88413082e0b140ef822507320e4444e88ff04d21bd447988ff11f6235c24787b911ed077e0ef8399072222720efc18d06f2046c2e5802907620e141c881df06e61c220efc413082e077c24c82c511d9126608d8499121d077e08d81df0932241a0efc551044a484400f8017012a104420984150aea242c42180eb0852077c7218e4f08e6042a2bac11b0b9600a41b9c26906e5154608d8909093319cc8e243b189320c2c1d844998722235a24bc41108261cdc0fb4479889a3fda1d8c39110810dce195837083bf089408d87190e3a1f9491489130a2e243c2c981670e0a06440c58911254a22020c6c385031a077a17bc3730b4906361c8839906f20634420889d091e046c33991c511ee104c20b82c511f6089446b82f711fe1bd43dc88f286e71f7c3da89f685ef23dc2098417058a0bdc08d85970d4a3fca17bc8fb082e10548d6811b11fa146447c845512a6125c1b9418d87220e641bc82f7023619cc0c642f787220bda190c57f23250bde18588d6852b0e140efc39111d906368e2889c82b719cc1ba41558b4e494208dc18d02360bdc24c82f702b606340aa82950236172c20a841703be196c23c8583235a0c8449089230d2e1bc431f83b083bf056c0c682950236172c0148411082a105c32f847903be416482f84c90c8a3cfc93d86e71da640cc17688b083bf06340ad85cb0236197c23c81df08360d720efc415082e154483d84d11e9a077c77186cf05da41022a8c415098a131c7a881df1dd21b3c176904288f3104420a841720b641dc262907e86bb00a400f8025002e22ea0efc1df23790bde0ad818d0236172c2a8835d0cbe0bda1b9c415082e169c83b435d8822105420b85a720b6131483b42f7882a169c83f415b831a055414a811b0b96009400b8415082e0bdc2a8815b235a350c952865b124618fc1ae849101b5056e0ad931886bb10442d3847882b7055417b848b06ba169c0ad435d923e115448d415b892215440c6811b0052009420880170aea036c1b9835d0d96056c23c84c523ed0d76352835d0da115d61f588e08aa306340aa811b0a9a15542b581bd0efe221448f83eb111512662a691b5110a06f223cd06908e63bca115c669070e1a120dec1bd0ad208ac448445da0323af21b9c411082a105c83b906108e63baa1aec11b0b96197a110c6dd0da108668338ed908ea41720c6c2950de6046c20b841502aa24748d6893d11860864444818d0ab20f84068830f0442212c24889408433046c461845d128a055448e8373052a00942e3819707d644cc8fd821905b20c542a6857f1282462c3f18775061a0c3c452884b06060964134890d070e0d7222ec6b326310ec635b911f10450bd611686f1073a3eba115c54d230a254a0dec56d0ad625120aad31902aa350c17b415582aa11e417b8025002e069c24880db0916156408d8411082e0f5411581bd05ea21244928935019a106c24b8ed485eb156422a89010fb61cf48b081370b4e1542115c559032224cc399884a82ab11e417b811b02aa15544618491061e212a0aac47905ee0ec40aa811b0b9600a400b8415111215fc32f832b216623e4245893308aa401c83f833f1f69055614a847903220bdc209841702aa15fc2fc822b0fb620543328901103e057c2ba82c524c60bd43c4872b09160a54379811b0822104c8cb8869262e106c1128185127631f217ac2950236122c434822524ae0f3c3bf422b8e621de414a85910236101c2088413082a105c29084fd058a498c2449197083608ac82d906120a640744178869262e117424c83ad044a486c0b28689050a17a4031929d05ea09922fcc47903220bdc10685f90ccb0bdc2bf82950de611e420984170fb6205440f8575058a144493186650d0a18f41d490288aeb15d449445f98afe164407282950236104420984170a420b1493185f908360ea480e45f990ce242411286888aeb104420b841b0456418424b848b1269055623c82f7023600a400b81550b4e154422a8887091a20d22a8c411082a105c82d9077098e3d3a0dec3d5043e0a5437981910826105c1628915080a1e2c39d8783037a240409f886886e70a5408d8413082e0dca23cc2f711921244187884e871b125c27f43738cce19a41b9438b832214c21afced71dd613147794321882a105c2a588010a850a5614a82f78236149214ac491091624e408d894312620bdc952829512a10bde08d89431262214c0128411002e223c06d80cd0b4e432214ac5a70457104420a855508aa106c82d418f9c92394c2238e648237046c2e585c70b82063c08d822b10a60a5449c9211061623a214ac11b05ee0a544aa42f7823608ac429887505ee15d44a8801f002e) (q (ReplayFast.packedGroup 6 0xdec62d4405832208f411f82411ede0bcc7af43b7832208fc1208f1505e63c3a1b8c243047e0e8c1b840d981b20eda201c84507aa20ca1b0c36110f20f5445b436187a60f8444141f583ea14821aec519075d0c863ea881e832318dc1ae8191115608f4120830f107a2f0c367849111ca0c8443e80d10aca3a9c16f8e90864322ac187883d1786124447283610046172424788d508d60c848828ca70a9e238a1aec3611c361244472840306ba329a201d2a11c36124447280230b92158c2a788eb11c6123c235910483230d844558191076f08f41208373071b3a1c1718f6e86e70b7c1758e9e86c322ac1ed88d48323090c01185c906c221f45e18e1b1c12124424788db11ca237c23586f5045a441447181910d3a14c21b0c1a725410d7646a83218722217218bc4290f6a1f2424086d919950b3e28180c8852b1a34374425b964e0444868806700ca20aa0dec4f3217106360ff82070afe0fac0f4411b8cde17c204cc049012d020e14b8f6480ff152c2a286a30b1501ee0da8902805300a471b844b207100a622484471c7d00962eb841c803f112c80b4017831a172c2e384110b82005c209808300fe02648598225003e01dc0408819037a009445a883b02ca12444668cb50dea0d3c6674025837a01fc00b90b30822046c03d8413003e01dc40c85cb010600a419480250b8e0af434982df1f06125c0a982db23f64c620dec07f002e42cc2088413003e01dc40c8099010206344588841092223fc1748cb4803f0264041818d0236007c45888ed02ca0a5480283cf26460f4c1f088ff120a23c443f85190b520c8200fc01f002e42cc2e5808300520ca40c6811b004a10440de88b5218a244c28c84910b4e05641b9890d108637ac06e8693019e2fe20dec099044a172c04180290652063412d872b0f1248f414a83db03790a5604c822504b61ca43b98165003e01ec00b90b3031a36ec36991b906c1007e04c8083031a172c00f85c70b82005c04a8295092223fc4899305119a0f6c1128dbb04b61b4c394877306c209641829320854b2c0c930852e852b026403b8083031a1bd465a8cf1162a23b409e840307a2126a0ded1e107a2234c8fd88b8813302640de849110e506f6430808310c6172c0148329031a32d48dd83df07a2215443b91fb10c9026603f811b071a20c4943894d0a32169c43581bd21e101fe479818d0052007c0128017117643144978491061e211a03dc08300f601fc04c8295061a20ea14ac01f0b820a040c683030612236424888e70dea33c4152425b831a47a204cc31100ff01ec041889f00fe20dc450818d0236215c0b282230aa222a428b848b114e4c3c86e407f8922215c0b2818d200a22a203dc083031a1044209807f00f6026412d83b7202d096e0c684110892112c80f4099803e1704140830311420c2446e407b80fe007c04185c10502046c2098693013222844338909060601ec46e825b052a0aa47eb42958606237424789250106242412d882d08220a5416782a91fa50b3e041890904b6046c33f85cb0052105420b82a91fbe3f6431084c508aa436448c831706523f2214ac11b0cfe101c2088415082e3f6c7f08fe31faa115c22c85e30ba617f43fb849d0fd9026608d8693003e020c2e08281031a10442098417091e0c0c2488099059e215c45188a9113e226c35f88a70a2a229420d855d052a25fc225915c859f021442f825b10c50a5603b811b0826007c04185c10502104404c82370d2619fc2038417209e414482a90570c420a5c2f285d111462c842ff4099a2ea14ac2258fd08107046c2098417058a0a541d1809900fe01dc00b80e3031a104420984910106215c45388a1113a22a40b388190dea32841a7887a8107104c03f801701c601dc248841101060a6c40c4083831a23cc49790c506b901fe03f88570106219a04cc11b052a0e8c00b801f01320b3c08d82950746005c0718413082e0b140c68693114234ec1b183730a3224bc433923112510dce0148411002e105c0ac92b5038223e2167c11b052a0e8c00f801701320dcc2ba82cf10ad0dce08d82950746005c0718411003e02642098819082e0b1444e88fb09320a7468f88f6859f046c14a822508260e8c00b801f0132104407188190d2634c420b82c5031a0b3c1aa8cb503061ca439587c90f121014369849906e615d44538167199515d6208841302361a4c69883a3002e038c69d83631c0d1266908848f107d0dce49b88a309220c44424407f86e6211c03f88a086e702140408836859f1044209881906a234c214ac2950236104c20b82c5059e12640ad916924220dca041c0831061126610691cf0826105c1628373a2920634209837310ae20dc450930f0ae90dce0c684130622213441888490932211a167c2950bf2007c00b80990cca0d7408d815b22d203e48ca8a690ce60fec2e58029059e045c10186e907820caa167c413031a046c0ad9169232a0964534848f0ce6105c16283fb22020dcc34286e9059e11245c3468587823c7a332c017003e02640c68cad2202487c44c4499810a12622fcc29522d6104c2478417058a06342fc830d10ae4c3c2488f8b11520ba465045f9861a228214ac11b0ce6063401285c7002e0a548e282d90bf242cc15e811121c917e608d8673238a20922bac0811c5d15460c69004893310a47174403831a) (ReplayFast.packedGroup 6 0xc9e61183270026038c1d1928c842338941a9821104ae2f5219dcb9f00b508462cc859b00b6208419d87f11c4a0d4c69e81210c42103c00685d1000600dc1088cbb0472028c30587430e061cd45cf8b8a8c1716642ce860b0e7908467128353042203c469742119c4a0d4c6178210867708ec6708353182508462398d3880b7016c1088d290676341c1a883530f810cee02d85990b3a0cec62a825717a21d8468b80f108e6343219dc33b00b60844694859901ce02342cb83551bee305a19dc0e70d9e0232199c02105b5084602d823b19ba039c04682110dc64b0c12c83750eb20ccc3bf86cd0c5e039c046833989d21982199c05b0476337431786e304224b0c12c83750f5108ee11d8339066e0cec199878a8f83389462a478b98862084641433381ce02342cb85991c4a1a6c65184f710122f0211dc05b06660d0411d8d0716ee352a11dc3330476016c1a08d2901ce02343668c34863b13a42c1423b866604dc18a80e7011a08ec5cf833301ce023418e800d06822ed412882ad1966095c5ff878b01e235ba3c5c109178a11cc13d478581ce0c740464333862a0ccc3c5869a84770c7411d476f801e2ca239bc0e7011a165c2cc8dda86670ccc3b78e2518b10cce60d805b1ad2341a197c00f04fd016e197800d104238941a68333258606cc3eb805b01e235bc22381450f321c448c483790f0a1cdc5da433386661b8c1bc8695042209641ba90a086670cbc7128333068a09641bc80e7011a165c2cc84e90f822edc67047c18dc608441ba862f0f530ca400990b28cc713ac36d432f81ce02342cb8599065e198c3d48c83068e31640f08e308f530cbc331834b0686352c3c5c0e7101a0232197d2c3065e0de43bf80e7011a198c36684e90d360d241998c4f0c5e1982331c66319060d34602466386920d2c621432f86f21b8c108825906ea039c04685970b320cbc275878b06960d0c3318d4a8f170cbc073808d19060d1c6ee8c58865f0de4073808d0eb230a485e8c4f065e316239bc2ab0062022c04e87368f0b34a4621817b17691e0e3c1803f006a2dba3c1cc2100622e423bfc77f0f06305c1a18c1a8f070d241a78d068eff3154602834518b1054e02281528edf1dbc6a583371a0511be61d846e8ef3112c2238b908edf0cfc1a88ce0867b16642cd823b0fe20cf461947698bb20cfc955475d9aae30bc66047558c42188c6388c01189d1cf63b08d388e6f017402d45c982ce21ea19ecdad06aa31c211dc23b1886301419f8c12847708ec681833d1905039e2e4859d0b32039c23385970e6e1f046ab47378b9216742cc80e708ce0034001859708ee174c5f38493020e04445ce844d006a0aa430087fb0e1e022439ac05d00be016a2e4c47108ea00342cb859d182a2f6c24985c904ae317a2e4c11117220aa408380030baa00cc2e48cc123fe3df46a8805f2505172601982df0f1e33443a3873500b5039e30785bd0b8a17242e580e70fde35d439b859b0b3216742b1854f16862d6239dc00f17611cde2de85c90b8a172c30780e70c22332439b800d0b2e16648c38d57088e2d042ab8b448e6f15342cb8203041616645f38ca305c604dc0db81e714662842073c5970b3a11d407387c11775039e8c380e68e6b42dc63b47158ba2175464140e788e2003410a8611060216f42e285c90b961824660823908e2103400185970b36167421e84931aa204445c8844b05521c5417980e71ade17446b287f70fda1cce31086230e6335746008ce68e2b2bac2b18aec897312e4316869f0da11c2e1fc85970d4a4b32384c53717190fce1cb83f28cd71bb48df44ff8cd613fa373cf2901351b6609084c709451b4e28c81588c2f49a430140d9882a03640c845df84120804967407380e6177a2e6c5cd03cd0b6605f861705b11ade7d083411ef51a9e080802a8c0f293418780f913050be630e82f88c0b02c492045ab846a4afa21bc6070b561812190c5e900c60bcc21b87a903e1077e19081de802f005c90a4655802e195234ec01726111a2600b92ee8d0b005c35341a1802e068218cc017063119be00b90468cdb005c8cc4653802e194a332c0170cd9067e00b819e8bf3005c8f645d7802e48b22e7c01721e509d600b82748b9b005c54645cb802e45c22e3c0172219170e00b90fe83df005c0f74253802e094a0b7c01702dd170600b90ac8aeb005c852402b802e00aa2b3c0170b9d154673683551d5514c67418e9487e305741f8452b84124c42279c3cf149d127612b8cbc876f1754385425f8082097a144c3b70511126e020930c893300e459644978bb61c52240c4ed083d1166116876e88af1fa40c84417802e0bc40c8916c87030e0439a440587ce159a201c39d12d50ede14f8e0c86e30e143c243618de6432a011c4150322008c24780d9861620e2011cbc301b21724011846b220a0d840c8823f048222fc46384551fda0bcc7e6436186c20f4c1e888ae86c3090c1208bc322b222dc1ed88ee81b30dc4121824117864564011801506c220e420180d886c312441b04371861606421b0c3b706c20b8416f840486c3064412182411786456443c88cb0fd20d842e685c90b8621648eb88d106e222cc1c28cb4876f105412182411786456411e83611fca3dbc0138015115e0cf40a983b6882b0c140c84413a51617da203c3d1080d104601992c0880f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x373a046c0030c6a325a02bce99055e372202ac11d0352052a006c61105ae0b648ce400380aa000c006813b0b3a166c02b85e7088e09245f04003979a19fc02a80e7011a165c2cd851d097a13ac006869b0006174c01f82110839015660a805480c306d4177824e80ab027c03080550b3a2c1c2cc84551619027e3be8d5680c3015c64f8d51064e027c6b7873300aa039c04685970b361674291851d0cfe12f427584d518423574090800d0ba21934401813b0f762f6c2518061006e10a421588f50ded04ee09d805680c30294051875c80af015c03081ad18be06cc5e08ca3026e08e20d6c1b300ae01845e08b75035a01545e6867f0d2600346518c83089a1d54268902a80c3080c10581b301ce02340308ca31c2e1a6a030c203006608d40d9805501ce02342cc859d026e1d8411c8bdb1aae1034052806109aa3574090800d0e6a104a030c1b3026e018211cc0e71aee023210acca71515080e0d980e7011a085409b82031aee2e42101c1b304062da210ac1b319462da2101c4730efa2e720d9c05700aa039c04685970b32338c1018b751722176c020823916de08543c084e909aa2ed45d1812104761d3c3a687250fe606cc0a5423b8406039c0468ce31722015c5ba805516c2093210ac0e7011a13442638bb509be2e8a101c057035a085400687350006039c0468ce300aa165c2cd82390f061a6c11d82350baa17dc10187470e9e1d443dd851d081a039c04684bd09d213546b78d5d0e660484252874508be1c0a11dc05501ce02342cb859918be174c226823b097a13a426a881d190631c43cc87950eaa048439387f30c9e09740a5423b80aa039c04685970b36166428f85830cfe1a4c3598651190508e60738e5f0119086e25e8da2842b11a4073808d19c6015c5ce8d5718d6082e0068203889a176c02a8003054633b42fb41bd8e921bf46b241b384ba3f3a0d6c0e7011a165c2cd851d09d20b9202bc09f00ae0b9204fc5970b3606f428e405781ce023402b84e91952015e3c08251055a06cc0d6800d0ba6000c25e8265176a06b4128800d0ba60ab40d982851c4a00fc00184bd04ca106410a912d06f2039c046859b0b3a13545d18121013e1de45cb843f17f6015c00c8b9d23fa080c5be409f8c4204842e9803f0006099402a841d013e297c95387910f321eec39386d9219a086c7b541ad858e06b2101c40d046e02b46c941ad84ae2e4410a8055040616642ce811717b604243b089ad135211546ab406181ce31e4046405b8b7e197a02ac23900b6018400680550ba60cec0018251050a0a2c226881d0f261bf430b405580c2016c02a81ad042a44b4859801123fa003400180e7011a09ec0f180f1177606cc2ce85990ec2082c11d8d6f0e62355c66085d10c42103c171873e8677016c03082510b2e166c1d185228473018402a80f12166003c073808d0d9e2eac88583270c36182402d81ad036608dc0068b9f0516208434d820b04762ed45cb82391722188442843278812102c6a842c781ce1a1c046428b80c212f421280611042082c11d859b0b320a2c68187f122a10a2e03088210d3608ec26484d10e6109ee39b805484cb0a4c37142398b3616645c087f11745027e0018cc70289018602a80e7011a388c10580e7011a0cf404f8061190630142648bcd0cfe003438a823918ae317a11cc003028a111c108c7930dfa17f2030c06106aa1a6a030c0e7011a165c2cd8b57001a0a741058211001a027c621806122a205143c986fd088e000c57e912a813f0184105859b0b3a027c1328445193e06cc006869b04720a2c001871506aa357c10891510dc5027e105833d081e039c046859b0b3a320c3aa8c65096a301464f84c9024200345ba8715052e1cd4018809f0f22207462f84e70a59027e11b86f7013e000c11b90b70fda1bdc2c382c705e247f462542658416309c1aa8d8c8473082c5da835516dd08461058d6f06aa3082105c0550f0a016a02ac05501ce023427480551952016a0dec0e709d2023202ac055037a320c6a5834f0476340c621812901ce0234275927b19462ffa0dec1bd00aa31641aa8c1b01ce0234651917717a906f602a80e7011a0d441a98c051946397c5e0406181ce023424a84df1b4e0cf202ac23b01ce0234108805509be300468140558422016c11d80e7011a01546818cf3173e2e0400692c300c22dac6734061852e000c410823b0e7a304a02ac6df041601841e582650422039c04685990b3a00347128327067608e402a8761037a36743058bb48473389401b833b001a208413d8dad19b22ed46b79151081e048411c80a30e6a463c40e43278dbe082c03083cb042209ec12b8bfe84f7016c073808d0c5e0c9a030c2650422016c41082030416095c0f2800d1c4a000c13d8b9f04a20a143668b6917da01845ed873d8ba6131c371c44d198e2072366c21500b6080c5cf8257022e30bc3668b9d01ce02342398b6b17211b3671281b505da04244b7427b84ae0afc02d827b17fe182c5cf8bb48c1706d401b80a51b5a0484207805b0e6a182c1568cb3046e0bb4957460ba22a11cc6b74265904234f460d840f0242182c12b8bd5185e34e4052805b1042306c1088d4b173e2e2c018862f001a4b0c0018735052e08dc132870305e21d5c8fa8357065200848fe460b8422352c317805b01ce023436f820b0796) (ReplayFast.packedGroup 6 0x3b14761843f0a26107a1dbc0230c36172c92e870b16aa3b0a165c5e50c021d4c3fb8dc9216e07c47628b510bd61c9a04cc3070c220bac174808907fa008c766829d01323df4762861b054e0b2c22584470b763722165cecf0baa35943fd87fd0f2e1d443438e7121763b0c020841d049a0edc26290991d660b2c764409985d20bac766829d01120c1c30883fd00461dfc35982a71d9e026413685cb04a609ec19e86d121323b2439b918d1d851cde92e84f5211a1cdc738409981120bac17483fd004602646e4878108963b1406485ef07ea30e42e54781853a1de2153c33b0d820a9a3bfcae1060d1df62268dc881330a7417582e900d2113c04c8ec51d86111c3bcc30f13051cde2648cc48b7749747614373853a0a6c71f420b8cca082a183c2df05d2022458b8373232a461c7f4864b1fda11c491c8fee85330d9431740b78516186a027c04f1815022605b85bb011247fc8c38737060e041c14c82e11eea37d42e982a9089a00d452682b7091e389c8558f72853302dc2dd808923fe461c39b8307020e3e7c6fd8f6f0eae174c1548035178a3d7c2478e27028742ac7cb40b7811204441834089860e16ec398838d23fa004405b842105320bb46e18e8905521134526848f056e389c0448e8a816f16ec14c82ed02860e348fe8c45016e02ec08a813b00221084744861105ae0064247824f0ef22eac2208e8b088e4b1a3bcc61105ae47f401080190046382414585cb06ca19e40ba42998b760e348fe801105311d76285843e871b0e3417082ed1d010c1e4cf85bb060e47fc8c387370e861d5c1708f75089a37d23abcf9f089a37ea3a1cbe9175d0c1e2dd8731060e1d0c17082ed1d02370c8fe844d00221d562108e888e8716ec7438dfb05c611347b78f95183a47f2183c5bb060e16ec74382e30e6a3dba39bcf9505c23dc2398cf9f05da3a4a183c2e105da1cd4740405d80ba179415480350ba60c1a044c05f006a174c6b287fb0e1e0c3c04445bb85be0ba439b91ff1fe2461c7f487310222386422685d5053a16ec0838a4d091e0adc71390ab1fd51cc639b82df05d247fc8c38ff11fd2267c223844d1fd6386403587308e6f1cdc17482eb06e647f400884211d86184416b80bb00420b647638ecd053a123c12787431b9211345268755056e178c7138ec48e870ba41b982eb23fa02ec30882d7049e123c00884211d8602dc01082d91d8e0a745e98143022a1d0c158813b1d3217943aa84471d8a142c2f347558082175430087fb0ffa1e5c3a8841d049a11c425e8ecb02b249dc738874586aa3b3a39bc2e905d60dcc8fe801108423b0c766899f089a2fa46e443078ea618041838c9c8e4f0a2c5d546e986c64a120a1c72723fe1c9c0a191fd00221ba414cce8705b210847e241438e4e47fc37482eb02861c9c8fe801108423b0c6e482bd1d9a113452641438e4e47fc39386e905d6184416b91fd0176004416c8ec70e6e0a640a18ecd0baa1d0c15a8745091e389c7628d650ff61ff43cb87510842093c7618041083a0edc23884bd1d9e49dc76547458dd21cdc39391fd002202dc7668743056a02ec5e98115084204ec76184471d8a17bc68e4743889e2934762844708423b0a39bc7370e7f0af41ca473d9f2e142406447378e4e1cd65f491fc8e670d347d047278e4e0af439a87330dd23dbc17181111d0d1cd639382bd0e661ba47b782e31d0e010c393911b05691cce37483730e4e0af415a806902221cc694483728e4f1ba43938f6f0dd20b8c74383951f3e29348c38f95089a3062393c6e905be0dcc1ca8ff1149a461c7f4844d0222386238ac21705051c0e20480dc8dd30ffc0a146e38d4a1b7e33281a8854f085c2b3414382860ba417082ed1eda47fc742429982860a641538f9e82873e1c16f82eb1fce47fc759413f8dbe04fc4b1814312b504fe09f814112e11b7e4b389ab027a25d2366c9d1139a27544eb86bf13b51ade2e085108d5b1a142a1469b825a05d2343c5d9007a2dc231cc30b137118d64f6838515ed18ce7a683551f6518be13d83288a7f14fc295462b95a22ad45608a7b0d7e2a722a4c6850a910f0e2df806900ce006c1d283fb24560b9412483c30655185e86a919d0fe1182e3418ae7054e201437e84368bfb1e841e345cfa42e112c84545cd845e09922e3c92b0d6e3bf2231c4630d564c04244456182820e4437a83dd0ac10bf620b82fc8b3f01c4036813a8b3b17442688d86859704d431c82ca8b3711341518da28b3300dc0db90cc8b2f13443ec9117004916367c28d3e8b0f161c2c68f5509963d022c6c4bf09823d1a2c3d29f1eb114b6089825c836704ec33681b28793068c1e583c9213a46a48d64073a14629541c383228007000c03944df80064b3225ac0030b99096e001825a852b000c14a44a5800648d2234c00325a9117e0018810888b000c2cf442d80061e92215c00317ad10a60018afa865b000c196442580064b9a209c003085910260019244867b000c31a433b800618aa193c0031bfd0b960018ff2858f000c2c6428b8006295a13dc0030c650996001920684bb000c2e7412f800604ba127c00315c5092600190e88477000c41542398006205a10bc003227d084600188268417000c2e3420380061ab20d9c003217d06b600187aa8353000c374413b8006085a073c3790b6d027e72d8e4508ee)) (q (ReplayFast.packedGroup 6 0x3faa2ddc1d90462148c7b085248b3b32e45e28d448b2f2f2c0a5452d8b82178223cc0350ba642aa0fbc1f70a5a11e470e452d888e112471045298c361a7c2b34437861e25921e4c6650d290e3606880cf12e50dfe7598ecd1d9e3b0c76484c50c1500a6014873720610dce6e38ebe861b11a4216861a860f07ec5bc429985c20bb474b8ea91b8a0174750421b853244ea0dfcfc705c63a620c6ce1905c6372205fc0bf05c20bb474e416f84b2014413d836b028711a42b3405780ae05ec73840bf9d660b8c7f3407f80fe1612059c25900a204ec0b7832681330c343bc4089803619ba000c001013202248c380b32382335418189b30926037406f82ff225a003c02582b71e3e086c0c6881917561102059c001011202cc3248bae816700048c38099011219240598dfb1f2a3e7c3ab80350ba60aa405f80dd01be012c0a181be84bb081c0ff81e8828702641548001230e3e542e98089006a02fc06f81a70c9203740258efd07fa008c3088f1f0ea6065c7d085bb09a200942cb84930f223dec23e86f9078210cc39e81a8817f041c7be8142816700040449187013202cc06f80bf103217bc713810304b902fe0008089013202cc06f864901ba012c05f81bf962e0c0410381ff247207a205fc00101be008c78f8197049e4b1c14585ed0b9502ce324918707fa008c07c91950922478c0898f7d091e02fc78f8753103206fc05992c6837f0ff4011827505161a942f686d1002e0f242a6827b09e62c3450f81bf161d0ba636e869484eb0f8c1f08a30839b07640e6813a84bb008c18080171e3e065c127423b851643bc2c140bf82260972059c0f907fa035c0cb91fb04ca09d42cf85c10d350126059823b2349000604c808907fa008c1c686110002041c7be83030ea61cc40248e8b1d2a174405f8dc30552112c855802d006a1d5205fc0990112000418180491d0e02fc04c80491d0e400404c8001071a184430d86b301123df40248e8b0e624974744844700460ff418187531d2a3a1c68c8e6b06a6194433f83ae80930264398802301120ff41c6861100020c0c3a98f7d020e0bb47cb8fa10ba20124210925d005a37ec154844b2155012604c800105da123c183838c800301241768099071a184474980011b860ba42268e890842186c240841f0022139c1bf8db285d3022404c838d00920bb4000861105d23a24210861b002236cc1b982b7043644b21b9c61100461a9420f83fd054e3842174c09900920bb474980011b860ba402e8e7e85d3026402482ed1d26174c0118089071a00046e182a90c220ff43a98e9506e63a2c1748d6486e749b40648e271d1a13f424582cf1d1e1884262881d0f221e4c3dd86fd0db2127c21b8e6b0a5219fc94d8e9085d31fec1748797067a20742628e8e85d300d43fb87fb0df21e5c933881d0b3a13f425e84c51cd644f47474001813201241768e93071a184404483fd0002497474484471d1601ac77c836f0a120ba405b8ff885d339ac749802325b23a141a287531d2a3ddc6614001813201241768e93071a184404482f124ba3a242e98001238239fc4e285e525b618043fb90b703e23a2c5a884930e16186a000c09900920bb4749925d1d12174c1c6861101120ff401182e91d160c346b287f70ff61be43cb87531d2a0dcc23e80010b3a4484735437381320124176802301120ff41c6861105d21d4c74a8e9324ba3a242e98e8b061a35943fd8797224248e473592e102890ba604c804905da113c05fc2b12001012604480bf238202641c6861107fa3e7c02482e91bf6112c7cb861b225a3fe435284df00dd0ba602480991f3e49747ca84470a5a3e5a024c099017e02248e08e87071a0dcc7ca912d0842012415b821a817f02fc04c8f9f0c0e3e5c225844705d237ea303c099071a022417d861107fa008c2f780c90c36005c302c253187114b604c838d24da3e642398e86817f02641c6808905f63a1c30883fd00463e7c05f8dfb05520424017861b0ea63e842e890ab1f2e17bc1fa80c91872005a05fc099017e0ba692e8f94817f02641c6808905f63a1c30882e906e6122405f8a95019e034423b89731f3a15dc90c870d1f3626da1b9c419060f42747e242e9883249b47e2425d809614b4302859e847702cc11d81d100e2097210dc30d0c0d026618380990112461c10d830301be302c025912d040e470418185bb0925086e011808907fa0c1c30880990ea60bec17480b3175e0dcc10d90390baa40ec393802920623df42f78d1d059e037c11d8b01034e3cc4264812125c51c9e0598baf1c6e00cc2ea8727020e3df485590308e4f02cc5d78e370066037c60581a700961c9c7984753854e186a393c5d506aa1a1c3a787490e4a1bf48668d65206a0b3c818421b860e022417d82e9013202cc5d7837307fa008c10d80290e6e3df42f787270676005a39bd03f089a38e2393c0290bb6037c60581a700961cdc226904d1e721c9c81f47378052176c6f18e411c721c9e268835506fa0b3c0908b0084370ba4183809901662ebc1b98f1f011218441fe80230c360a9c14586a50da217b42b3827b049e47ec0d180df01c2124402585851256086a2ddc23115e50ede18789b6859740541aa8f2081330ba417580991d320a1c044912d01fe081c8e083070c224b6c18182f11d9a175412782cb09260edc6e4844b089a) (ReplayFast.packedGroup 6 0x82c1d447d7a41602240008257056e0af412c805107ee1b1c07d87148fab141487747c1857a360c15d47ab813210240d246a9845e079a2dec089056e4a1440c82eb06e1154612c80510d8e33ac17040fb81f6000225ac08910320b7c8ff81f686d70dac1b282ba81f71b1c07d42e1842e0c9a0c8c6cf0f1503ee12c805106d206a204bc2d503fe025a04cc113021a04ea04bd17d0b7a0c9a044c00101f6026417082ff232a022404b80430322011418081ff040e2c5c25a83f683230644363821081330b8407d919501320b8458b82ff1c4e03ec2a89115220219be0fb82e306e1154617082ff162e389c2a891870c871aa417582e3053205d42258df483230bc40c883fd0b131864363852f8c2606a2036c3fd05fe0c0403687d2877301b41404089803202221b8c7ab1b9a1134770436d8b16162426a91ac85c3000457086c70c2203ec1708db300321f02170c0fb00022b84363825105e2064430883fd0352184c36f83af0fb21b2c05d83b907d61b7c178819107fa06a4309912501f60ebc128837105c2037c3ea89870916026404d836d225a03fc39b866f21763e0a1b6d0a90fa61dbc7c142e18dbe03ec12883fd0352041c07c83031efa1fa410b836d001e482c3b784210cde0b848468a650c8614ba1b8c001079e1f5c4e38a5506460c0c12c83708fd30bc40c883fd035244b430985ed05011f9e33e85228fb3269c10885b68faf0c3c4c046df85e206441fe86de8f830bc40c883fd0f824b6a3eac001079e0c3c4c4896d23ae25721b6d143022a0db409d47d3842e0a023e0c1a9042e184c14047ab9da23b642258dca87ff438c7b841759d160b8c7b940fb82ea0bfc134826d0f56423c4d783ff060203ec178819100020fbc3298baf224a43923d5c3ff02ea0bfc134826d060200041f783ed0c321b3c3c0878b215d1ea626685868f43161c268914c8f1707fc1038c068d5339a416f82991aa6370a25ad23903cd0ffe0ba82ff04da0c0410382f103220ff41ff92d704f6172a1ffc17505fe0ffc180806d01f607fc1039195162e0bc40c883fd000212d41fb43ff82ea0bfc134826d0602081c178819107fa0ffc859826b002618bc1e643ff82ea0bfc13482bd07521a441a6c2030c3509ae30681bf8d52159a0bac2f103221e8430883fd00021b1c0d4861302ea06fc96d909f04da09ac00b8c391b66004404a8115069906fe00087a10d961b3c36380bb02ea0b44044861105e206441fe81a90cca49741ff81bf06061b9a0dfc61105e206441fe81a90cca184c13682fb0b9630e43c581be8113003c04447a5987219e42b344b5a5120254009923909691e8600083ef05a6186a3c1c75f09f6141429141758f0600040ba8ae08f2b1134225905120ae130482941758c220bc40c883fd0d8e06a4332861321660ea4007801100260aec6d9826d05f6005c0ba8c390f1716a42914785877e0fba297c1c10a5e42ac29c478380020adc15e8269075209b41fe86110f020fbc1df805c8f030bc40c883fd04151dfe2d485a70a2606fa286c5210b52143409d477d867a13ea3bcca33194d1d5e76d86831db11d5619e812f22711cf639e84cd099e408239ed01d09a240ba39bc4df088119ee33d8f451bde11247a4467b8cf611342238de68cf737942258f3c8cef0fb41fb862f25ad184e33d86770acd0ef630981a882eb0bc40c883fd05a60ef42b3813b187205d2337c66f05d64af2337cf891f22111c7c546518086302a305c60d00b9154658b8e270aa1181e363805c8aa3206416f81f6886f3fe417f43ff85e2064415883a905fe19ec33b837f8c22159a1a6c3fd05f602ec6d9813b05db00840ba42e19d820bac7c942999eea0b8c749428d8282060a10dc2df05d615420dfc13b0a4210ac0ba812f09f50636286852281770ef405d8db2817f1b1c0d440b78752017634881a880af478c30d40018002094402b8001216600448fe80470e6e03c414280b70ca20634305844d00ba06fc4cf8107091e11e433740b780ae0004859801123fa011c39b80f105c20bb46e28ea11d52113414c82ad07fe02fa02bc21b000242cc0238011001e0a3407882bb04da015c014844101922c5c2848611016e36ca02bc737000242cc008804704360aec136873d04d2096401691db051a03c4142834d162e02fc328860b031a389c2e98607086e42ac33f810900ae20a21a6c737000242cc008804704360aec136873d04d2476c14683fd01e20a1401186111b66159c354834d035230e433280c9086e403c8098e2b201a042423c434d8c3e0ff47388eb306760cf41bf834d1d9d0dce766877d1d850a3600090b3008e086c17682e10e6e0aec1468373162e389c734437381e242cc0238373057609a4136801107fa008c3088db30ace1aa40d4866522491cf6011919501f207ec6d9824f002d0a3610d80012166011c15d826904da004c00891db05da0ff439b80f100464b1c30c82a70ca6094c2e5862f0da230e4064873d051a10dc05f428d87fa0cf417d8db3049e0eac89284891cde3b04146849306a615ec584473da32a07ec89d8db28437000415683fd2166004c17f912d0c223fe4103861b04360a2a39bc25700011cc686985228e4f38ac8068449201d1b6677b85228d3711a430d45758aea175c060466f9c4e181a328cec305c63fa2305cecd05c63fc2303cec505c6))) (q (q (ReplayFast.packedGroup 6 0x36ca22bd243092220ac14280010612115c042861907fa0c0c3a983c8810b209404286f514ed20ae000849100ae0c24412828514a61bbc04248298fae1df440648279756209a042ca7714d62734537808519e1209e117919501f20c0c96e8de904ca36ca412c3990706274240bc817194d208e54583d1154920861f28a0285ef27344ef89d713ba1bd411682f68fb31f644ef481f952e060240bc56313c5205654583dd142120464f183d713a520368948ad890131bcc3778ada900b31b44df480393c60f944df4531841214ac0cb8530862f059c18b47d9845a1bd44ed89cd0fb227523f8cab507ca28223f7c61b08421a8c0088bf28fb31ee44eb4317830a0c5c39447d787be0f7450a44e389c60dda3e7c39913a91eae3d587cf1f3e0a7c71f47cf85420aac6fd47aba0263e1c1518e2a8f1732d456b477d951e433c501475d8dde382a39ac13706310e6e1cd838315351c2630985f08d730e6c1cc89e08d63270c1c28a388aa7014410b421595162a24501855304291aa665a8ab08cef1bbc35c91cd2411098608982610f5519d601181eb03da0114336466f83421512321cf9d1c7a0a8c82445c387b60f8c51343cb87a60f8450e43c78e1249d20cdc3cb033618bc1e3453986ce046a296c1a125f912ae19487ce8883039c1d7921e884b0cec32d44158c320c9c21283c50acd0ffe01f8e6a879b0e3c1cd8322878b19e42f840878066021a1a6c61503510c16001875d02750bae1d786d885c70fec0b9867d02760b7e1e281a884d7271c1c989ca843709c4101c61904a614ba0e5c6c70c1a186a0e0c4690ea506fe3b08574831b096402882831eba1c520bad2950751053619d877c824f142c24440fb84d60f3207ac0b5091102de29c8b0308920702059c17b029902261fc81a9040606fa039c5231dee4492000c08900020e542968001011201cc2279163241e47f40ba8a4c800302dc0398743000102665f480dc8003026405b80d900e6022400086c724ba190c0c68735016605d44cf40c18ede0dba059c06b064d026605b8089133e01cc05b864301121cd40ba80c1134a01cc0358001011202dc92e818d0882122c0598098818301cc05b80890e6a2eac04480b700e649740e581750836492428a8304816f01cc08880b700e6024400080c10d961b3c36384910842148c07a80fb024e0636622821a824f12440488421021e06a40c68783024e054a07dc5250d9e1b2c11e82af23b613ec3c18503095617c42e540f5892201cc08780010d8e1b3c365808907d626bc8e8821b035206340e38782818302dc03980890002030407d91fd0176311407a8491031b06a408a818d0275030600083f7045e123c32180b700e602440478001021e124421085231786086c2fc85c3027603040c6876121de0fba05bc0730222022403980910c860d3434880b705be000430c8c4507fd0b7e00086c7084206a410dc21b05be0b8c19a421b98920bac5e340b7869a1a44039808900020fbc10d8111016d086e1fc80fb035102de20a849100e6190c000834d07de0fe41fb822f091e19d40ba866f032e1a4434983a306f2024403b810f016e099487783bb0ec215d40d6816d04362c2c9188b0e8ceb023c220417580e649740ba434d8c8601cc047808900020ad42a886cb011201cc0478643056a15443468001069a0fba337c08913c9190e4d780728b7b17e40f34551a2e61a54339828281f7185407d4191825a18ba0bac1910396111c0ba453188d21ac210dcf19043614c41718d9682eb05d416f82eb1d4514b60888072896b0cec3304305861e0c144d040b392c2470c000407380e60224059839487ff03ec0d442ed80320bb21dfc5090a450dae26f84430cea172a16bc00f0b41072e1ff82df05d63a8207dc3bf05ad02ce03980d90112000405980fb01e2476c24e90b3001e00448fe81cb0d8e267c337832789be172c61c844285330cf489c41cb8112000407d90b3002247f4009800f23b6127407880b300e603641f7899f0cde2eac30d826b088617142fe83290cfa11a207dc0b300e6022400082b7057a0964028899f03961b1c07d8217252616f20e5c08900e6267c15e82b70166036400083ef17561fbc570826b0dd217f20c8c29905be0bac75440b38112000412b82b7057a096402880b30d8e03ec3eb821703ae072c19340b384ae0adc12c8051011201cc00083f703ae072c4cf9187096a389c064928502e6121c09d4099861e268a039c0730112000404c81fb04262d2c07a91fd016606443c582512166186c18680130c1a0b1c1e683ee858f0dac31740b3800201cc2478099042607ec65682c7088202245a580f523fa02cc3218a4c816702240008073013207ec1098cad058e1244117848f056e0af471380b305063d7417040b387460da42918df30a4a144426d86a8813301cc24780010186035412b80d703960774059918701da02640448457149a14b425a40b3800201cc0e580d70112095c06a822f056e08fc12c8051021a026405992950aa22eaa039c6770922022400083cf07ee0fb422b8a510d8e186414582510cca184c1d387d900e632d2220c7371eba1102109c2010426045a3f7cae10c8519de3eb81fb000202243f7823d23b612748598011002647f41fb83ed0cee1864309828a8fdf0adc15e825900a208fc00083f70d8e186407d82170fdb) (ReplayFast.packedGroup 6 0x1c414140e181c62ac2038c07d00e203e407b85cd001e1084158848f1c4e124412c805106f20004014869101c208bc41440f9800200742488a471386089c2478a3f00fa0964028823f06f21bd465091d30fbe1d943da8107146a03e48f1810d075a09dc101410d8d221b7c14586970d4628ec1c58a4481f30074000807d04b2123c51f8491148e270c1bc8ca123a61f7c3b287b5020e28d407c8a4b219e0f5c4ff8a3b045e09941b38826820f0f3c17c91df13ee0afc2298a4505ba28ec1eb83d5149644144ff40e3956a4b2468940d787f6080a047c821151d01f6047807d01ae038c15b823d07f6186412b82032166184c65685bf00260a2c90e40e784ae476c0fd92d281c700740008491148e28dc1bc83af196a19cc1e8828b1475035e03e83790002038c08383a30922039c089819101ae1f5c65a410781c60de400e80011386292c4ff8a370922101452340e380fa023c1bc800101560e8c15b8491021a044c06b8cb5079e038a06bcad903062a2a055c01d0002270c5258a3709224464523407d8752000403e808f0606035c1d282b7047a1244078848f06f2095c30c821321661994105800f0516046c21f85030a2a05b40ae4091820e1bd48e98cb50fc61f7c0558a2d0e56203c3da83d5140a282c0488a00820f201465a40d780fa023c1d282b70752035c071c25723b60c1a06bd1db093a181a03ec08f020e000400e83790606123c248807d056e0ea412b861b0426182a055c7df0f6a1f8c407872b154e2a445368a9f154202462e791ae80fb28d44498897138628e45258a47147e28f40b286ed0b1e089c67f80f30d7e158c8a3887b0fbe1f8452192d100f201f43da87050f6611244fb91df03120474522845301561bdc3898091034e062c8d586af14750246069847a811f045403b830306f2000407183fb091e1244088810f030a035c1d1808f034202444658ad715622af454582250de6437c7058acd142205cc2fc813a8123024404783fb00ee00040d2920d02be04ec03b920d02be45ec1e786190046184c0cf84e2834b233c191878b0dea382c1e78b150e6a284a0d0c3fb10b21f6417b81730d46105206bc01d0002225406b418587f601dc1bc801d000206141d1810d02261bcc0d088cb15162b6470583df1422100c2fc815f0275068608986f3021a02440478077241a2c540af8137027617340118319033e06840c88aa90ef106161fd8379146a270c5258a3f148e1bb4079861d228e33fc1138563162a057c0b387df0bea04ec52187b5084e27dc52284a9033246da0c1c225024b0f7c2d8411386462b6c1ef878a821b273c4f189df07be205a071c0e30751039e4ef8803102d038e000837900ee0c0c071849101ce19fc0878111091e497408686190226199414591d10d2604941f689c1030614542f386cd0be22a5c2e58253030a1b44394872b0a9a13543b987e30c76459c18a8a9921ce2b320c1c61900020de403b81130cca0a2c1f686930606474407380910a3a05740c185f10b96082c12984b10412083c36885750a2214cc2c241838a3a140c0b6841b058105b60ab869300ba0c34351858719120bda0aecac7154632d2092c091011e0acc00e8001020e19b496981250b02053c26d815d037d049609b81a700ee0de428e86db024a06b4258812b249e0b042e585111026177421382f703061cb43d384510bfe1fec3fe87170ea2126c19a8c4900764aca089c8b310b24384465410d81c600041bc807701ce0acc5d58e6716a204343498691032205b428a86cd152e044a0b6c51d02ae0a94875832902da14420c8c77d1515044e31586cd228e2034805410d8002038c5e18bab16a20de403b80e70122023c159866d0d26043428a92730c561b341f785cd152e0fe40c8914708560a94545410d8d222f0c048808f0a3a04342de86750db604942e6410d84760fbc18c8663024a04ac28840e793aa2a4c8708ab081c701dc1bc801d0002270c51c816509224014523408585be3c7a00ec1a5021a044c175823f003a038c04283fb050a440430c82030c26039c90f821704f20a2c1b386a3078609820d2c01d195a123c1758e27047e12440d280e3010a0fec00086190406184c186821704ee09e414586a30d8e4b1429c8239226a00a41718309145a28ac22a854f0bf641f200ec49100390c261848a7485c70c24538401d891e069404280e305c60a14713801d0c32184c1458523075e34aa171c285010a038c00e80d787f6080c30c8613089e17c206ac0d501ae00aa071c7cf034a0b8c1428bab0882015c19780e28f9f0b8c2cfcd3b050a0942171c49105d60a1490781a5021e04540428bab234646548f182db05c6148a175c285034a1244175808487770eec20942398f9e28a435441a5810a20ac33983fb04720a140008251091e0b94216828b0d8e1b0434f86a300460ba410581a51a76389c616836704ee09e441690bb0b3e14e61178538905b45fc1848f8314dd167e8bf8309143200a4537453980460f0c08690968787045c09d80d70cd906961fd920f25760454088810f078619d40d283050a7204ea070c0f70032003c733859f022e0384298c1990a6117361fb85cd07dd20ae042869b8ce60fec34d4457950a0a9455642118a6a160a042c45709220a141d6882b000220941848085232a0c0c1088251243d084690782110d4a)) (q (ReplayFast.packedGroup 6 0xeac1eb44e3a0063b3a260c517075d0eb60088c8a83eb07d41d644b19f2a3ff419f903a892306d47784485892e17642ea906a83bf15540ef4413890a104c24844a9867a44f224ece3d206e1134824448fa102123a248cfa71f59123e83184c120d512167e192e51f5111fe8449067098a420a23cce631c8e130472644678a9e2c6222ec47508ee40ca229d0671de211cc83e4415833215121bbd027082a0dda228c6dd01c511062ae8555164510560f69131187d104e26584bf1f7d101e73884731e69100e36e86e501c510060e88702866734c483a9057089641aa196c61507820ccc19643ff8d0a152a1c9c3fd07290e1e1c3839306f62cc21dbc3b715590ec64cc80cd14210e1e191838715e90226000906e80e704a4209406f80de01cc00e80d90762122c15d80890ca6046c18c80f881130aec1d8806f01121a5433980f881132eac00e80d90d1a022421b839487630aec089806e85d7145c21f406f80e60074175801f09160aec1ca81b3086e01bc3858baa85d70aec6ef82ea84eb09d43f8401f803e0ec4200438d871a262a1e7c50508bd0b4e0848e4882b7000402b407385760004039801d01b20e540d983fd05fe10dc10682d30dc6056c1328ddf079d0f5e242813a87a3059433543cf94723c744e18a4722ae292a1e6c515029a479a039c073079903d605780f4879b0aec6ef8001003a1b641e6434d990e0d341cf401fa03e007c71643cd9e3a45ba1e5c39d12bd0f0e19d86c109be06821dec3e307a626d21cdc6570acd0e6620480da85ab38d41aa8de081f30b5407c438f87364ae2127d14f049e44ba1c5c0d1019e25d218cce2706310e1651c8a37080e28ea1c1ca5b09110dd600e84928123024409d432f8c260dd218ccef7087a17842f58374862b0344067896c86271b2c30d430987c60f4c4fc42d5871e0e641c189e685970b2c7c34107820e0caa135c2d5071e09aa183c4e90b150c0e35282da85f72ccc58942f989e6171a17bc2f71dae06e473942f7837606d47a141db8d8209e20e7c1db039e04ea096c02303ba4bea083c12d020d06ce896839482bb08fc1b381b2815702ac2c384cf02b90bae0008a3c85c71b9434a42bfa032117415f84711d710b7e000829d214d0b761de8466812314fc04842d5939e0e6451b426b8722270a089c3cd022609aa166c2e50fa50afe80c8eb484bf010412f428d8aca28c213ec4831ae22d4213cc3fb0a5d09ce9838a9484df2c5c89786bc84cb2094358426180760ffa12fc039007a39ca11cc19f0acd08be00e809a845708ac1178fa908ea3a22117c47108e63a42115ce8d1f4a11dc7da421b8d1e11a432a4217888e11e2024c2d5009101861a78060802f18dc00b421585ce0b32107c20f140d084e1ed87d6841f0f6c1e5420b8c1e1fba101c6190f0107ee1cb828c812f0bec04b4055806e01520e0c6f3045506fe000924a835f000418941ad808248820d2c00104bd068630c801d01b2159a0cfc2590aa5064620691d483170fac8c9407b807a01ea0c2ca410622264a0b6c34f06a23cba0afc6b9256d03e607c8d7c82bb130c3d49064826309dc896412f825e27bc1bd89f4825f0e141c88af8821f27a41bd839113e5041e098813a81f30dec1c889c881e7087c079409f88ea027a079c6ef2395039e3778c0d222102ae8a687a122be161a048c12f088901c637691410b4500760798001003a015e8a28c0e803b015c0388091003a123c0d783fb0c32080c30980f705763bdc2f385f0803b02441fd80f300ae01c400e8001112a270c524848f092228fc51e8a47196a474c3f187df0f9a1d943da82030a02290c77b825904ee041c51a409181e6015c03880f9035e124404883fd060609b40a18522812303cc02b80f9092201c4000801d0156043c942852304b2014424781af0c320a9c0a185ed04e6085c145842d0d4606340ae82bd01ce03c404888150e4d057684981150222462433a8f790122205410a41438c0a172a087c10f01f303cc038801d0002270c5248a39044a0594334848f092202ac07c8a3f148e401412c8c911a02112c18187df234e28d2079c001003a01c402b811d138608942488143147a291c51a848f0dea474c51f87df01e618743dc87b508fe290c4fb84531eee2914882865913fe29042b08a36823b06bc08e807c82870c0c3bb811d84b2014430c82a70791043e038807c81f3270c5248a47218628e2055ca3d13aa03e4558405780ae02aa07ccab316222a4a055c0ab021e124411f8071175603e40b7873081f301c40878bab01f209f2089c39d1779043e038807d0156007400089c3149629241128125146d038608a810f027502ae05580e104b2014411f8071175603e413786730382154207cc28300d21f02070c071015601f690182b480e30384038807d01f204361d480f784b2014411f821a81c71e940d440e180e201f407c80e104da478c3c040e18002124403e80f900e20e8c158848f1c4e038453b8ab1157a2a6435f8acd04b201443388ab10516181c28a8823083e00a2070c001092201f407c8071091e0964028823f0c321994105805d085a0a2c30382730d460bdc113807d01f20ac412c805106f2000465a91d3140e1f8c29c872b02be47ac902407180ae03e4038807d04e20da412c8051047e399c0a14071875200041bc849101f203841d1807d1756) (q (ReplayFast.packedGroup 6 0xbac2f78377075101ce958836f075a014c2bf81670b521b440e38db302760414039805d03020adc0fa410581b2041430c85890dbe0ea20c0cb170e29059e1fd80511a4a0ea412c851925620dbc15b40e183ba18bc20084f10dc24a62029c3f908020b0a013c01d0c3203640138129064a0fec13c86a500e5009e00e80d90c32476c2d4857f01c2009c27886cb0d8207bc29581ea804f42ec8ed8027003a038406c8619220a15fc02986c704f21872029c1371ef200040b38053151103860ee804b0c5e037427886491ef21ae2013d1db004e1b1c36581c703ba14642d4857f03160eb46d992b10a2e42ec882869505c619cc2158453041a03840c0853d08de077a0c0c10f057d009e28c85a90afe009c1c18181041207ac00e862e87071a3411041818d2a11a40c040e18db6038424b4381850a08bc2db418189e21b0407182950a41014e542857f0a4e122c54180531502115420d85550ec2416a0b3c5130a322a04543832300ae273c0b3822503021ca43e4848b0a022a0a1b0c6f1139e19fc0b38a81003a26344e78057237d0c2e106838285eb09241b781e684c72a144c98165019a1cc20b2c165137d089e1fe81a90516094c0e0c26d25b50596501839d1422059488c8a1482cb05944ff801d1ec505961858a130dda0e7450886f505ea12f4359822723a632d43f18775101e098c5078389140a05941b0921307020704863887b00621744311811f0b2d0e2633e828b041d098e8e987e3196a1bd411381670cce098c1c483d9246217243e38b2e86171bb417a86590a2a283c1858a050ce60e8c34a430b873a284437a91d3196a17243f1877519de439a17ac01d12de0c444ff801d073a28444b782f5142615941fe811d06f2017465a86a5041d0bd600e839d142228348e987e3101e25bc43c82f50616283c50083fd0c32050c228826d0efd1d4e0b391f28acb0c2c500439d8dda282400e896f073a283c04082250916282c0758316895b059c8a9439d873a145c509439d8a26122c2d3801d01be25bc111867f0ea60e741858a01083e4b7c15f8a03075212b4092867d04d2159450a877f85164b6a376c3911405056637886ed15b5009e00a802702b1098612f82608d6f19c435b403980724a8c06944a583520d9425244bb8072092a120c6110482038c1e091fd22fa006419384888783158435e42c7867a038c25d42758b4e0dd20a8c15104a103ce13a8a0901e62ad20a8d0b300260ab430892db05660ff40a883c1058e06a20a8c2ad02a2186a2b8c5710ec11df6035836e8c7318e457447798d7a122410381ff041a2ea4170475380021d4a1e2c3c502851dde5d58e6706fe0bfa3b9c3c50d09031e73080c71ba51d9696e8db28ea73d8c4ff474581121a9c23c879508fd1cd606484888e67374c778844b1dbd0dde11083768e2b06a41b487148e6339c43a28e868e5b0c9417c472786d21a441d44625883e144c31243bf80ba0efa229c4df088508662298d590431150624480bd0a8214aa389c3dd15091c2687a8be3151d1aae361852a8a83150423645c388061442109c5610a91023e10985c3011d14f640c81f705ce0dc2237c01f10320d2c1994133826602f429e846e87e348bc1f84543a45e44bc16d86ab0a851bde557855715691bce2bb81ec8aa3154472546ef800229e2371c0df03b21c0a36cc6190e12035a369c2692381170e1f085c28d9b089411489668c5f36a431b4325864a18ba35fc3b11a26267235cc00125511ac696f860f250211aa353c00114e5100606f804b080119de08d81a08ceb10b405543b986020ee417f40838106380a335ce670cb9064e0c984fa8cd33bc46e982a31d21195e2c785930b2a2d2232ac3ad08d5194e3a8878e8c6f012c0ac462b833e0a0a2a7c54f144515760d485f10d09123e2478b1b0ad22caa247c55d0ac62c7219bcaf5066e2c6c4bf89ea88ff123c23f461da24a0afa203c4071e610a9e30c82a68c2b48040b6460b87b62aa204bc207012d0dfe120837e8c0f007406c46058a321dfa286c50d0ebd17e611f8752810b082404242a7847e0a9a0b7c24302dd0b4e1ef86768377119c0dd81b91cdd05468968437040e44ea0a7c2d31dad00ae0a8814f0055064e0f48193033212ea233cf21202206dc7594441819a264a1a3c6111c1247421a2c549260e09ba1a1c00115090cfe80d82d8866f11042338b1a83bf29fc5438a851512077c53e42cb867e0cdc115416d82da0d0c16587331df90b2e1a383451e1505b6165816d1f260d4c77d434386920d0c1a58f3a88f311e488945f58e2a0ada2f0cf371f3a0d54825456587f60d94234454f8a9e159451045dd8c920c0412e80da8b9f094c94c453f96ba066429f45cd808a1b4a2e5d03d2092111c81b4497802638a2242c485092e3eb42e88faa8123141c28280908b8f19a40b28f1a864b0fe4192433786a20cdc75845bd8baa2b7a2d8c2b7075d168e29c92848b0f416c83e844720d915d67278e5d088e39122b0d08701fe040c21f455384ee0e922a8c2a9053a37f22a5cded021239e2271c4e32075152658b8a950d79151615b83a325090d7e889810906bd14fe89e8b5d0b7e152229ccb171c4e0bfa00bc01703cb081c0ff81e4896302e456e433fa2f24264258847309c60cfc7ff452f81fa1a9a279cf690ec10f1621c83c487af0ccc1a888188757) (ReplayFast.packedGroup 6 0x64c30c801d01b21b1c3658279075219940d4852b04022e4c0f382b723de136c3be863b0ced02360a6808d07f60fe437083a907da43b2046c1a1003a0874249808d044f007406c83c4811b068400e821d0926053411384870786023436383bf017d023636886a30466023427d91db01820ada113c1a1003a087430c80d9044e08e63328522843b06840a68619003a036424580270a26087436c82270cca0ea2113c61905160fb42f88188843b10fc2f382d683d300445f485a083430964028814d0c32007406c80f70fda186412c80510bf20ac4156801d033e17bc13686c7011200a41eb86b881130074044414d8c32007406c814d0dba1b1c36086a5044e068415a80f70c2a1ae20d0c619029a1a8c1038193216626bc008806f08da03dc30e414d8c32007406c814d03420e6c0cf92028343053430c801d01b21b448ed81e92405053600e82bd056a09640cf8051034244840a64207803a036433286590d2907a612c80510d9e1b1c0a682388327064c0ef801d01be160412b91870bbd064e00e801901be160439d8da90c3203648c382070ace064c05f86c70d96095c2f6886d058e468434482b68327087400e80df0b02081c8c380190e76186406c81e904ba065c3368f1f00860134180819303b61b042fa41938b0207a412e802710da08840c985030a82124a10ed187003a006406f85811b52075c10e865922ca0f3210ec01d01be07fc06c8619230e0064013852301c61b041e385bb0912124a0c4c01d01b20e6c0c44207a30e00640a640b189e231fc0ab802715fd02be2e085c28033077c10980b1015e006412d84f109de087410385a90c0a077c204836704ae0adc1ae4207843a084c0258d7b040e148c06f81df03a24964204421d83be096c12b8381057a00b2109c04b01b9081e28a851903be096c12b804b080203741ba820d05da122494a80c903650816102820701020bea103c3bd13390816184881083bf0074028825903be095c15b81f58e762c9a0efc1df00a20964880924d2176014c03741dfa3b6077c1fd81f501f2077c6928d2118a201445c1816709f107d611781dfa4fe1fd402841dda51201a402941bf89aa323a0dec60b037a2a3c1e98b04837b1acc1f18bdc83470c8c5458361150d06761b283248143188405041958d9213a47338bab086a06060c0829483170ff430c801d01b2089c2288561162e470410983c104de09b40d1824f07d60684367863107e106260c086d10c350606306852881e70004079416f8042004416882fc81670a7c1a480b282d3136c89e403180620d541518cc482cf17940d287490dfa176c143844d0c01057602f84491fe905462ea82a310de112c0de410b82a247f207dc2b1045d03a600e839481cb038c229404994fa2a045478a8b131a0f444e7402d8002007406183950c922ebc0248db31e3a00b2024c01d000225f40df839501be22540cb80490916009c0728bab0c220ee407d816f05fd012600e8649175e030c1ba8b171e3a0122072c01d01be124c027c0270c3501260278611003a25f424581032382291c2fc80e5073e36a402480e914824ad419e91390faa1112074c01d01be1cec51e848b148e47044be80e90782084c1e3857721de0b343c140e98a2a270c0af81f31491039651e8dd51b960dc46eb841b0ac2290428a89c314921a0c0f9404f8c2200744be8419009e186c07281030842003c00883030fd103965b38895213a28fc6e780eb08aa291488286a302ca09e4071821d1472290c08581690e321c6c38287b3031211ec2a69190805b00040748a3506022c5c51f80e5222a461c6e184b11baa37146e7880708aa1d6c52287470f1e00b48468417217213d40ce40e5800200744be80e50452042c38e87e502ba474c523415d800203a451a801d12fa0394180815d0452042c38d87b3162e28fc1038895004e12c451e85391756292c7338575223a11545208a450afa1a720aec01d01be28f429c837081d30074178839481cb039407483011469041e0d4829513e207ba082c06b0dcd038627886da8177009c29240738c4a389c037402781c21b1c2d4857f003a186406c8279004e03c439c841f24ba081c05d851906020ea439f402781c2009c2bf80731726177a039c0e10d8e007406c86190d9601cc88280270b5215fc05f80e30cca041c0f38207011a0412083c0e10d8e186400e80d901c602fc33286cb00e644140138da9058e0416436852081c3009c2d4857f03da48140f48207041206540cb8f1f175e007430c8301230e1c0c02680e10d820a542fc85b100dd03862d486d10d3e041c17c86b880e7009c2d4857f0c1e426c0f3848b21f5009e01380730c1e0384246865481c3009c30780730b52122c258846b002200648ed842906de059c15e839280e7009c26d881309161d8202dc4970db5014e15a822e804f007401391db0afe059c029805b0a321a4431780bf204d016e029820d040a15fc8ed802702ce03642d4805b03d6012c31780dd0e76144c176815d09160c1436c405b840a15fc0b385a903ba0ebc1d482f52529014e02d851900a6009c03985bf187e0d741d48271245501ce02d8519004e036406b83a880b7476c013816700e61a4c02d833b034101ce01392b106de0eb407080532176476c88280730d421a7c16d914b0d3e16a42bf86c7212e0c0424581a10e8a))))) (q (q (q (ReplayFast.packedGroup 6 0xb8602882e0854f0144153436780a217e2186c0510619000e028800286cb014426f433b80a20cea14ac05105290d86028846886bb014422f434b80a210b219ec05108550cd60288428862b014419e427b80a209ea124c051049106a602881a88277014409d420b803a082a185c0510ea90c261c0802c81db133407643038696003217ec311003a2672112c22519f10b4e50d85fe85930bfc1458ff8858301440c0869485270ea402ec05100b909660138492842b169c2e5420b8316124a0fdd2090e5e07ea104c19f05750806028821d061907c6028823f04f207c40d441f9850a08bc2cf41f18cca0e9a0aec01d01bd03b6265800c8133014404c861901da378c92e8f31003a057479b830d03d2101c0f8848b0ae107c6011821c83d3014402186e301be07a4185802706e9057623b84711ce207a479a409981da378c92e8f3101323cdc23b84711ce23cd40218287033604442ee8f331e72111c044409981da378c0ae8efd008e07c400e809883e303b46f1925d166a101a0efcf01058d057679c80ed1bc64974798820f1e6605740d0840682bb03b46f1808d80a20232076c0ed230e39c420f84ed09ce3cdc23a8f3504161b4459a40ed81da0a1414d82511df903b607682571e6239c420384771e6e068413a8f391e6611f410240ed9e62000477e849b0e9e1c3c0768e71080e042423b815d1e6e068479940ed80023bf424d87470df203b479b84711e6a192c0cd847d1e6610cc79c40ed80ee00042d3802d1e720af422683790d51018e1c5844102c9014e03f869480a303b4031805300a2096493741518a2a0ea2076c3fd01d1018e078805380a6030c0ef825701d9014e622805104b20fec100805300c60adc1d24063840207e4028829300020fec031833518920bcc10487f70eb642dc40382c903e2319c630815104fa16fc01083290ee23132104c05100a607e414985e50582174c1fd8b990751018e02983fb075201440fc85e5058206943a486fd0526174c5cc405380a608040fc80510526096415a8209196e2f3c628844f05e6018a029c20106f2014a031c21500c6343a029c05104b2014c1044201840226bc104c05104b201ba100c1f905820ff45cf820116f61134044420180a20bcc10082c107fa2e4c0748bd305662e2408482d2840300041fc83fd15dd07e60fc8d4507f2014412c8ff903f2080410483fd19a600041798a6d07660f5467d81651b321eda0fcc1f905820fe423b8daf0d9e0fba0fcc00100a20fe41fe81f917ea33ec6438cd305e61dc4536407f8b4e13a428e8275090e06842d384e90a06142c284843905fa01fc6428303039e0a5401186c307fe160a181c4e90dc21b243ce42fd8d56200217dc5031a990bd61a986b5144d0bb608480d284e709cc89742eb9a82068469b429180be17a414883b485c70b8c0dc81b71d990b8e248904885b3188c88742d7837206d477942d38b3a0142168c0011f9628f2046c111011907d608881f4810f49940048086837f19fc0df42c78ba649aa161c1df080106ce00e81b2852f044432842618832098207ec0fd08c90a3637083ba850f007460542718dca143212dc6e506d5027e2a6809e849f0f3c14c42458a8a0af2120c6d3075108e618a8165019a25f2119c00108ad06ee0dd84671d7a06d4795421d880608e20c2c0010309078e37382ba8343120c13a415189062d42006c00d01ca37c41548f5a801b003478580e503c637c2006c00d04ae39f2006c0e51be200747ad800d1e16000408480f11cae3d1a006c0e51be23d6c0d08245003a0364000810919ea05444be874b1e960af43b385ef00ea06bc17885450dde0a0c374895f01ae1ae44ce82f905a63fec1f786970d3215342fe800d132d039692e8f47003a106410e8f4b00d603949448e7c81cb007406c80e4843b26bc7858f471eb6083e02085d500020a746da91d924d508162e982a908661fe493540e5988211dc2398f591ea2183c2418db901c9078e7ad800102a221bc0d08f4b0e9e1e5c0f18da1230e3d4473e847518ae3d620f1c5ef1eb6007406c8c411e8e113440e84bd1b7e389c0648f51090e122c0a1847308e239f47ac858b03c607342c18f3b061643bc91d8204840f0a1411741e9808635ea0d0cf110002068473e8033230e3d1a0d0cf11000200cc7a3842118ae00447ac810919a23d2c36a84751ea100ce14b80331b6a1d2437e85d5089a2d920cdc4830c95064e30785330e1a00842224189911a1db20a6c14d0ada158c517414d851a2d1208dc77301c502369448ba500ca019c0e6402b805603c492e82b7011a03dc30c825900a217e415e84210026003c85d8193064a046c13682030751046e12c8051003a1c540c6928500021a8c0f682f902ca2a04544898d0ab20334399408d805603c492e82b7057a108400786c50af60964028801d0926062c38a402b80561b3c0468619040e16042bd86c5003a036413c91250a46100c071828b041e3412046c02b0b0215ec36286cf0d92064c30c801d01b209e424984eb031602341fc819b05b20902046c01d023602341078ecf1d5a39c41a086b8811b0de4000801d0119046e1bc801d094a00040fc808d82ca0ec40668fa3131900ae0a681930c32007406c81a1043a124c0c581e9011a47f48998233031207b481385bf23b630fc01582b7245601ac08d83a88467) (ReplayFast.packedGroup 6 0x2f9413e8483017202f41828b46822f165459b847109062f9201fc007007e32bc5ec403f807e131c5f59279000d00fe01f8bd9008e2f7c5fb8115888e05740a2404780fe001a01fccaf000d00ce2ca859321f1000e0018c2a804b16542c98f7e8007140c241843f0cae04cc2d48002800f011c11a8007004a00fc5ec8c1f022a00cc2758315071213842828535035100ce11a803f006600940238bd9000e307c08a85a709d6163c00e800104960ec45638813052e2b6208ac4751ac103b66b3844b171d00fe0128473008e00cc0128007177200fc2658bf10b4e13145f5812b0b1e2fdc3318b67089a0004558403f8b1e11c45f885a709d603b2012c007046a0a6c023803317ca355461580251ae611dc6c8803b0b4e09d427584871b2a00fc2268b9b00d60dbc08a8116807f164c2c7915b25e62cfa012c29b008e2f9411a8d5508ee36442c785a71b2a111c55880cf003a26ea003c2350536011c019829f007e00dc0038d5509a200946b981ad037f11dc6c841ad8a9a04dc2d381ad05d606d400085910b1e2b4c56386f302c906b613a84870b4e163c367801d1756347400081cf0761001e0198047053608d401f85930b1e11cc00384bd0992133c6ad8d610b4e06b43678211035200042828acc835b00cc11a8047053600fc2398d2d06a6001c2678d610b4e163c1384007807e02942ca8591000e1ebc2308609051d001e01f829f08e602942ca85910fe6001c2d68d5b08ea35840d687b125ea118465f85b9037e2bc4696427180022a2a0dfc5d106a606fc32641ad84e21d443b1847308ea35842ca858f197e00740008cf5100e092c62e82f3192a024c5c78109035a266201fc29f17b22f9401f87af25ea2f24138c611051d00fe268803f004a2f7c2c885930b1e001c2d68beb0002092c2388bf10a6a06a41b2850f04e210f214fcbf71b2a11cc6b342358066011c11a829b053e2fdc0788c7b054200043ff42a18b2a16443a3879b1b2a0a3c052860908c10a7e85d8c3c846b0a6c02390bb046a30ac5dc847518ae30da11ac033008e0a6c20f8421002a004400780f124ba315c14f82a1046a31a423a8c7485432e6c23a8ba6846b164497887470f7616b411a85910e8e1eec2d6847509ae367a14fc59517ca2efc5b392f10e8e1be43cd843325ea2f7c5e4861105b6186c35283268537183c14742978c8e2a2a147c0010b2a164c2c7861b0c0e092c35180e3157209c62458acc849716542c8858f1576122c569423589ae363a0fac447089a35fc5b18ba68237038c08d85370d0a14d42f782c4835b0074245856f13790096223802502bb436c21740fd81fa2dcc1558c7a81fb0a8414f8bac81db0004563405f888e10ba023c01d008a163c000804706ea2c5c70240478002122c325801d006616542c8859301be2aec55c91050a26145c5608ab70c7e2afa022c00123fe3c7c00e85950b22037c022848b0c96017c55d4045832e00042ca85910b26163c55e8acd15a6040c35790ef0a8e19c413840338b2a16442c78045176600cc5fe91871ada00046de844d040a362c0cd80471e3e05745588aaf00bf1abc3c3404780662ff466b92ed00662ff400091871ada01145d985db053603bc24d8d8b0e8e066c3cd92f51b3500ce0238d9b006632040788d6d08ee36dc02f81a11b15032e6dc836a80bf00cc64080f11ada01145d98595040a36f2019c0471b3601145d982350066335c9368d8b01da35b402f80c5019633446de40ed808e366c0198cd724da362c0228bb30bb603ba019c0a305ce08d40238d9b008a2ecc02f8d6d0bb60f0c0228bb31b7e32c40198dbc80bf011c6cd8045176600bc85d841f1b42003425e8d8b0816017c12592e902421bfa023c59108e635b485d841f01e2003425e8c8108ea36dc26e8dab25d201ec3df8d490f5a2bc41df404581da36f40228d9b24ba35b40238c8100820a5c66b92f50ca61ec2076cbfd008a366c92e84731ad9011602280518daa120c05c80bd01d9011e022806b047a011c0288d9b0c1e1b54241852d017203b61828374808b362c0228c81173e349c0288d9b231216542c98cb1051e0c8419f8cd680a349746b6847304ae2ff2022cdbd1b1649746b68447085e1e7c37c87ad0f2206b40228d9b08e64bd45fe829719ad011692e8d6d008a36dc23b80ed03ea2ff2022d25d1ada12f42c885930b1e09d42d38051167e2d044968dab01fa131c292800d008a1ada1e1c0ef1b150efe97a8cd6875716542c9805f089210c2125c4d71b5503be00080410b2a164c14d805f0892092c0778430871701341c540b7811202dc35c42c5858a0eaa1dec1ed204e452c2e1430f930a0c3c52042dd83521a8c16e4117866a01140258116860b16a418243bb8c560ada1dcc27906490ed632785d10bb23f047498f090b323ef210fcfbb036e3c120c9c21f02c9014602881928237014408d422780a2089a083c051020d06560288194830301440c043b380a2114a1d5c0510ef10e7e0288714873b014433a439b80a210921ccc0510b110e4e028855c81230144048438b80a20e621c4c0510951093e028824e870701441d541cd80a20732196c05106590a660288298839f01440e742dd80a20b72166c0510599050e0288142817f014405f421b80a2086a1bbc0510969038e02880e2860b0144182432780a20c9a1b5c0510e6d)) (q (ReplayFast.packedGroup 6 0x23615c8a628007001c00184d905f5000e02f8043025604d4049824d00061d34226877b187a33f4167808d02f60e84655409386920cc460840039b461334238800280bf00cc0218077004a001c2c980bd008e359c62e8d0b1ac20a8c02f8d5b09b2140c17d82cf096e0ae464a816b19ca0d6452e405f817a359c021802518ba0a8c2ea80331a16017c60f80930252339419881230f8617da049c007017a307c27880b880bf0d240bd812109864992019c043004a001c0198693017a359c62e80470162358460f808d1ab608443e2875100bd00ce02380331b6200fc238819b1b2900ce00380b1008e1a4c021808d0126027461b84bf0065024e021844d004a30c46378d9f099a0b7a046c08d000d010e01280d501b603840498042811b136428185208087023401f8043000a001c6bc81110d26136404a85250a4201942d48090811b001401f80070126318c08892d9011a02c464c8d7f184a08443e181a481b7035406d80e1800a2e540238ba7007e11c40cd8b9a81b7009401f811103b90356002803f000e035492a919b1a9d035601f9187171d02be612809d24f235e204ec4c725d62072049d19b007d017e000886e808b04ac0259181025a07140e880d50bae05c409d4033800e16442c9881d0f2242dc3dd84a102460464608925306ae0d8c070402584ae00fa002c005007e0134012844708922eb2012c0bd01d9001605e8005007e00946ad80331b1e01146668da525ea1c0402f4033807e0094002803318de02f46ad85db01de2e840888be901b2010c21385930c1e192c02280af162e18e2019c005004a00cc14d8d8e806708f40028025017a356c003819508e2367a012c0bd004a024c5c780330f461c1c3cf87ad017a001c316803f008a32fc14892f5192a355411f927525ee14ec0cf4093804a02f401f811117d2010c00384d90c5a036c04985a92512125c8c182488127024c01f804302222fa406d80d9000e13642c885930b1e2cf45a28b3f06ea2d042b48507095e358429781cc812700fc021811117d2036c00384d90b22164c2c78027167e2d04257824f2209009601f8025009b04443a14025804a001c26c862d007e197c3498d2302662eb43d18711009a027461e804b24b5013601f8285220203f2012c00709b218b42e985e300be1be43fb804d0cbe009433f86930c0603f46298d471709013602f86f90fee081c1634025807e001c32f91010cfe0a143014005807e461c0028007004a307c2788114804b0134002803f0b2a4ba43de876b004a359c0888433171d00960128c95007e16546b38433171e024c96c81dc809b001425e8115009a130c0d68d60822b001401f811502461ef43b58025192a06240df8b8e8313164c9338d66822b04dc6728129017103861ad8c08817300fc31b804d807e424460f4005800a12fc26384bd092a013409187bd0ed60452026c03f01720eac37c87f701c207846088c37048606240268c0305460b1a0c4c5a70892109c01f81f5033207640c4827483b316442c78b408333169c0cc418988c607640c48383016a17020fac5a7051d078601f804b22ee289467b40e1807e30f48bb8db08173078401f80b9007e044424b80e083c300fc5b69177174d02e60468c36800b00143c886f90f764ba408a40058b22164c05c92e90942127c00281190b5e10742238449175a30f4070c0e1000d02e63de876b0172045602f8025022a00fc61e8cab037f0444890411587562eb4223813281731ef43b583ab022a2eb408a87bd0ed600943e28751007e0444655809325b231ec691822f0bb60a1418f403f853606fc2d3803f0172066600386c9060d00fe05c8235007e163c00e81f50332078451741f5807e007411a858f1376078623b81bf03ea36c20ccc0cd007d045e1ae85108173163c05c8117000e07b4365833b046a00fc31e86d70b26198432e851516b62c7c4fd84770d75045e00386c9063a001c1ba82350aee0a3c19d86070332046a05cc11706ea09f408b80b9037e001c11a86c91002162c138828f03c2008c93c83ff08720622138c0b9000e09c427b81be84e316442c7811716a608d420d8b40837f08d401f8473037d045e05c8235007e11cc23b85a71b2102e600384f1000e183c05c862d227a206c138853b053d02e611a80070172045c245828f0c1e0a5c36586c1053f008c071428f8b26163c1478b3e852f0ddc003411789e60dda05cc5a7000e13dc11a860f0172106c08b428f8b26163c20d8b4e84fb13c4003427189ca18b49114235800e120411a424b800200bc1764235835a358401f847505363552108c4c325d106663068198835b001c19d86c90671066636484e9052a196a065c48300d6032a0aec573033208c40f3414585de0d3c6394133885e00cc5d641238c4e048c2534117800e16442c78b41253614dc14a41078d8206a201fc007007e2ee427881170d821b2c0118106822f001c01f8bb909e20dda05cc0070b2a164c2c785a70d9224fc2c18b4702362d3a01fc03f05362f9201fc03f000e02e42748bf0817302e42388bd8817300fc2768006807f2fdc01f8bf101722f7c05e8bd9099a045205ec481000d02e601f8bf1000e02e426184cd17d62f643168503224e108205cc0b916ce00fc5f88007017a12045ec40bd889a045a05cc03f17e2108c5ec84cd08462f642ca858f08e2) (ReplayFast.packedGroup 6 0x125404580010ac62a3a045d1670fc600043e684ff14f900fe1bc803f010b044c003869b01f100b630c802d0791019e332834a80970074025405f85f20122027c01d009e078a025c00701bd00f601e86870e9e1c943a387bb06aa33142d6855b2199011e0848eea804f0d241814021802216d2003c0070d82008401383a505ca0eba013c0070d820a5400386c90d96012c0f6802109e2011c013851f23f20e0400090d323f60e12025c021008e0c240108009075d011e1288021800e1b24365802123b6019a010c021000e0cec004804a8043001c36586c9212e008418080070d921b2c0f6805f008d01b615a82bd00d218aa02fc6290d82017c278865f25620ad4172862a80bf18a4347804b8056197a023c107000d008600386cb0d9207b400e80d90c2200840ed87588043001c36586c123f60d1c0d486110c5207041bf400380061c1200cc0030e81001e0038019023a00842c080ba804300840038019003a0364025805f056a0af4034804707320632023c04703d9017e078802100be001c00c806d0d8e42cc4d7800f04120a0c037406d8096019e12b81ec80bf012c0038019003a036407b861907324814197404f80d60aea025c007003200fe00e91db056a448415e40218032009c1054007800e008400e8619017e036430983a8800f00fc00381ed0d8a1604010801d004e186406c804a807f00840038019003a03640138619005600fc02386c70097038c28d4047803200ac848801d1b52088412e916509720a2c1a6839d06021a9a01fc019003a1cec30c803f01b2009c2bc86c521ee0c34071827903d2124c1e083ba807f006401082ad003a009c0158493044e146a010c007003a036401386190012199410080bf03d9001e00c801d004e00848ed800703a6071c363813b007e05d409d803f23b60e8c15b820b05c1001e8ed8019000e0adc00c801d06de00ac958403f80ce0dba003c019021a006400e80210746001c11086710b0207540e492b10679001e8b280d9004e0d84003802b04164ac428e9285050616fc1a583bc8043476c00e820d0032009c1618493031604041b782b701ee0e7c0c686c5212d006600c801d004e471c1ca4019807e007400c801d01b200841ca81b30c3207c412981310749008600e802106020e52010c03f003a036430880210d4a47ec09483b88043000401f8db3225e00845f7826b075a160415f40198096074400c8334807f00fc1f5801d01b20e543638399017e10dc03685ed0ec9010e4cc8311148d00fe01f825100120ebc184403f8002094400e80d9004e07b40f286c5072a06cc30c86df01c607c40b681a280671084037402d8d820a52012c3610c35002600482950c1a1b0430d4009a30e007400480dd009600cc01f80250b4e145c2d48519061602ac0c24025807e00cc00e800901ba012c39d918704ae1d0c012805d06ea00b40fc855100860b4420d8184807f00cc01f8375020603a201fc033003a002406e804b0e76461c12b8743004a01746d480df0b4e145c28c825d05320a34055830f1b020d0a019c01d00120374025873b230e095c3a180251b520e8c15b83250066025c2d1803f0b4e145c28c829901560edc7c18342807f025c2d18375020602da019c01d0e86461c12b82b70e76009400480dd0096017406f80330916010c28e803f039a3c5c093403f803a037c39d8da9230e095c3a1802500ba0e8c019848b0012037402582b700861474348803f03fa011c08b8488808f007400480dd009636a439d918704ae1d0c01283a3064a037c34882b700ba00cc2458043007e075c17c82cf008b02ac1a14043878e145439a403f803a36a4192851d012202ac01f850b046500fe09d8511010a168a019c60d009e0dd2004c01d230e095c3a18649000e00cc0048245016d00ce00e8649006607e401640338e76037c13f8d3f175603d412c402585d20af4166806e801309ec6d4800907460c92004c6950ce60ca2003c0190c5d001655a899d0102278a001c005007e000c00391871a9d001e01280050006318c6c28043007e11340038c25009645dc6bf91e50011001e0198025000a000c6318d850086001c04e8d7909b201146bf84cd0b360d3c57f86cb1a65011600384d90c5a00cc3498434806700140018d85008600fc00380331afe13a48bb80ae806700140018d111b0a010c226802518c600cc61284cd096500ce0028003000e00cc26c803f255a01142388d73016a084a019c00500063614021844d004a318c004cd79097e0b7a001c00300be00cc0218077004a001c2ca8047011a00246d88d231b4a03f405984bf187a13c42388d95090636fc15c8a6680130234023800300be00cc0218077004a00fc2ca844d054602540048d9f013a30dc0258287057a16340b38ca480130a8c22680350b2a16442c98093097e20742cd87910f321e4c3cd87bb0e221bf4250849f001600242dc85b30116118489583971a2902562418dbf05722982049c4711b1d0236023800300be010c012803f000e16542c8859318f631bc63a844d013a12fc601804b09e22cdc4938b39167610ec241866e8007017c019804300ee00942c9800318f6314c28182cf089a0aac0464003804a010c03b8033012a000c02f8593008e140c16780931b61025616782888007017c019804300ee00942c980031a46140c1678093889a))) (q (q (ReplayFast.packedGroup 6 0x326a009c0cd019e0592006c5a70d9e008c30c834b0806003428d800f8056009a006c6cf004600b2005c165036e00fa001d18718ae1084007800300161b1c1d98509017d002e0018421001e072c5d584430a1206a2001c0030842004407890bb24ba423420f84bd011612040058013002a00342ec835125fe1ad4053880b198a1d4424c8dc1054639ea006c00d05ae04841a7814b0e461d3400c803100f605142938bf31c7500c66eb82a31de900661a792370fba0bbc77a4015890203c485d925d0006022c0058013083e026400a8ecf08ea36848214015897a03c401e82850f56383c0648515075d004e00a80131d0e11d46d08f98802b3a5423a8da11f71004e84680131cd611d46d08f028027029c2e88e9308ea36847db400b881e108400880f1211a107c25e80c700163a447ce8f071f863f044fe81210c42174439087bb0b5a128c29384fd17e603247da8f67014a116c042400b801617841a783510019002e846842700160264321904b209204843438cc50c4217643a3874d24ca1eec3f985ad0946028434c92330d0244dc3e5400b801600348448ef3024216f2005d08d084e1764009812100162b7c3918ef10e9a17da009c1ed211a3d5c1518cc50d6600742a589b0801718842078121219a27f40d5814905c606c433481770bee00c43a383e90f76491c2d684a30a4e48cc5f987d11dca016400c4003883e12f4210925d2176022c0788481002642147dd9083018e3d4c2e8835525e21d3c392800303da002c82240038116004c77590bb1ea6120484280f11f760d5420f84bd24ba1084063908325e21d3c39280550e2e0a8c2e88015211a368483b8047081a02940438001049605e40bb81390322104402c80791fba000c00c85ef01921f7c3ed86ad0a12144c8b38b41017e45545a2400b9dd606d456f8147001601840408a1e8027022c24080391dde03c4747925d1ba23bb485d8e7725e21d3c39282a306aa17442108013083e12f403881a703da0df40a3811f02f63abc75d828d033a06a2038c07108fa00e40458da11dc6120477780f11d1e49746e88eed217639dc978874d0fe61d3c39287470f360d5421080150026107c25e8083011a15642b683b50ed216e430f8eaf08c202b437d8ea4811b00040b240839dde3a3c6e88eed1cee4bc43a687f30e9e1c943a3879b05460d542e884bd1d921ad40dc83b50ed20df42dc861f1d5e002c23085270372153c17a832b0e16173a01cc0f121764974846808b08ea02346d08f4d036e107c25e925d2176022c07884811b4239647d98f4d20f618cc04185d5000204241be800b007102366d0907881070a1415182ab1f7e3c1410f80831f1a42a488183571f020d0416c408b89ae107a02cc059015216aa042c237164901c6312837480db0a742ea82d280872a2c6898a8e8083000485a403f808200fc62b8f22807f3cb40368e6f007e37840208109055211cc10b804280db095c01f8045857a009a021cf2503423c9a020c04101e201b2020c0411cde3cac0218efb008239bc7968cf50e8e1be47958421002211d40228f2680db010473780431e55011601f8de11b422b746b58f24808711dc7914041a30e3c8c79584711e4e066c3258f2508fa3cb401f82051bc100fe7968027050a4974791803f055e3c340268e6f08e611dc7938f2b067e032c7898f2505e6077a01fcf2d003a009c92e8f231df60ad41078f251b7e3c9c23987431cdd00ee0ab800c804f007401383950c0e186401d80d704ee184c164403b8076009c1d38001071e012c00383950c0e0b4401f81430ac201048a182812522007a020c561000247040fc8040807f18640258001000e059401f91c1059207e433c85eb0083336c11c8eb6807f42a40cf86c70d4a1b1413781bb169a42ec15f403b804e0e543038619040600b433285530591009e01f8185007600041178f1d0082445427684ef0086009c94b40438d360e92020c03b007e061416883950a2a1584117851900020dd42a4826f0d5e0b9402e8265003d00fe01d8009072a000425e803f0086122c20f82d10836169c1178f1d1b96392496f809e807f1bd411685a50fd61e3401f80011496270c9048001252d00fe01d803f00021bd411685a506221f8c3958041008a257c78e822480830b9434b855f000201c4323929680770104000803b1492292c042806d138502160008f1c80db07ec94b4045800228e4188898e808306140208001032605940af804512fa26744af90cf0386010c3c4872b05a212b44ca4045800205940af83111496448c1f2848b04723c7438f8a3e808300040af818505a23c7401d897d112e224c5248a4b1386202402080430916144c51f90fd148501060d38cb5200a2c540f983df02c2058c022403b85a200ec020803e808b00dc0628a16808317ec000831112be0fcc94b403f80020bf201dc311131100d601d80350082370a013c03f004e0b5201fcdf90be6376200bc15b002e007406c83790b8a0cec1e44017802e001c5d54017803a03641bc803f0012021400382c10dba19c4339868d002e26bc24b925d1d3601b4194810f054a14642d391390089005e15d82bd21660dfc00780130956005c141406d86f2007406c82c10ce604bc22c868d0ce21b7401f8085000e26bc24b925d1d362fa403683290ebe043c1ba82a5162e152431a85770a86) (ReplayFast.packedGroup 6 0x34035801d06de17bc06485092336002c03f848b0012008400081bd07de05b4021402180360324284800900a6056a005c01d01b2002400580010582015a00dc019045e0074035800903c500660048027057603242848025001b007406c800900060034037807507ea0c9a006c00d003a0364004806b045e00ac193802d07ea089c290400d8006007406c80091c4e01bc035822f0e8600b41b7802b008e0dac18c85e70d8a1b0416e8503057e02ac1c34007803a009c00080d9132208a400c80070056012c0b28aad001200b4674838d001a15ac75e401980022a040448023156a4b2c004807d04d209b4549837b247a1aa43c485170a32169c39580110302275440f873d1559005600e82bf12d2002e15f8483001600548c48032802b005423b8e851d6e083c75f40159f1e408c107902c80173ad480e82bf0c1e002c003861a80170014000800a802303c492e8045001300240088007003a000404486b9008200c486b40098022001c0138009055a1dda004c011002a009c00e8009086e44b415b816f032e07fc07f836f16fe09d40f34009802a009c15890b106ea00242d38015005e009c1588e270022001c5d58e670052121496f81a7003a036414290b106ea19fc02e86910462146428b853103ce00840b481eb00b247c400c853d0035006600e83b708f2104c23f800100b60c6c37b9072802b2c5c308802723820ac415680150da6122c0178011000e00741bc8e67005200f4004805d0d2201cc196834504e61584281803b006a0b6c1d68018806b001c11d90ef03da04dc0008034805f0044003807a80370dc40fb80a3005e0dc440c84bb0e9e1c5c069824b0aea006c239814e807b0904013403b8da605442b04035850a00bc122822b05960bc4123848f006900a600e80d90cba086c33040198002017a00ac26d2381004601380110056007406f861901b2055c03c800102ca00ec34580150ad6006401e801300c2015200cc01d01b239e42d38066802b009c008802b083e007406f80010d1605940ab83790d4e018c5568a850e2627644c9818b25be39cc73a8e7b089a11c40be4011803a009c00a807b00220acc00c848b175601dc04783f706f20004014838d13222ad438f8aaa805300040b28b51042a0ea4060927d0a3215ac0274019804e004400a801d07ee000400c82b306f2125c02481530e59006619d86930cb9004603d83f7004e006415690b30022042c17f8029003a023c1fb80df06f20004044803f02ca0dcc06691c88053009c00c82ad07ee42cc008810b05fe01ec04780690111006600a807b003a023c1fb80df004e0adc00c80650916389c5d5836700521ac402d84e280cb01c40d4869700f6007404783f701be0de4040806506e502060a680f280e301c401340198032009a03dc02701e2186c92e801980e20d8200ac027002a03c430d925d06c20da415b4015804e00645d5848b003a0e8c335808f07ee037c000802302ca005403485130b4e03041598be916a2172c27d8add0ada185c1658a8e8033007401383a3011e0de400c8cb5007d01e60f7810680e71e1414940718e4e0ada033c3751926161430c80670236146a033c61900cd01a6245801d005201a40288e270b52169c039850b093a130422e82b707160dca034c275093a00a4028843f08ba49c41b940658026019406886be80cb25dc689897a802b005401d40618c32199405f405b86f200040118ab51502191c9658aad0a321aa202cc53f082901560ab813f013201544c683e112e101561ee83db02c9010600e8040806f098401b404f81be098a023c6dd04b500fe0008e048037030c04f4005800a08bc1b7806900f9001607d836f00ca1dbc003801b06f244b401f85cd000900fe000813700ee01049128e048067183c019846d008e01bc001848b003a036401f40478c1e00cc236801d01b2026c027848b007f08741c94033803a00445f48032807b00f43228c46807b004c4cd80d112f100e6153839a806b0cdc3a5835f0ece06ba017c03504ce37f40178e88806f097c74480371dfd00c60188641072e095400e8031072e19043758039000200f44cc82230102171c7d88a99159a19f40b98e05004e0064646403d807200c400086b3000a064c0924031807200c201dc68b007500e600e803d0072146400086b3008e15a42ab86a7158a145c0048391083e1584245815d007e0ddc02d8332808f007401c803d0a320004359848b002e2eac20f83770a2e10f40aa803f8c8e264c3668ac323ba2ada01ed119004e00041c892090f121cac00e89991c0a1d4c52c8acd23622a6201cc00102ca00e4040875c8073007401c800102ca26641c88404807300040b2813d07ce1acc1fb8e1f013100c600e800113360204018816507ce04f401c848b157e004c2b680eb030d00e6000817f15ad00c6000801d13361acc0028ad702b2441c9134005802e122c011801d000200144cd89e106462b6c55f8229010220241ef80eb062e134c5648ace800b005c2458023003a00040028041139e257c4f192df0c820f7c11480e70d2e1a643c389dc800b19ac00e8031151e2674560800521fa2b442898015083e2b2c20d81411c9a016c07240318cd600740c1898d150643f45438513002a107c9478a84804700740008991156a2acc54089d50446049200cc02707521b4c1ba40158e12)) (q (ReplayFast.packedGroup 3 0x3415a80370032005410c822b002e00040b2801b20a63b5c2f18013079601b200dc2f700020864001856d0ab2006c7688ec30bc601b433f875700720a9c18984d925f22b5200dc475036e3cfa00cc01d04ea25a4026925d0006086400c84470b0e11cc76f4019843211dc23884471db900364d7800b800600240038027057a095c0788371003e000413a801702ca002c0db91db0cf5002e0c79071089a24ea001c01d0012002c7138003020a01ba005c019003a466c243805100360324284822f0916462492e85ef1a3a01ac1b7800d0012002c03f802106da073c00b816d00021ae413480488043006400d918924ba) (q (ReplayFast.packedGroup 1 0x4245800300122cd435e8489020200445d580250dba001414182e50fcd001600e86e700dd0006003800b24ba000c00e8009045e0014026827512d2) (ReplayFast.packedGroup 0 0x10006007406c8009005a122c00785248007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31396 : (runProg 6 (evenMask 217) (s31396,get4 s31396 0) p31396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u118 (R u104 Z2888 104) 118) 120)
  have u116 := (R u120 (R u118 (R u104 Z2897 104) 118) 120)
  have u128 := (R u120 (R u118 (R u104 Z2899 104) 118) 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s31396 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,Z7587,(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R Z5073 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 (R u24 Z1623 24) 32),Z6102,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R Z2670 u56 56),Z6756,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z159,Z4140,(R Z7816 u116 116),Z159⟩,⟨Z967,(R (R (R Z5330 u86 86) u90 90) u100 100),Z967,Z967⟩,⟨(R Z2002 u40 40),Z6231,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3082,Z6902,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z344 79),(R Z4414 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1179 u88 88) u119 119),(R Z5525 u90 90),(R (R Z1179 u88 88) u119 119),(R (R Z1179 u88 88) u119 119)⟩,⟨(R Z2214 u44 44),Z6446,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3324,Z7044,Z3324,Z3324⟩⟩,⟨⟨(R Z588 u44 44),(R Z4770 u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1398,Z5980,Z1398,Z1398⟩,⟨Z2393,Z6588,Z2393,Z2393⟩,⟨Z3596,Z7221,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,Z7651,(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R Z5110 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6132,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2920 49),(R Z6790 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4216 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z985,(R Z5355 u86 86),Z985,Z985⟩,⟨Z2105,Z6272,Z2105,Z2105⟩,⟨(R u127 Z3152 127),Z6936,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4500,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1260,(R Z5575 u90 90),Z1260,Z1260⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6482 u116 116),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3412,Z7107,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z659 79),Z4806,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1418,Z6007,Z1418,Z1418⟩,⟨(R (R Z2475 u40 40) u44 44),Z6660,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3649,Z7247,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3996 u90 90),Z7706,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5201 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),Z6166,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2978,Z6838,Z2978,Z2978⟩⟩,⟨⟨Z244,(R Z4284 u86 86),Z244,Z244⟩,⟨Z1025,(R Z5396 u86 86),Z1025,Z1025⟩,⟨Z2142,Z6312,Z2142,Z2142⟩,⟨(R u118 Z3208 118),Z6981,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z475,Z4660,Z475,Z475⟩,⟨Z1298,(R Z5779 u100 100),Z1298,Z1298⟩,⟨Z2341,Z6519,Z2341,Z2341⟩,⟨Z3463,Z7131,Z3463,Z3463⟩⟩,⟨⟨Z696,(R Z4917 u76 76),Z696,Z696⟩,⟨Z1491,Z6036,Z1491,Z1491⟩,⟨(R u113 Z2532 113),Z6713,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3703,(R Z7287 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4068 u76 76) u90 90),Z7755,(R u1 Z100 1)⟩,⟨Z935,(R Z5269 u100 100),Z935,Z935⟩,⟨Z1897,Z6198,Z1897,Z1897⟩,⟨(R (R Z3016 u90 90) u114 114),Z6870,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4344,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1078 24),(R Z5424 u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2169,Z6408,Z2169,Z2169⟩,⟨(R u127 Z3256 127),(R Z7006 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4736 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1366 u31 31),(R Z5943 u116 116),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2361,Z6555,Z2361,Z2361⟩,⟨Z3524,Z7178,Z3524,Z3524⟩⟩,⟨⟨Z716,(R (R Z4950 u76 76) u86 86),Z716,Z716⟩,⟨(R u32 Z1514 32),Z6068,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2596 49),Z6736,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3759,Z7387,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3848,Z7611,(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R (R Z5078 u86 86) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6107,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z6763,Z2700,Z2700⟩⟩,⟨⟨Z164,Z4164,(R Z7850 u116 116),Z164⟩,⟨Z972,(R (R Z5335 u86 86) u90 90),Z972,Z972⟩,⟨(R Z2029 u119 119),Z6244,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z3096 u44 44),Z6907,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4432 u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R (R Z5544 u90 90) u100 100),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 Z2223 108),Z6454,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3351,(R Z7050 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z618,Z4782,Z618,Z618⟩,⟨Z1402,Z5986,Z1402,Z1402⟩,⟨(R Z2398 u102 102),Z6598,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3616,Z7228,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z7674,(R u65 Z32 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z5128 u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1770,Z6138,Z1770,Z1770⟩,⟨(R u113 Z2940 113),Z6817,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4240,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z989 24),(R Z5362 u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2110,(R Z6282 u116 116),Z2110,Z2110⟩,⟨(R u127 Z3163 127),(R Z6943 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4568 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1285 u90 90),(R Z5582 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,Z6492,Z2300,Z2300⟩,⟨Z3432,Z7112,Z3432,Z3432⟩⟩,⟨⟨Z676,(R Z4818 u90 90),Z676,Z676⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6016,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6670,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3661,Z7253,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R Z7727 u116 116),(R u65 Z65 65)⟩,⟨Z886,(R Z5206 u86 86),Z886,Z886⟩,⟨Z1822,Z6174,Z1822,Z1822⟩,⟨Z2986,Z6844,Z2986,Z2986⟩⟩,⟨⟨(R u38 Z256 38),(R Z4296 u86 86),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1044,(R Z5401 u86 86),Z1044,Z1044⟩,⟨Z2146,Z6320,Z2146,Z2146⟩,⟨(R u118 Z3220 118),Z6986,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z483,Z4680,Z483,Z483⟩,⟨Z1302,Z5824,Z1302,Z1302⟩,⟨Z2345,Z6531,Z2345,Z2345⟩,⟨Z3489,(R Z7142 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z704,(R Z4924 u76 76),Z704,Z704⟩,⟨Z1496,Z6043,Z1496,Z1496⟩,⟨(R u113 Z2536 113),Z6720,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3716,(R Z7329 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4092 u76 76),Z7765,(R u65 Z117 65)⟩,⟨Z948,(R (R Z5313 u86 86) u90 90),Z948,Z948⟩,⟨(R Z1919 u102 102),Z6203,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z3025 63),(R Z6882 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4364,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1087 24),(R Z5467 u100 100),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u108 Z2174 108),Z6414,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R u127 (R Z3263 u119 119) 127) u128 128),Z7015,(R (R u127 (R Z3263 u119 119) 127) u128 128),(R (R u127 (R Z3263 u119 119) 127) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4747 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1376,Z5956,Z1376,Z1376⟩,⟨(R u38 Z2365 38),(R Z6560 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3553,(R Z7185 u116 116),Z3553,Z3553⟩⟩,⟨⟨Z720,(R (R (R Z4969 u76 76) u90 90) u100 100),Z720,Z720⟩,⟨Z1520,Z6078,Z1520,Z1520⟩,⟨(R u49 Z2610 49),Z6740,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3763,Z7434,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7639,(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R Z5084 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6119,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6776 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z179,Z4188,Z179,Z179⟩,⟨(R u24 Z976 24),(R Z5340 u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6252,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u108 Z3107 108),Z6913,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u104 Z392 104),Z4452,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R (R Z5549 u90 90) u100 100),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2241,Z6459,Z2241,Z2241⟩,⟨Z3359,Z7067,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4789 u86 86) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1406 32),Z5992,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6615,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3632,(R Z7235 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3976 u76 76),Z7688,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R Z5156 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1787,Z6147,Z1787,Z1787⟩,⟨(R u113 Z2952 113),Z6825,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4260 u86 86) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1004,(R (R Z5378 u86 86) u100 100),Z1004,Z1004⟩,⟨Z2125,Z6291,Z2125,Z2125⟩,⟨Z3175,Z6970,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z449 65),(R Z4584 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1290,Z5636,Z1290,Z1290⟩,⟨Z2319,Z6498,Z2319,Z2319⟩,⟨Z3439,Z7118,Z3439,Z3439⟩⟩,⟨⟨Z683,(R Z4825 u90 90),Z683,Z683⟩,⟨Z1447,Z6026,Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z6691 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3670,Z7264,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4036,Z7735,(R u65 Z69 65)⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),Z5218,(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6186,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2991,Z6850,Z2991,Z2991⟩⟩,⟨⟨(R u38 Z267 38),(R Z4308 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1063,(R Z5407 u86 86),Z1063,Z1063⟩,⟨Z2156,Z6336,Z2156,Z2156⟩,⟨(R Z3226 u128 128),Z6992,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z503,Z4704,Z503,Z503⟩,⟨Z1306,Z5841,Z1306,Z1306⟩,⟨Z2351,Z6536,Z2351,Z2351⟩,⟨Z3496,Z7151,Z3496,Z3496⟩⟩,⟨⟨Z708,(R (R Z4939 u76 76) u86 86),Z708,Z708⟩,⟨(R u32 Z1501 32),Z6056,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2543 49),Z6725,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3724,Z7353,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4104 u76 76),(R Z7791 u116 116),(R u65 Z128 65)⟩,⟨Z952,(R Z5319 u86 86),Z952,Z952⟩,⟨(R u38 Z1929 38),Z6212,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z3050 127),Z6890,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4376 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1129,(R Z5509 u90 90),Z1129,Z1129⟩,⟨(R u108 Z2178 108),Z6426,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3270 63),(R Z7031 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4754 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1389,Z5962,Z1389,Z1389⟩,⟨Z2377,Z6570,Z2377,Z2377⟩,⟨Z3560,Z7192,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4977 u76 76) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6087,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R (R Z2645 u116 116) u119 119),Z6747,(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,⟨Z3771,(R Z7441 u116 116),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,Z7644,(R u65 Z24 65)⟩,⟨Z758,Z5090,Z758,Z758⟩,⟨Z1712,Z6126,Z1712,Z1712⟩,⟨(R u120 (R u118 Z2781 118) 120),Z6782,(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4192 u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z981 24),(R Z5348 u86 86),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2090,Z6259,Z2090,Z2090⟩,⟨(R u63 Z3127 63),Z6921,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,(R Z4476 u100 100),Z406,Z406⟩,⟨Z1247,(R Z5567 u90 90),Z1247,Z1247⟩,⟨(R u108 Z2280 108),Z6470,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3392,Z7097,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z648 79),(R Z4795 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1411 32),Z5998,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6626,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3641,Z7240,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3986 u86 86),(R Z7694 u116 116),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5195 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,Z6156,Z1808,Z1808⟩,⟨(R u113 Z2958 113),Z6830,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4268 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1020 u116 116),(R Z5391 u86 86),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2134,Z6306,Z2134,Z2134⟩,⟨(R Z3199 u54 54),Z6974,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z460,Z4644,Z460,Z460⟩,⟨Z1294,(R Z5768 u100 100),Z1294,Z1294⟩,⟨Z2330,Z6504,Z2330,Z2330⟩,⟨Z3455,(R Z7125 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z690,(R Z4862 u100 100),Z690,Z690⟩,⟨Z1478,Z6031,Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z6700,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3684,Z7271,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4058 u76 76) u86 86),Z7742,(R u1 Z89 1)⟩,⟨Z917,(R Z5230 u90 90),Z917,Z917⟩,⟨(R u38 Z1875 38),Z6192,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z3003,Z6857,Z3003,Z3003⟩⟩,⟨⟨(R Z294 u86 86),Z4320,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1072 u86 86),(R Z5414 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2165 108),Z6348,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3241 63),(R Z6998 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4732,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1343,Z5856,Z1343,Z1343⟩,⟨(R u38 Z2357 38),Z6546,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3506,Z7169,Z3506,Z3506⟩⟩,⟨⟨Z712,(R (R Z4945 u76 76) u86 86),Z712,Z712⟩,⟨Z1510,Z6063,Z1510,Z1510⟩,⟨(R u49 Z2550 49),Z6731,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3739,(R Z7374 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z150,(R Z4126 u86 86),(R Z7805 u116 116),Z150⟩,⟨Z963,(R Z5325 u86 86),Z963,Z963⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),(R Z6222 u116 116),(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,⟨(R u127 Z3061 127),Z6897,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4396 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1155 u31 31),(R Z5517 u90 90),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2182,Z6436,Z2182,Z2182⟩,⟨Z3318,Z7040,Z3318,Z3318⟩⟩,⟨⟨Z576,Z4766,Z576,Z576⟩,⟨Z1394,Z5968,Z1394,Z1394⟩,⟨Z2384,Z6579,Z2384,Z2384⟩,⟨Z3579,Z7215,Z3579,Z3579⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5001 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6092 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2661,Z6752,Z2661,Z2661⟩,⟨Z3794,Z7567,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3842,Z7596,(R u1 Z4 1)⟩,⟨(R u79 Z746 79),(R (R Z5074 u86 86) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 (R u24 Z1624 24) 32),Z6103,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨Z2671,Z6758,Z2671,Z2671⟩⟩,⟨⟨Z160,Z4142,(R Z7837 u116 116),Z160⟩,⟨Z969,(R (R Z5332 u86 86) u90 90),Z969,Z969⟩,⟨(R u104 Z2004 104),Z6232,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3086,Z6904,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z346 79),(R Z4416 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1180 u88 88) u119 119),(R Z5528 u90 90),(R (R Z1180 u88 88) u119 119),(R (R Z1180 u88 88) u119 119)⟩,⟨(R u108 Z2217 108),Z6448,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3325,Z7045,Z3325,Z3325⟩⟩,⟨⟨(R Z589 u44 44),(R Z4774 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 Z1399 32),Z5982,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2395 u102 102),(R Z6590 u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3613,(R Z7224 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,Z7656,(R u65 Z29 65)⟩,⟨(R u15 Z763 15),(R Z5111 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6134,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u49 Z2921 49),Z6792,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4224,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z986,(R Z5356 u86 86),Z986,Z986⟩,⟨Z2107,Z6278,Z2107,Z2107⟩,⟨(R u127 Z3153 127),Z6937,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4512,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1273,(R Z5577 u90 90),Z1273,Z1273⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6483 u116 116),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3417,Z7108,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),Z4809,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1429,Z6008,Z1429,Z1429⟩,⟨(R Z2477 u44 44),(R Z6662 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3651,Z7248,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4000,Z7711,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5202 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),Z6168,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2980,Z6839,Z2980,Z2980⟩⟩,⟨⟨Z247,(R Z4288 u86 86),Z247,Z247⟩,⟨Z1037,(R Z5397 u86 86),Z1037,Z1037⟩,⟨Z2143,Z6314,Z2143,Z2143⟩,⟨Z3209,Z6982,Z3209,Z3209⟩⟩,⟨⟨Z478,Z4668,Z478,Z478⟩,⟨Z1299,(R Z5782 u100 100),Z1299,Z1299⟩,⟨Z2342,Z6520,Z2342,Z2342⟩,⟨Z3465,Z7133,Z3465,Z3465⟩⟩,⟨⟨Z697,(R (R Z4921 u76 76) u86 86),Z697,Z697⟩,⟨Z1492,Z6038,Z1492,Z1492⟩,⟨(R u113 Z2533 113),Z6714,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3704,Z7289,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4072 u76 76),(R Z7756 u116 116),(R u1 Z104 1)⟩,⟨Z939,(R Z5271 u100 100),Z939,Z939⟩,⟨Z1911,Z6199,Z1911,Z1911⟩,⟨(R (R Z3017 u90 90) u114 114),Z6873,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4350,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 Z1079 24),(R Z5429 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2171,Z6410,Z2171,Z2171⟩,⟨(R u127 Z3258 127),Z7010,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4737 u76 76) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1369,Z5951,Z1369,Z1369⟩,⟨(R u38 Z2362 38),Z6556,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3525,Z7180,Z3525,Z3525⟩⟩,⟨⟨Z717,(R (R Z4951 u76 76) u86 86),Z717,Z717⟩,⟨(R u32 Z1515 32),Z6070,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2597 49),Z6737,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3760,(R Z7396 u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3849,(R Z7631 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R Z5080 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6108,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z6764,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z165,Z4172,Z165,Z165⟩,⟨Z973,(R (R Z5336 u86 86) u90 90),Z973,Z973⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6246,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R Z3097 u44 44),Z6908,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z375 u40 40),Z4440,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R Z5545 u90 90) u100 100),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u108 Z2224 108),Z6455,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3352,Z7052,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z621 15),(R Z4784 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1403,Z5988,Z1403,Z1403⟩,⟨(R Z2400 u102 102),Z6599,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3618,Z7229,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,Z7677,(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z5134,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1774,Z6139,Z1774,Z1774⟩,⟨(R u113 Z2943 113),Z6818,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4254 u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z990,(R (R Z5374 u86 86) u100 100),Z990,Z990⟩,⟨Z2112,(R Z6283 u116 116),Z2112,Z2112⟩,⟨(R u127 Z3164 127),Z6945,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4572 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1286 u90 90),(R Z5583 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2302,Z6494,Z2302,Z2302⟩,⟨Z3434,Z7114,Z3434,Z3434⟩⟩,⟨⟨Z677,(R Z4819 u90 90),Z677,Z677⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6018 u116 116),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),Z6671,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3663,(R Z7254 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4024,Z7729,(R u65 Z66 65)⟩,⟨Z887,(R Z5207 u86 86),Z887,Z887⟩,⟨Z1828,Z6176,Z1828,Z1828⟩,⟨Z2987,(R Z6845 u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u38 Z257 38),(R Z4298 u86 86),(R u38 Z257 38),(R u38 Z257 38)⟩,⟨Z1045,(R Z5402 u86 86),Z1045,Z1045⟩,⟨Z2153,Z6326,Z2153,Z2153⟩,⟨(R u118 Z3221 118),Z6988,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z484,Z4688,Z484,Z484⟩,⟨Z1303,Z5828,Z1303,Z1303⟩,⟨Z2347,Z6532,Z2347,Z2347⟩,⟨Z3491,Z7144,Z3491,Z3491⟩⟩,⟨⟨Z705,(R Z4935 u76 76),Z705,Z705⟩,⟨Z1497,Z6050,Z1497,Z1497⟩,⟨(R u113 Z2537 113),Z6721,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3718,(R Z7340 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4096 u76 76),(R Z7767 u116 116),(R u65 Z118 65)⟩,⟨Z949,(R Z5314 u86 86),Z949,Z949⟩,⟨(R Z1920 u102 102),Z6204,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3037 63),Z6884,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4366,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1088 24),(R Z5469 u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 Z2175 108),Z6416,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3265 63),Z7023,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4749 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1382,Z5958,Z1382,Z1382⟩,⟨(R u38 Z2366 38),Z6566,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3555,Z7189,Z3555,Z3555⟩⟩,⟨⟨Z721,(R (R Z4972 u76 76) u90 90),Z721,Z721⟩,⟨Z1536,Z6079,Z1536,Z1536⟩,⟨(R u113 Z2634 113),Z6742,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3764,Z7435,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7640 u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R Z5086 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6120,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),Z6778,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4189 u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z977 24),(R (R Z5342 u86 86) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6254,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u108 Z3113 108),(R Z6914 u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u104 Z394 104),Z4456,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R u24 Z1205 24) u56 56),(R (R Z5550 u90 90) u100 100),(R (R u24 Z1205 24) u56 56),(R (R u24 Z1205 24) u56 56)⟩,⟨(R u108 Z2269 108),Z6460,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3372,Z7070,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z645 79),(R Z4792 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1407 32),Z5994,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6616,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3633,Z7237,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3978,Z7689,(R u1 Z38 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z5186,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1788,Z6148,Z1788,Z1788⟩,⟨(R u113 Z2953 113),(R Z6826 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4262 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1010,(R (R Z5380 u86 86) u100 100),Z1010,Z1010⟩,⟨Z2130,Z6292,Z2130,Z2130⟩,⟨Z3177,Z6971,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z450 65),Z4624,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1291,(R Z5671 u100 100),Z1291,Z1291⟩,⟨Z2326,Z6499,Z2326,Z2326⟩,⟨Z3451,Z7119,Z3451,Z3451⟩⟩,⟨⟨Z684,Z4836,Z684,Z684⟩,⟨Z1452,Z6027,Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R Z6692 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3672,Z7266,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,Z7737,(R u65 Z70 65)⟩,⟨(R (R Z913 u86 86) u114 114),Z5221,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1871,Z6187,Z1871,Z1871⟩,⟨Z2992,Z6852,Z2992,Z2992⟩⟩,⟨⟨Z268,(R Z4312 u86 86),Z268,Z268⟩,⟨Z1064,(R Z5408 u86 86),Z1064,Z1064⟩,⟨(R Z2162 u44 44),(R Z6338 u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3233 63),Z6993,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4708,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1307,Z5843,Z1307,Z1307⟩,⟨Z2352,Z6538,Z2352,Z2352⟩,⟨Z3498,Z7159,Z3498,Z3498⟩⟩,⟨⟨Z709,(R (R Z4940 u76 76) u86 86),Z709,Z709⟩,⟨(R u32 Z1502 32),Z6058,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2544 49),Z6727,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3733,(R Z7359 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4108 u76 76),Z7793,(R u65 Z129 65)⟩,⟨Z953,(R Z5320 u86 86),Z953,Z953⟩,⟨(R u38 Z1931 38),Z6218,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z3051 127),Z6891,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4384 u90 90) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1130 24),(R (R Z5511 u90 90) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2179,Z6428,Z2179,Z2179⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7033,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4758 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1390,Z5963,Z1390,Z1390⟩,⟨Z2378,Z6571,Z2378,Z2378⟩,⟨Z3572,Z7193,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4981 u76 76) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6088,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2655,Z6748,Z2655,Z2655⟩,⟨Z3773,Z7444,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,Z7646,(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z5102 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1723 38),Z6128,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),Z6783,(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4196,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z982 24),(R Z5350 u86 86),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2095,Z6260,Z2095,Z2095⟩,⟨(R u63 Z3128 63),(R Z6929 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4484,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1248,(R Z5568 u90 90),Z1248,Z1248⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6472,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3393,Z7098,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z656 79),(R Z4797 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1412 32),Z5999,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6627,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3642,Z7242,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3988 u86 86),Z7696,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5196 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,(R Z6158 u116 116),Z1809,Z1809⟩,⟨Z2961,Z6833,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4274 u86 86) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5392 u86 86),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2135,Z6308,Z2135,Z2135⟩,⟨Z3200,Z6976,Z3200,Z3200⟩⟩,⟨⟨Z462,Z4652,Z462,Z462⟩,⟨Z1295,(R Z5769 u100 100),Z1295,Z1295⟩,⟨Z2338,Z6510,Z2338,Z2338⟩,⟨Z3456,Z7127,Z3456,Z3456⟩⟩,⟨⟨Z691,(R Z4864 u100 100),Z691,Z691⟩,⟨Z1480,Z6032,Z1480,Z1480⟩,⟨(R u49 Z2524 49),(R Z6706 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3697,Z7279,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4060 u76 76) u86 86),Z7744,(R u1 Z90 1)⟩,⟨Z922,(R Z5233 u90 90),Z922,Z922⟩,⟨(R u38 Z1879 38),Z6194,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z3012 u114 114),Z6859,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R Z295 u102 102),Z4322,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1074 u86 86),(R Z5417 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2166 108),Z6402,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7000,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4733 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1355,Z5859,Z1355,Z1355⟩,⟨Z2358,Z6547,Z2358,Z2358⟩,⟨Z3517,(R Z7171 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z713,(R (R Z4946 u76 76) u86 86),Z713,Z713⟩,⟨(R u32 Z1511 32),Z6064,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2551 49),Z6732,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3741,Z7376,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z155,(R Z4128 u86 86),Z7807,Z155⟩,⟨Z964,(R Z5326 u86 86),Z964,Z964⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),(R Z6223 u116 116),(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u127 Z3062 127),(R Z6898 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4400 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1167,(R Z5519 u90 90),Z1167,Z1167⟩,⟨Z2187,(R Z6438 u116 116),Z2187,Z2187⟩,⟨Z3319,Z7041,Z3319,Z3319⟩⟩,⟨⟨Z579,Z4767,Z579,Z579⟩,⟨(R u32 Z1395 32),Z5970,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2386,Z6580,Z2386,Z2386⟩,⟨Z3585,Z7216,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z742 79),(R Z5043 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6098,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2667,Z6753,Z2667,Z2667⟩,⟨Z3799,Z7577,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3843,Z7604,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R Z5075 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6104,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2672 u56 56),Z6760,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z161,(R Z4152 u100 100),Z7839,Z161⟩,⟨Z970,(R (R Z5333 u86 86) u90 90),Z970,Z970⟩,⟨(R u104 Z2007 104),Z6236,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3094 u44 44),Z6905,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z349,(R Z4420 u90 90),Z349,Z349⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5531 u90 90),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 Z2218 108),Z6450,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3327,Z7047,Z3327,Z3327⟩⟩,⟨⟨(R Z590 u44 44),Z4777,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1400 32),Z5983,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2396 u102 102),(R Z6591 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3614,Z7226,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R Z7657 u116 116),(R u65 Z30 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z5113 u90 90),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6135,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2930 49),Z6814,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4228,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z987 24),(R Z5359 u86 86),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2108,Z6279,Z2108,Z2108⟩,⟨(R u127 Z3154 127),Z6940,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4560 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1282 u90 90),(R Z5579 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6490,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3418,Z7109,Z3418,Z3418⟩⟩,⟨⟨Z669,Z4811,Z669,Z669⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6014,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6663 u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3654,Z7249,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,Z7719,(R u65 Z63 65)⟩,⟨Z864,(R Z5203 u86 86),Z864,Z864⟩,⟨Z1817,Z6170,Z1817,Z1817⟩,⟨Z2981,Z6840,Z2981,Z2981⟩⟩,⟨⟨(R u38 Z251 38),(R Z4292 u86 86),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1038,(R Z5398 u86 86),Z1038,Z1038⟩,⟨Z2144,Z6316,Z2144,Z2144⟩,⟨(R u118 Z3211 118),Z6983,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z481,Z4672,Z481,Z481⟩,⟨Z1300,(R Z5785 u100 100),Z1300,Z1300⟩,⟨Z2343,(R Z6522 u116 116),Z2343,Z2343⟩,⟨Z3467,(R Z7134 u116 116),Z3467,Z3467⟩⟩,⟨⟨Z702,(R Z4922 u76 76),Z702,Z702⟩,⟨Z1493,Z6040,Z1493,Z1493⟩,⟨(R u113 Z2534 113),Z6716,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3706,(R Z7291 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4076 u76 76),Z7758,(R u65 Z115 65)⟩,⟨Z940,(R Z5275 u100 100),Z940,Z940⟩,⟨Z1912,Z6200,Z1912,Z1912⟩,⟨Z3018,(R Z6878 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z300,Z4354,Z300,Z300⟩,⟨Z1081,(R Z5430 u90 90),Z1081,Z1081⟩,⟨Z2172,Z6411,Z2172,Z2172⟩,⟨(R u127 Z3259 127),Z7012,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4738 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1371,Z5954,Z1371,Z1371⟩,⟨(R u38 Z2363 38),(R Z6558 u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3536,Z7182,Z3536,Z3536⟩⟩,⟨⟨Z718,(R (R Z4956 u76 76) u100 100),Z718,Z718⟩,⟨(R u32 Z1516 32),Z6071,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2598 49),Z6738,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3761,Z7412,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z7633,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R Z5081 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6110,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6767,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z167,Z4176,Z167,Z167⟩,⟨Z974,(R (R Z5338 u86 86) u90 90),Z974,Z974⟩,⟨(R u104 Z2065 104),Z6248,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u108 Z3100 108),Z6909,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u104 Z383 104),Z4444,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R (R Z5546 u90 90) u100 100),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u108 Z2225 108),Z6456,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3355,Z7056,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4785 u86 86) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1404,Z5990,Z1404,Z1404⟩,⟨Z2401,Z6600,Z2401,Z2401⟩,⟨Z3619,Z7232,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,(R Z3934 u100 100),(R Z7682 u116 116),Z35⟩,⟨(R u32 (R u15 Z768 15) 32),Z5136,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1785,Z6140,Z1785,Z1785⟩,⟨(R u113 Z2946 113),Z6819,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4256 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z998,(R (R Z5375 u86 86) u100 100),Z998,Z998⟩,⟨Z2116,(R Z6284 u116 116),Z2116,Z2116⟩,⟨(R u127 Z3165 127),Z6960,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4574 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1287,Z5591,Z1287,Z1287⟩,⟨Z2313,Z6495,Z2313,Z2313⟩,⟨Z3436,(R Z7115 u116 116),Z3436,Z3436⟩⟩,⟨⟨Z678,(R Z4821 u90 90),Z678,Z678⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6019 u116 116),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2510 49),Z6672,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3665,Z7256,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4028,(R Z7731 u116 116),(R u65 Z67 65)⟩,⟨Z888,(R Z5212 u100 100),Z888,Z888⟩,⟨Z1834,Z6182,Z1834,Z1834⟩,⟨Z2989,Z6847,Z2989,Z2989⟩⟩,⟨⟨(R u38 Z262 38),(R Z4300 u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1046,(R Z5404 u86 86),Z1046,Z1046⟩,⟨Z2154,Z6327,Z2154,Z2154⟩,⟨Z3222,(R Z6989 u116 116),Z3222,Z3222⟩⟩,⟨⟨Z485,Z4692,Z485,Z485⟩,⟨Z1304,Z5831,Z1304,Z1304⟩,⟨Z2348,Z6534,Z2348,Z2348⟩,⟨Z3493,Z7146,Z3493,Z3493⟩⟩,⟨⟨Z706,(R (R Z4937 u76 76) u86 86),Z706,Z706⟩,⟨Z1499,Z6052,Z1499,Z1499⟩,⟨(R u113 Z2538 113),Z6722,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3719,Z7345,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4098 u76 76),Z7772,(R u65 Z126 65)⟩,⟨Z950,(R Z5315 u86 86),Z950,Z950⟩,⟨(R Z1922 u102 102),Z6210,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3045 127),Z6886,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4372 u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1090 24),(R Z5472 u100 100),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u108 Z2176 108),Z6418,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3267 63),(R Z7024 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4751,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1387,Z5959,Z1387,Z1387⟩,⟨(R u38 Z2368 38),Z6567,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3557,Z7190,Z3557,Z3557⟩⟩,⟨⟨Z722,(R (R Z4973 u76 76) u90 90),Z722,Z722⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z6080,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2635 113),Z6744,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3765,Z7436,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,Z7642,(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R Z5087 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6122,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z6780,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4190 u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z978,(R Z5345 u86 86),Z978,Z978⟩,⟨Z2083,Z6255,Z2083,Z2083⟩,⟨(R (R Z3119 u116 116) u128 128),Z6916,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u104 Z397 104),Z4464,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1235,(R Z5561 u90 90),Z1235,Z1235⟩,⟨(R u108 Z2271 108),Z6463,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3375,Z7071,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z646 79),(R Z4793 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1408,Z5995,Z1408,Z1408⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6619 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3637,Z7238,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3980,Z7691,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5193 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1789,Z6154,Z1789,Z1789⟩,⟨(R u113 Z2955 113),Z6828,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4264 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5381 u86 86) u100 100),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2131,Z6298,Z2131,Z2131⟩,⟨Z3196,Z6972,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z452 65),Z4628,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1292,Z5688,Z1292,Z1292⟩,⟨Z2327,Z6500,Z2327,Z2327⟩,⟨Z3452,Z7120,Z3452,Z3452⟩⟩,⟨⟨Z688,Z4848,Z688,Z688⟩,⟨(R Z1470 u31 31),Z6028,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2516 49),Z6698,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3680,Z7268,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4052 u76 76),(R Z7738 u116 116),(R u65 Z71 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z5222 u90 90),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u38 Z1873 38),Z6188,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2994,(R Z6853 u116 116),Z2994,Z2994⟩⟩,⟨⟨Z275,(R Z4314 u90 90),Z275,Z275⟩,⟨(R Z1070 u86 86),(R Z5411 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2163 108),Z6346,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3237 63),Z6995,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4716,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1308,Z5845,Z1308,Z1308⟩,⟨(R u38 Z2353 38),Z6539,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3500,Z7162,Z3500,Z3500⟩⟩,⟨⟨Z710,(R (R (R Z4942 u76 76) u86 86) u100 100),Z710,Z710⟩,⟨(R u32 Z1503 32),Z6060,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2545 49),(R Z6728 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3735,Z7361,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4116 u76 76),(R Z7795 u116 116),(R u65 Z130 65)⟩,⟨Z960,(R Z5322 u86 86),Z960,Z960⟩,⟨(R u38 Z1933 38),Z6219,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z3056 127),Z6893,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4389 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1135 24),(R Z5514 u90 90),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2180,Z6434,Z2180,Z2180⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7035 u116 116),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4761,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1392,Z5964,Z1392,Z1392⟩,⟨Z2380,Z6572,Z2380,Z2380⟩,⟨Z3575,(R Z7199 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z731 15),(R Z4987 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6090 u116 116),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2656,Z6749,Z2656,Z2656⟩,⟨Z3774,(R Z7450 u116 116),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,Z7648,(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R Z5103 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1736,Z6130,Z1736,Z1736⟩,⟨(R u63 Z2826 63),Z6784,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4200 u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z983 24),(R Z5351 u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2099,Z6264,Z2099,Z2099⟩,⟨(R u63 Z3140 63),Z6934,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4488,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1256,(R Z5571 u90 90),Z1256,Z1256⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6478,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3395,(R Z7104 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z657 79),(R Z4798 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1413 32),Z6000,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6628,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3644,Z7244,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3990,Z7701,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5198 u86 86) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1812 u100 100),(R Z6159 u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2965,Z6835,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4276 u86 86) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5393 u86 86),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2136,Z6310,Z2136,Z2136⟩,⟨(R Z3201 u54 54),Z6978,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z471,Z4656,Z471,Z471⟩,⟨Z1296,(R Z5770 u100 100),Z1296,Z1296⟩,⟨Z2339,Z6512,Z2339,Z2339⟩,⟨Z3458,Z7128,Z3458,Z3458⟩⟩,⟨⟨Z694,Z4876,Z694,Z694⟩,⟨Z1481,Z6034,Z1481,Z1481⟩,⟨(R u113 Z2530 113),(R Z6707 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3699,(R Z7280 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4062 u76 76),(R Z7745 u116 116),(R u1 Z91 1)⟩,⟨Z927,Z5241,Z927,Z927⟩,⟨(R u38 Z1880 38),Z6195,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z6860 u116 116),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4332 u100 100),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1075,(R Z5418 u90 90),Z1075,Z1075⟩,⟨Z2167,Z6404,Z2167,Z2167⟩,⟨(R u127 Z3253 127),Z7001,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4734 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1363 u31 31),Z5879,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u38 Z2359 38),Z6548,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3519,Z7176,Z3519,Z3519⟩⟩,⟨⟨Z714,(R (R Z4947 u76 76) u86 86),Z714,Z714⟩,⟨(R u32 Z1512 32),Z6066,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2594,Z6733,Z2594,Z2594⟩,⟨Z3756,Z7384,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z156,Z4130,(R Z7812 u116 116),Z156⟩,⟨Z965,(R (R Z5327 u86 86) u90 90),Z965,Z965⟩,⟨Z1977,(R Z6224 u116 116),Z1977,Z1977⟩,⟨(R u127 Z3063 127),Z6900,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4404 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R Z5520 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,(R Z6439 u116 116),Z2189,Z2189⟩,⟨Z3320,Z7042,Z3320,Z3320⟩⟩,⟨⟨Z586,(R Z4768 u86 86),Z586,Z586⟩,⟨Z1396,Z5972,Z1396,Z1396⟩,⟨Z2387,Z6586,Z2387,Z2387⟩,⟨Z3589,Z7217,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z743 79),(R Z5052 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6099,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u56 56),Z6754,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3800,Z7578,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3847,Z7608,(R u1 Z7 1)⟩,⟨(R u79 Z748 79),(R Z5076 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1659,Z6106,Z1659,Z1659⟩,⟨(R Z2673 u56 56),(R Z6761 u116 116),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z162,Z4160,(R Z7841 u116 116),Z162⟩,⟨(R u24 Z971 24),(R (R Z5334 u86 86) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u104 Z2010 104),Z6242,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3095 u44 44),Z6906,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z353,Z4424,Z353,Z353⟩,⟨(R u24 Z1185 24),(R (R Z5543 u90 90) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 Z2219 108),Z6452,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3328,Z7049,Z3328,Z3328⟩⟩,⟨⟨(R Z591 u44 44),Z4780,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1401 32),Z5984,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2397,(R Z6592 u116 116),Z2397,Z2397⟩,⟨Z3615,Z7227,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,Z7663,(R u65 Z31 65)⟩,⟨(R u15 Z765 15),(R Z5114 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,Z6136,Z1765,Z1765⟩,⟨(R u49 Z2932 49),(R Z6815 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4232,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z988 24),(R Z5361 u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2109,Z6280,Z2109,Z2109⟩,⟨(R u127 Z3162 127),Z6942,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4562 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1283 u90 90),(R Z5580 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,Z6491,Z2295,Z2295⟩,⟨Z3420,Z7110,Z3420,Z3420⟩⟩,⟨⟨Z671,(R Z4813 u90 90),Z671,Z671⟩,⟨(R (R Z1442 u90 90) u96 96),Z6015,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6664 u116 116),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3656,Z7251,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4012 u100 100),(R Z7720 u116 116),(R u65 Z64 65)⟩,⟨Z885,(R Z5204 u86 86),Z885,Z885⟩,⟨Z1821,Z6172,Z1821,Z1821⟩,⟨Z2984,Z6842,Z2984,Z2984⟩⟩,⟨⟨Z255,(R Z4294 u86 86),Z255,Z255⟩,⟨Z1039,(R Z5399 u86 86),Z1039,Z1039⟩,⟨Z2145,Z6318,Z2145,Z2145⟩,⟨(R u118 Z3212 118),Z6984,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z482,Z4676,Z482,Z482⟩,⟨Z1301,Z5819,Z1301,Z1301⟩,⟨Z2344,Z6530,Z2344,Z2344⟩,⟨Z3488,Z7136,Z3488,Z3488⟩⟩,⟨⟨Z703,(R (R Z4923 u76 76) u90 90),Z703,Z703⟩,⟨Z1495,Z6042,Z1495,Z1495⟩,⟨(R u113 Z2535 113),Z6719,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3713,Z7296,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4084 u76 76) u100 100),(R Z7763 u116 116),(R u65 Z116 65)⟩,⟨Z941,Z5285,Z941,Z941⟩,⟨(R Z1918 u102 102),Z6202,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z3024 63),Z6880,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4356,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1082,Z5436,Z1082,Z1082⟩,⟨(R u108 Z2173 108),Z6412,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3262 127),(R Z7013 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4744 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1375,Z5955,Z1375,Z1375⟩,⟨Z2364,(R Z6559 u116 116),Z2364,Z2364⟩,⟨Z3547,Z7184,Z3547,Z3547⟩⟩,⟨⟨Z719,(R (R Z4966 u76 76) u90 90),Z719,Z719⟩,⟨Z1519,Z6072,Z1519,Z1519⟩,⟨(R u49 Z2607 49),Z6739,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3762,Z7423,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z7634,(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R Z5082 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6118,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6768,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z173,Z4184,Z173,Z173⟩,⟨(R u24 Z975 24),(R (R Z5339 u86 86) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u120 (R u104 Z2066 104) 120),Z6250,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨Z3101,Z6911,Z3101,Z3101⟩⟩,⟨⟨(R u104 Z386 104),Z4448,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R (R Z5547 u90 90) u100 100),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2229,Z6458,Z2229,Z2229⟩,⟨Z3357,Z7057,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z632 15),(R Z4786 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u32 Z1405 32),Z5991,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6607,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3620,Z7234,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3942,Z7684,(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R Z5153 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1786,Z6146,Z1786,Z1786⟩,⟨(R u113 Z2947 113),Z6820,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4258 u86 86) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z999,(R (R Z5377 u86 86) u100 100),Z999,Z999⟩,⟨Z2122,Z6290,Z2122,Z2122⟩,⟨(R u127 Z3166 127),Z6965,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4576 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1289,(R Z5610 u100 100),Z1289,Z1289⟩,⟨Z2318,Z6496,Z2318,Z2318⟩,⟨Z3437,Z7117,Z3437,Z3437⟩⟩,⟨⟨Z682,(R Z4824 u90 90),Z682,Z682⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6020 u116 116),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2511 49),(R Z6690 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3666,(R Z7262 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,Z7733,(R u65 Z68 65)⟩,⟨Z889,Z5215,Z889,Z889⟩,⟨(R (R Z1840 u40 40) u44 44),Z6184,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2990,Z6848,Z2990,Z2990⟩⟩,⟨⟨(R u38 Z263 38),(R Z4306 u86 86),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1048,(R Z5406 u86 86),Z1048,Z1048⟩,⟨Z2155,Z6334,Z2155,Z2155⟩,⟨(R u118 Z3223 118),Z6991,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z492,Z4696,Z492,Z492⟩,⟨Z1305,Z5839,Z1305,Z1305⟩,⟨(R u38 Z2350 38),Z6535,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3495,Z7148,Z3495,Z3495⟩⟩,⟨⟨Z707,(R (R (R Z4938 u76 76) u86 86) u90 90),Z707,Z707⟩,⟨Z1500,Z6054,Z1500,Z1500⟩,⟨(R (R u113 Z2540 113) u114 114),Z6723,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3722,(R Z7350 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4100 u76 76),(R Z7773 u116 116),(R u65 Z127 65)⟩,⟨Z951,(R (R Z5317 u86 86) u100 100),Z951,Z951⟩,⟨Z1923,Z6211,Z1923,Z1923⟩,⟨(R u127 Z3049 127),Z6889,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4374 u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1093,Z5489,Z1093,Z1093⟩,⟨(R u108 Z2177 108),Z6420,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7026,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4752 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1388,Z5960,Z1388,Z1388⟩,⟨Z2375,Z6568,Z2375,Z2375⟩,⟨Z3559,Z7191,Z3559,Z3559⟩⟩,⟨⟨Z723,(R (R Z4975 u76 76) u90 90),Z723,Z723⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6086,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2636 113),(R Z6745 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3767,Z7440,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7643,(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R Z5088 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6124,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z6781,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4191 u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z980,(R Z5346 u86 86),Z980,Z980⟩,⟨Z2084,Z6256,Z2084,Z2084⟩,⟨Z3124,Z6917,Z3124,Z3124⟩⟩,⟨⟨(R Z400 u88 88),Z4468,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1236,(R Z5564 u90 90),Z1236,Z1236⟩,⟨(R u108 Z2274 108),Z6464,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3378,Z7096,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z647 79),(R Z4794 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1410,Z5996,Z1410,Z1410⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6620 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3639,Z7239,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3984,Z7693,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5194 u86 86) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1791,Z6155,Z1791,Z1791⟩,⟨(R u113 Z2956 113),Z6829,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4266 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5390 u86 86),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2133,Z6302,Z2133,Z2133⟩,⟨(R Z3198 u54 54),Z6973,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z459,Z4636,Z459,Z459⟩,⟨Z1293,(R Z5761 u100 100),Z1293,Z1293⟩,⟨Z2329,Z6503,Z2329,Z2329⟩,⟨Z3454,Z7124,Z3454,Z3454⟩⟩,⟨⟨Z689,(R Z4861 u100 100),Z689,Z689⟩,⟨(R Z1471 u31 31),Z6030,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2517 49),Z6699,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3683,(R Z7269 u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z88,(R Z4056 u76 76),Z7740,Z88⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z5228 u90 90),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u38 Z1874 38),Z6190,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2997,Z6855,Z2997,Z2997⟩⟩,⟨⟨Z284,(R Z4316 u90 90),Z284,Z284⟩,⟨(R Z1071 u86 86),(R Z5413 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2164 108),Z6347,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3239 63),Z6997,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4720,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1341,Z5853,Z1341,Z1341⟩,⟨(R u38 Z2356 38),Z6540,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3505,(R Z7167 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z711,(R (R Z4944 u76 76) u86 86),Z711,Z711⟩,⟨(R u32 Z1504 32),Z6062,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2549 49),Z6730,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3737,(R Z7367 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,(R Z4120 u76 76),Z7804,Z141⟩,⟨Z961,(R Z5323 u86 86),Z961,Z961⟩,⟨(R u38 Z1942 38),Z6220,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3057 127),Z6895,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4392 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1141,(R Z5515 u90 90),Z1141,Z1141⟩,⟨Z2181,Z6435,Z2181,Z2181⟩,⟨Z3317,Z7038,Z3317,Z3317⟩⟩,⟨⟨Z567,Z4764,Z567,Z567⟩,⟨Z1393,Z5966,Z1393,Z1393⟩,⟨Z2381,Z6578,Z2381,Z2381⟩,⟨Z3578,Z7201,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z735 15),(R Z4989 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z6091 u116 116),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨Z2657,Z6751,Z2657,Z2657⟩,⟨Z3793,(R Z7458 u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7649 u116 116),(R u65 Z27 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R Z5105 u90 90) u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z6131,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2912,Z6789,Z2912,Z2912⟩⟩,⟨⟨Z194,Z4204,Z194,Z194⟩,⟨Z984,(R (R Z5353 u86 86) u100 100),Z984,Z984⟩,⟨Z2104,Z6270,Z2104,Z2104⟩,⟨(R u127 Z3151 127),Z6935,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4496,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1259,(R Z5573 u90 90),Z1259,Z1259⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6480,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3397,Z7106,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z658 79),(R Z4803 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1414,Z6006,Z1414,Z1414⟩,⟨Z2454,Z6659,Z2454,Z2454⟩,⟨Z3645,(R Z7245 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3992,(R Z7702 u116 116),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5200 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),(R Z6160 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2977,(R Z6836 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z239 65),(R Z4282 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1023,(R Z5395 u86 86),Z1023,Z1023⟩,⟨Z2141,Z6311,Z2141,Z2141⟩,⟨(R Z3203 u54 54),(R Z6979 u116 116),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z472,Z4658,Z472,Z472⟩,⟨Z1297,(R Z5775 u100 100),Z1297,Z1297⟩,⟨Z2340,Z6518,Z2340,Z2340⟩,⟨Z3460,Z7129,Z3460,Z3460⟩⟩,⟨⟨Z695,(R (R Z4905 u76 76) u86 86),Z695,Z695⟩,⟨Z1482,Z6035,Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z6708 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3701,Z7282,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4064 u76 76),Z7747,(R u1 Z92 1)⟩,⟨Z934,Z5245,Z934,Z934⟩,⟨Z1891,Z6196,Z1891,Z1891⟩,⟨(R (R Z3015 u90 90) u114 114),Z6862,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4338,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1077 24),(R Z5419 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2168,Z6406,Z2168,Z2168⟩,⟨(R u127 Z3255 127),Z7005,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z512,(R (R Z4735 u76 76) u86 86),Z512,Z512⟩,⟨(R Z1364 u31 31),Z5915,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2360,Z6554,Z2360,Z2360⟩,⟨Z3521,Z7177,Z3521,Z3521⟩⟩,⟨⟨Z715,(R (R Z4948 u76 76) u86 86),Z715,Z715⟩,⟨(R u32 Z1513 32),Z6067,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2595 49),Z6735,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3758,(R Z7385 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z158,(R Z4136 u90 90),Z7814,Z158⟩,⟨Z966,(R (R Z5328 u86 86) u90 90),Z966,Z966⟩,⟨(R Z2001 u40 40),Z6230,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3071,Z6901,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),(R Z4408 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z5522 u90 90) u100 100),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R Z2212 u44 44),(R Z6440 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3323,Z7043,Z3323,Z3323⟩⟩,⟨⟨(R Z587 u44 44),Z4769,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1397,Z5978,Z1397,Z1397⟩,⟨Z2390,Z6587,Z2390,Z2390⟩,⟨Z3591,Z7218,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z744 79),(R Z5057 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z6100,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R Z2669 u56 56),Z6755,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3823,Z7580,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31396 ok31396)

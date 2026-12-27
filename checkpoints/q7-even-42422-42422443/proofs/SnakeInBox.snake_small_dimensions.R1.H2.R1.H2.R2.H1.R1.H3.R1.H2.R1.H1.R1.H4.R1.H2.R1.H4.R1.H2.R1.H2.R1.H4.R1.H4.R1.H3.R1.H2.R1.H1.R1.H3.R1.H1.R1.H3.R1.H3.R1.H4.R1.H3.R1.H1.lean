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
private def s26867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 2751782921) (lf 8264916056523206393896) (lf 2751782921) (lf 2751782921)) (node (lf 131405532717255) (lf 1004423674323501094) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 990873289130475540) (lf 16175194319) (lf 16175194319))) (node (node (lf 1138699) (lf 878304193461829676) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 8265123224305089069100) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206611) (lf 114356457824336) (lf 134705007206611) (lf 134705007206611)) (node (lf 1693423836756623476) (lf 7231952437086679138354) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1237139) (lf 756690501989793808) (lf 1237139) (lf 1237139)) (node (lf 11584825526706189451290) (lf 136355548954736) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 68725718605853) (lf 7305739390291907379208) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 9002947964452679057476) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 1080977167783411728) (lf 1269903) (lf 1269903)) (node (lf 43435608825863) (lf 107764957872140) (lf 43435608825863) (lf 43435608825863)) (node (lf 8929278100447367282850) (lf 945857082320945164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211569))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 828755251310133384) (lf 119858042454056) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843434513) (lf 105015306715186) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 8117396144929766834212) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 1597512) (lf 1171471) (lf 1171471)) (node (lf 925713) (lf 138550143057966) (lf 925713) (lf 925713)) (node (lf 12618104422856248672278) (lf 738665108095467528) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 945853785531105330) (lf 2056315) (lf 2056315))) (node (node (lf 1319049) (lf 1080956277062172688) (lf 1319049) (lf 1319049)) (node (lf 9224227824150620029082) (lf 9150593983432754987092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 8117513223126915891208) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034785) (lf 936859780415881290) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319069) (lf 1117015860944044048) (lf 1319069) (lf 1319069)) (node (lf 1477224663142154248) (lf 12818677772) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 6912794663) (lf 936857579513495564) (lf 6912794663) (lf 6912794663)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 286736) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 7822203208151649861676) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 909834889686761540) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 909817291930681380) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 82209907356971112272592904) (lf 1116999922186387510) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8929061901273685835922) (lf 116560447045686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2040021) (lf 7305577260705321746440) (lf 2040021) (lf 2040021)) (node (lf 68727329366109) (lf 7674737348549831868472) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 95662343831568) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198956) (lf 1004403881100640264) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843297) (lf 81371108376588) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 10773348923200854310916) (lf 9297933718055750565916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7315529803) (lf 81371108990996) (lf 7315529803) (lf 7315529803)) (node (lf 16712081577) (lf 1098993765584617484) (lf 16712081577) (lf 16712081577)) (lf 3391821))) (node (node (node (lf 11208417415) (lf 878297596123529256) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723173) (lf 8855256905078282829868) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206034056095482002) (lf 990900782491205702) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 8117459196424061763622) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1008922871206674467) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 117661569302606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 6567788562548890320904) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975676) (lf 8117504244514963456060) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 846764701413228692) (lf 16643981328) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1614019) (lf 122605478772748) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 891803990382395404) (lf 942181) (lf 942181)) (lf 3359007)) (node (node (lf 100617059377319) (lf 8043744272225569259548) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315431437) (lf 1004423674189283364) (lf 7315431437) (lf 7315431437)) (node (lf 1126030764498567338) (lf 828743702544842772) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 95668786282536) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297806) (lf 1099000915765919782) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 6789149506826970382372) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 878301994572759086) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 9150666019036560490540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482325) (lf 115455969452114) (lf 16443482325) (lf 16443482325)) (node (lf 1693423836756607032) (lf 7674728338052042227762) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 12282159251) (lf 954848888546885648) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 8265123232001670463546) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402717) (lf 8117414143935113560072) (lf 8389402717) (lf 8389402717)) (node (lf 2023663) (lf 990899677409542212) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 1080980466318344208) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 108858027065356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693605) (lf 882808885621522444) (lf 7315693605) (lf 7315693605)) (lf 3359031))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 7896026211044618059816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7584096337) (lf 1004411580903374904) (lf 7584096337) (lf 7584096337)) (node (lf 16846332147) (lf 7305793448880598712356) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 14631329882) (lf 5301985295) (lf 5301985295)) (node (lf 11289668611578869858322) (lf 1008901980485648430) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14430134423) (lf 846751500762972168) (lf 14430134423) (lf 14430134423)) (node (lf 16980599027) (lf 7231970454783723536440) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 11543085072) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 8855419057754612645974) (lf 4094124077) (lf 4094124077)) (node (lf 1008927827197329564) (lf 9003001974662858768392) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050873) (lf 990902975944425546) (lf 17249050873) (lf 17249050873))) (node (node (lf 319523) (lf 1135043453861691408) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 134148203995148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892519) (lf 1098987168514752524) (lf 1892519) (lf 1892519)) (lf 3195205))) (node (node (node (lf 882795696851320965) (lf 13086818320) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 7315234859) (lf 9297942734051098345516) (lf 7315234859) (lf 7315234859)) (node (lf 102157552558725185994768402) (lf 936856481008582724) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641320661) (lf 8117513238520078680100) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570256915) (lf 1135014320964337722) (lf 5570256915) (lf 5570256915)) (node (lf 65424767508531) (lf 136351656640566) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398278219) (lf 8117233999950018412552) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 8117513249515194957880) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18143888187405) (lf 1080959575597105168) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 1004410478170505224) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095471648) (lf 846766893925957644) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293449)) (node (node (lf 8412490009117514285188) (lf 116558702215196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5033730061) (lf 860288694903832612) (lf 5033730061) (lf 5033730061)) (node (lf 136354878750888) (lf 6125057704176870785044) (lf 136354878750888) (lf 136354878750888)) (lf 3457359))) (node (node (node (lf 1122313) (lf 107213658587176) (lf 1122313) (lf 1122313)) (node (lf 103365704237220) (lf 1080958476085690412) (lf 103365704237220) (lf 103365704237220)) (node (lf 51132995624981) (lf 122608834936902) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798679) (lf 1098969576329019430) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243039678052057092) (lf 1135023667417153620) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 3825655849) (lf 119860995244116) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029609626) (lf 7674593206973476683784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204125884) (lf 7748524331441874059332) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 990895282651873428) (lf 1008906378532012048) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1613893) (lf 91265840758796) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 882798990016725004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260709)) (node (node (lf 127004935774343) (lf 8265123215508996046876) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124504285802430476) (lf 1098968476817285156) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584194605) (lf 7674728321559367811092) (lf 7584194605) (lf 7584194605)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 8264925063722461151272) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465225) (lf 1004423674591936554) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 7231889378995314442276) (lf 1974385) (lf 1974385))) (node (node (lf 909820593553129611) (lf 963877534318641198) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 925743) (lf 102266258800686) (lf 925743) (lf 925743)) (node (lf 16443416725) (lf 120953527591004) (lf 16443416725) (lf 16443416725)) (node (lf 16712130745) (lf 9002893911361545863218) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429905047) (lf 774711497837576208) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 1080987063388209224) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241820701) (lf 8117450172732132589576) (lf 6241820701) (lf 6241820701)) (node (lf 1958079) (lf 8117504250012521594950) (lf 1958079) (lf 1958079))) (node (node (lf 8191210140627507527822) (lf 1008923970718318608) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 122609103093772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007269) (lf 990895278289027084) (lf 2007269) (lf 2007269)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431499) (lf 8265096200508301541416) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843385361) (lf 101162318291000) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880243) (lf 8117450188125295378468) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 16644333688) (lf 13892706439) (lf 13892706439)) (node (lf 102816619585683) (lf 9150548926545760272430) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 990866690986311688) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 9002857885863061717048) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 954857684640038928) (lf 6107389979) (lf 6107389979)) (node (lf 4094009373) (lf 105012487356424) (lf 4094009373) (lf 4094009373)) (node (lf 794719) (lf 828743699054886924) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 945870278205522000) (lf 17248952545) (lf 17248952545))) (node (node (lf 1368227) (lf 7822176177757792567324) (lf 1368227) (lf 1368227)) (node (lf 129207314768011) (lf 1004403881905946644) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577781927) (lf 111057922768908) (lf 16577781927) (lf 16577781927)) (lf 3162439))) (node (node (node (lf 4765048839) (lf 119859854393360) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 113261241024556) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953392339) (lf 1004423676336767044) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 1098968476817391652) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013707411) (lf 136352529055816) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 138550948364346) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 6789140484234552836104) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 9003002001051137835064) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569869) (lf 12482723856) (lf 51131384569869) (lf 51131384569869)) (node (lf 466977) (lf 105012488142856) (lf 466977) (lf 466977)) (node (lf 15101304993) (lf 936838887815544844) (lf 15101304993) (lf 15101304993)) (lf 3293453)) (node (node (lf 30239724216359) (lf 138548935098396) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241787973) (lf 882795693293994020) (lf 6241787973) (lf 6241787973)) (node (lf 7449976939) (lf 738671709997269012) (lf 7449976939) (lf 7449976939)) (lf 3277139))) (node (node (node (lf 40134926016521) (lf 981891932425502760) (lf 40134926016521) (lf 40134926016521)) (node (lf 103365704237220) (lf 8265069181109560524844) (lf 103365704237220) (lf 103365704237220)) (node (lf 64327672045637) (lf 990902975072010314) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 7674728333653995716650) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408787) (lf 1008926176385433690) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058262908968) (lf 138552693194836) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 6510321755) (lf 8117333079141820743688) (lf 6510321755) (lf 6510321755)) (node (lf 1007727) (lf 7674755369545411149892) (lf 1007727) (lf 1007727))) (node (node (lf 221207) (lf 113254932742160) (lf 221207) (lf 221207)) (node (lf 97926681115941660810297348) (lf 122606955347980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 936846584397053964) (lf 1876163) (lf 1876163)) (lf 3211559)) (node (node (lf 8486285992611741450374) (lf 94569274638376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 860288695038050342) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 9002893894868871446548) (lf 1957999) (lf 1957999)) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 11274879016) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412361) (lf 882803389875388466) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194321) (lf 6936804524210208047140) (lf 16175194321) (lf 16175194321))) (node (node (lf 1946296333) (lf 1116999921649516590) (lf 1946296333) (lf 1946296333)) (node (lf 368657) (lf 117659421818926) (lf 368657) (lf 368657)) (node (lf 134704470204565) (lf 134153237332076) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114361) (lf 909824988512075826) (lf 16712114361) (lf 16712114361))) (node (node (lf 1319061) (lf 92363808899088) (lf 1319061) (lf 1319061)) (node (lf 138001260109979) (lf 9298122896727891165262) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766869) (lf 909801898767892488) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067569) (lf 9003002008747719229510) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830173) (lf 1008926169741606928) (lf 6509830173) (lf 6509830173)) (node (lf 40136939708425) (lf 122609640030220) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 945863679390810124) (lf 16443547813) (lf 16443547813)) (lf 3522875))) (node (node (node (lf 4630683653) (lf 107213658325008) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695816810658) (lf 9298140890235679752232) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16107839694) (lf 105015977803836) (lf 16107839694) (lf 16107839694)) (node (lf 9224480056519836713138) (lf 7748524313849688014884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973577) (lf 927848737836482614) (lf 1140973577) (lf 1140973577)) (node (lf 837769598262853778) (lf 9150666020136072118318) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843415) (lf 6124985639985762959368) (lf 1843415) (lf 1843415)) (node (lf 16846119099) (lf 7748515317645549535288) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 1116987273641295888) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021037) (lf 860277697908342792) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843423) (lf 909808493555515404) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 990907373990936658) (lf 3195139) (lf 3195139))) (node (node (lf 10773096719422698307588) (lf 94568469331996) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1053962173196812426) (lf 909808494965243924) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16711999657) (lf 114356457701388) (lf 16711999657) (lf 16711999657)) (lf 3424585))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (node (lf 4094009357) (lf 131952938975276) (lf 4094009357) (lf 4094009357)) (node (lf 8929206034056162730178) (lf 1098986074036666436) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982863572) (lf 828753598149492774) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013756563) (lf 1008919579315667022) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 15033172040) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139035) (lf 7748371176069194350600) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719037) (lf 882808888305942588) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730843) (lf 14362001424) (lf 121508719730843) (lf 121508719730843)) (node (lf 565315) (lf 1098953083654496264) (lf 565315) (lf 565315)) (node (lf 15101206689) (lf 1098968476816801804) (lf 15101206689) (lf 15101206689)) (lf 3293461)) (node (node (lf 88858040197222780681601030) (lf 1116978477548503068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6241787917) (lf 909817291058266148) (lf 6241787917) (lf 6241787917)) (node (lf 16040943787) (lf 6936804515414115024916) (lf 16040943787) (lf 16040943787)) (lf 3408215))) (node (node (node (lf 9740205152083120300036) (lf 1135014319756378152) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7449468971) (lf 8855392013067104190508) (lf 7449468971) (lf 7449468971)) (node (lf 14832804051) (lf 122609103372362) (lf 14832804051) (lf 14832804051)) (node (lf 16577781943) (lf 936842188229836842) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 1080987068958376032) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475176) (lf 136354072559706) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605909) (lf 8117369107938839773192) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 9002920942854914785348) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 131948912115728) (lf 1319055) (lf 1319055)) (node (lf 1026937276495052932) (lf 105015708942348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 882806686598234124) (lf 1892515) (lf 1892515)) (lf 3162411)) (node (node (lf 2751782949) (lf 7600833269868454576168) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300559) (lf 1004410480183771174) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 8117504222524730900500) (lf 7449731119) (lf 7449731119)) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 8855211866882985787432) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813078204559) (lf 105014501408806) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 9003001981259928535060) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885787659) (lf 1080958479508570156) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 9298140892434703007788) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785941) (lf 1098992666073096272) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259515448) (lf 7231970451485188653106) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237127) (lf 774704900767711248) (lf 1237127) (lf 1237127)) (node (lf 11585104750433446281258) (lf 138554572243056) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6510321749) (lf 7674674271766769500168) (lf 6510321749) (lf 6510321749)) (node (lf 2056431) (lf 8117513256112264724548) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 1117005965339246608) (lf 1564827) (lf 1564827)) (node (lf 56630687899719) (lf 107758515421196) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 990893079265738764) (lf 1876069) (lf 1876069)) (lf 3244337))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 123156577386536) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 882810542673657912) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 828752498637864996) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 13826023502) (lf 3154255887) (lf 3154255887)) (node (lf 11216124825265393434640) (lf 8855256906177794457646) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 12618104422856248573974) (lf 747672307484426248) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615707) (lf 990889781804892210) (lf 8389615707) (lf 8389615707))) (node (node (lf 1515681) (lf 1116985074618007568) (lf 1515681) (lf 1515681)) (node (lf 9224227824150619963546) (lf 9298167936022699835476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218653) (lf 945830695786921992) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056889) (lf 9002947967751213940810) (lf 1056889) (lf 1056889))) (node (node (lf 15100813469) (lf 1135030259721961488) (lf 15100813469) (lf 15100813469)) (node (lf 1477224663142137864) (lf 7248535564) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1958119) (lf 945864778902454284) (lf 1958119) (lf 1958119)) (lf 3506497))) (node (node (node (lf 11074183301) (lf 1597456) (lf 11074183301) (lf 11074183301)) (node (lf 3020251173) (lf 8264925065921484406828) (lf 3020251173) (lf 3020251173)) (node (lf 50033618231379) (lf 909834883244310596) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 8117504231320823922724) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1204243) (lf 1135014320695902262) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 2040033) (lf 7453151213295266594824) (lf 2040033) (lf 2040033)) (node (lf 68727329366077) (lf 891813888537444408) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698373275) (lf 927837185984806928) (lf 14698373275) (lf 14698373275)) (node (lf 138551150198940) (lf 860290892048072712) (lf 138551150198940) (lf 138551150198940)) (node (lf 12987084341976450695248) (lf 1098959680723648524) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3457287)) (node (node (lf 95119098552453) (lf 95667980976156) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436432397) (lf 122605479493652) (lf 5436432397) (lf 5436432397)) (node (lf 136355549855972) (lf 120953527566348) (lf 136355549855972) (lf 136355549855972)) (lf 3457357))) (node (node (node (lf 13355901063) (lf 13087604776) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 9297978762848117375020) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1004423676470984774) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 8117504232420335550502) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243008891726479364) (lf 1008922877850550356) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651826838) (lf 123159127523406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 6789149491433807593480) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345000124) (lf 990895279363031100) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990879889489084564) (lf 16912449552) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630403) (lf 105014366601228) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 936839987327189004) (lf 876647) (lf 876647)) (lf 3178789)) (node (node (lf 96218610196615) (lf 8265105201110486532124) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315628045) (lf 105014367191076) (lf 7315628045) (lf 7315628045)) (node (lf 7584194667) (lf 9002839851673342902292) (lf 7584194667) (lf 7584194667)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 3825541129) (lf 6715398561528040243240) (lf 3825541129) (lf 3825541129)) (node (lf 8781650092566125265038) (lf 860288695306485802) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911023) (lf 7231871364596804927524) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 878304193596047406) (lf 11476885643) (lf 11476885643)) (node (lf 385069) (lf 9298239971626505338924) (lf 385069) (lf 385069)) (node (lf 14832803989) (lf 122609640243282) (lf 14832803989) (lf 14832803989)) (node (lf 16712130805) (lf 7748515314347014651954) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429642899) (lf 1008892084880637968) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 1008919572671742024) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321693) (lf 846751503984590856) (lf 6510321693) (lf 6510321693)) (node (lf 2023647) (lf 9003002007648207601732) (lf 2023647) (lf 2023647))) (node (node (lf 1826967) (lf 1117009263874179088) (lf 1826967) (lf 1826967)) (node (lf 118211393151111) (lf 122608834625548) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852564549) (lf 891816085010481164) (lf 7852564549) (lf 7852564549)) (lf 3408183))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 102816082665643) (lf 1008898681950765096) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223377) (lf 909832140437930040) (lf 6510223377) (lf 6510223377)) (node (lf 16443662547) (lf 7453367401470543560740) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 15033983072) (lf 11745222795) (lf 11745222795)) (node (lf 11289920815357227327522) (lf 1116988373153153070) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16577650887) (lf 882780298318807048) (lf 16577650887) (lf 16577650887)) (node (lf 16980599019) (lf 7305757431078695960632) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 819749693805658128) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 9298140915524447191126) (lf 4094124061) (lf 4094124061)) (node (lf 9298167940976811344028) (lf 1098953083654602760) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050865) (lf 9003002010946742485066) (lf 17249050865) (lf 17249050865))) (node (node (lf 352291) (lf 6346436651858344083484) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 134155384815628) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911047) (lf 936859778536783884) (lf 16040911047) (lf 16040911047)) (lf 3260741))) (node (node (node (lf 1105927) (lf 113262784528400) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 100067101294636) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438002440724053245970) (lf 945863680263340100) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 9002956954059747770404) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570453523) (lf 119859854393416) (lf 5570453523) (lf 5570453523)) (node (lf 11437512781245968695318) (lf 116560715481146) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 104576584825608357357961242) (lf 666607518889443336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 945857084065988664) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 1116988373152940048) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 1004413776705437704) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450596896) (lf 882795691481792524) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326217)) (node (node (lf 1026913085091496068) (lf 123155772080156) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7315628107) (lf 1004403882979688484) (lf 7315628107) (lf 7315628107)) (node (lf 136355549855912) (lf 7231862348601457147924) (lf 136355549855912) (lf 136355549855912)) (lf 3490127))) (node (node (node (lf 40133315338247) (lf 927848736896958504) (lf 40133315338247) (lf 40133315338247)) (node (lf 103365704237220) (lf 1135001672419442732) (lf 103365704237220) (lf 103365704237220)) (node (lf 64327135158341) (lf 1098987168514957382) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 7231925411090868355114) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046450943836164) (lf 1008923977362178134) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8120639543) (lf 123159530176596) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956382669815962) (lf 747672312182259720) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 8117459212916736180292) (lf 1056891) (lf 1056891))) (node (node (lf 990895282853224596) (lf 1080963973643681808) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 5704851525) (lf 122606686879756) (lf 5704851525) (lf 5704851525)) (node (lf 1892581) (lf 936842186350477324) (lf 1892581) (lf 1892581)) (lf 3309861)) (node (node (lf 100617059360903) (lf 9298140883638609985564) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 1099000915631702052) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 7748515297854340235284) (lf 8389501029) (lf 8389501029)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 8855220874082240544808) (lf 11342766245) (lf 11342766245)) (node (lf 6510223439) (lf 105014769844266) (lf 6510223439) (lf 6510223439)) (node (lf 8657969261) (lf 765702103854563364) (lf 8657969261) (lf 8657969261))) (node (node (lf 1946263563) (lf 981891932828155950) (lf 1946263563) (lf 1946263563)) (node (lf 7583686673) (lf 11677532206) (lf 7583686673) (lf 7583686673)) (node (lf 134705007206597) (lf 122610311331932) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249018101) (lf 8117459203021131530290) (lf 17249018101) (lf 17249018101))) (node (node (lf 1237141) (lf 783718697226534928) (lf 1237141) (lf 1237141)) (node (lf 138001394393243) (lf 1117015860944044104) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369885) (lf 882780301003620360) (lf 8389369885) (lf 8389369885)) (node (lf 9445859000902036996286) (lf 936857581392625734) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1318945) (lf 1080981565829988368) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 114355585286156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876165) (lf 103361341259788) (lf 1876165) (lf 1876165)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 129205167038635) (lf 8855392010868080934952) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353743) (lf 1099000916973879352) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846315731) (lf 882795694166409252) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 16643981379) (lf 13892968591) (lf 13892968591)) (node (lf 133603213631667) (lf 9150566940944269787182) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101255893) (lf 74774038544392) (lf 15101255893) (lf 15101255893)) (node (lf 16846315707) (lf 7305793459875714990136) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 981879282806915088) (lf 10537361555) (lf 10537361555)) (node (lf 8389107757) (lf 74773166129160) (lf 8389107757) (lf 8389107757)) (node (lf 778331) (lf 846758097832804364) (lf 778331) (lf 778331)) (node (lf 1157563659344281824) (lf 990906274479308880) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1400995) (lf 8043537106642709839900) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 882786897200971796) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15503777959) (lf 1098989367538040844) (lf 15503777959) (lf 15503777959)) (lf 3211591))) (node (node (node (lf 79187223900077411688054791) (lf 123158389325840) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 4094009381) (lf 117659287601196) (lf 4094009381) (lf 4094009381)) (node (lf 133605361361107) (lf 107764958199876) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 7231925408891845099558) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161191059) (lf 954876383787122766) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 13825065032) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 7231862342004387381256) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245757) (lf 1098979471933669432) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280076) (lf 589840) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056825) (lf 74774039224328) (lf 1056825) (lf 1056825)) (node (lf 141302345474257) (lf 945846087204503564) (lf 141302345474257) (lf 141302345474257)) (lf 3457297)) (node (node (lf 30239724199943) (lf 819740898920677404) (lf 30239724199943) (lf 30239724199943)) (node (lf 7315529797) (lf 1004410480049553444) (lf 7315529797) (lf 7315529797)) (node (lf 7315742795) (lf 747678909252026388) (lf 7315742795) (lf 7315742795)) (lf 3293523))) (node (node (node (lf 9740061023700435124228) (lf 1008913530189774888) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12617883812) (lf 8855364991469339918380) (lf 12617883812) (lf 12617883812)) (node (lf 51132995510293) (lf 1004423676739420234) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 8117450191423830261802) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312389) (lf 1080983770423492698) (lf 10537312389) (lf 10537312389)) (node (lf 12416639145) (lf 123159664394326) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057755) (lf 765686710691774472) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 7748542345840383574084) (lf 974959) (lf 974959))) (node (node (lf 10551960966120767406094) (lf 116553870278672) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 125358554259650) (lf 105015306240012) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925351) (lf 945853783786012684) (lf 1925351) (lf 1925351)) (lf 3227943)) (node (node (lf 8486322021408760414342) (lf 6715389554328785485864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 860290894061338662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 891794097328144404) (lf 7584211023) (lf 7584211023)) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 113260972589096) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434569) (lf 1004410480989077554) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248952529) (lf 7231952429390097743908) (lf 17248952529) (lf 17248952529))) (node (node (lf 3020038157) (lf 1135014320159031342) (lf 3020038157) (lf 3020038157)) (node (lf 925741) (lf 123156980039726) (lf 925741) (lf 925741)) (node (lf 9003002017000365523092) (lf 134148204101727) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105593) (lf 8117504239017405317170) (lf 2105593) (lf 2105593))) (node (node (lf 1220745) (lf 927833887449874448) (lf 1220745) (lf 1220745)) (node (lf 138001260044443) (lf 8265105231896812109908) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733455517) (lf 8117504215927661133832) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067553) (lf 1098987168515063878) (lf 8658067553) (lf 8658067553))) (node (node (lf 270353) (lf 1117012562409111568) (lf 270353) (lf 270353)) (node (lf 44535120453641) (lf 120959097602060) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 990899676335603724) (lf 15369543845) (lf 15369543845)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 94560953065488) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 9298167911833444024360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131956429430990) (lf 891820491177246788) (lf 131956429430990) (lf 131956429430990)) (node (lf 2007157) (lf 891802893421166628) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 981891933365026870) (lf 1140957193) (lf 1140957193)) (node (lf 1089973376620322978) (lf 9298239972726016966702) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2040023) (lf 6272559592575707807752) (lf 2040023) (lf 2040023)) (node (lf 9298289549712696230074) (lf 8117450199120411656248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 1135001672419213328) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 1004392885984198664) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827035) (lf 936830091722391564) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 9003002015344788996178) (lf 3219847) (lf 3219847))) (node (node (lf 10773348923201055662114) (lf 774704902646890524) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8634058124478159274122) (lf 990873288258060308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081637) (lf 1098992666072973324) (lf 16712081637) (lf 16712081637)) (lf 3457353))) (node (node (node (lf 13355786375) (lf 878304192388087836) (lf 13355786375) (lf 13355786375)) (node (lf 7315365933) (lf 136350985551916) (lf 7315365933) (lf 7315365933)) (node (lf 8043744303020015894674) (lf 1098986069003329604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117027414004498644) (lf 846767996659007526) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161240211) (lf 1080977173353726030) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 16107044936) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855819) (lf 8117306057544056471560) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224522429) (lf 891816087560699964) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506840682645) (lf 14630469648) (lf 121506840682645) (lf 121506840682645)) (node (lf 581699) (lf 1099000913752653832) (lf 581699) (lf 581699)) (node (lf 9445746397716005126304) (lf 828753594659684364) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326229)) (node (node (lf 88859811120685952419553314) (lf 1134992876326420508) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7315529741) (lf 1004418176631062564) (lf 7315529741) (lf 7315529741)) (node (lf 16846250187) (lf 7231952420594004721684) (lf 16846250187) (lf 16846250187)) (lf 3424599))) (node (node (node (lf 11342520455) (lf 783720904101576748) (lf 11342520455) (lf 11342520455)) (node (lf 96218744414351) (lf 9150539918246993887276) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916741) (lf 1098989367538212938) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 990885383758381098) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 1117015865977405536) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 131956428636256) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 801715507710803976) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 7748569367438147846212) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 136347495497744) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 101161445556236) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 891813885987192844) (lf 1990891) (lf 1990891)) (lf 3195179)) (node (node (lf 31338833174565) (lf 7822194198753371848744) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967751) (lf 945860936248999974) (lf 131405666967751) (lf 131405666967751)) (node (lf 110620845065368920025317422) (lf 936830093601931284) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3228003))))) (node (node (node (node (node (lf 155655) (lf 3244399) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 9150359772062875484200) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125297862) (lf 122606687453222) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 1098959680724369428) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 1080971124496269356) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260750) (lf 8855446056262632734764) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319253) (lf 990907373118521426) (lf 134704470319253) (lf 134704470319253)) (node (lf 1693419988264583224) (lf 7305793456577180106802) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1499287) (lf 10469212176) (lf 1499287) (lf 1499287)) (node (lf 11585104750433446281242) (lf 138555109113976) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725987057749) (lf 828737105475076104) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056415) (lf 945863681135755332) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 981901273039798288) (lf 1826971) (lf 1826971)) (node (lf 56630687883271) (lf 122608700391436) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852630117) (lf 101162317971468) (lf 7852630117) (lf 7852630117)) (lf 3162419))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 131952670539816) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583965257) (lf 1004410481391730744) (lf 7583965257) (lf 7583965257)) (node (lf 7718199347) (lf 7231970443788607258660) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 14228676692) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 9150404811357684154414) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 801715503818178568) (lf 14430134471) (lf 14430134471)) (node (lf 8389615675) (lf 9003001997752602951730) (lf 8389615675) (lf 8389615675))) (node (node (lf 1515657) (lf 1134999473395925008) (lf 1515657) (lf 1515657)) (node (lf 9224227823600260169882) (lf 9298276022413756923988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053717661) (lf 9002956938666584981512) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969249) (lf 8117513259410799607882) (lf 8657969249) (lf 8657969249))) (node (node (lf 1843361) (lf 1117024657037197328) (lf 1843361) (lf 1843361)) (node (lf 1663051) (lf 14966161420) (lf 1663051) (lf 1663051)) (node (lf 2023655) (lf 990900775847247884) (lf 2023655) (lf 2023655)) (lf 3522881))) (node (node (node (lf 13221666949) (lf 107214597963792) (lf 13221666949) (lf 13221666949)) (node (lf 4094009387) (lf 8855220876281263800364) (lf 4094009387) (lf 4094009387)) (node (lf 63227757764691) (lf 1004413780731969604) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936101522781798484) (lf 936838889694953508) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3422724115) (lf 107214866546746) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 123157516910646) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354475983060) (lf 7674512142180183867400) (lf 136354475983060) (lf 136354475983060)) (node (lf 68727329235005) (lf 909828287046959160) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8043618171440365453450) (lf 954858784151683088) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135011022429847708) (lf 882810539452432392) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 12986944728738600452128) (lf 765702099425329164) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178761)) (node (node (lf 125905692598437) (lf 9150368772665060474908) (lf 125905692598437) (lf 125905692598437)) (node (lf 6241738821) (lf 860278799299035172) (lf 6241738821) (lf 6241738821)) (node (lf 1117024664420122792) (lf 1098999263142838284) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3359055))) (node (node (node (lf 13356032135) (lf 878301994170105896) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723149) (lf 927836086473392172) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995625029) (lf 108864469827654) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 936839989206581286) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 1080980471888609364) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 131955220676686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 7231871349203642138632) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606779068) (lf 1098981670956924988) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8117414157133615939732) (lf 100060390408208) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 90166329114636) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 91266713174028) (lf 942183) (lf 942183)) (lf 3195173)) (node (node (lf 127005338443943) (lf 8855401011470265925660) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249124504285802479684) (lf 90167202013220) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8389501035) (lf 7305793440084505690132) (lf 8389501035) (lf 8389501035)) (lf 3473755)))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 1138821) (lf 1138821)) (node (lf 10920724715757726105608) (lf 783718698971414568) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8781650092016033906830) (lf 882810541734133802) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 7674593222366639472676) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 107214061240366) (lf 13624369291) (lf 13624369291)) (node (lf 385065) (lf 9298276000423524368428) (lf 385065) (lf 385065)) (node (lf 16443416773) (lf 1098993765584724050) (lf 16443416773) (lf 16443416773)) (node (lf 16712130805) (lf 8117450195821876772914) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159239) (lf 1116978477548142608) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 1008922871206674504) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057693) (lf 7674728314962298044424) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 1098986069003436100) (lf 2023615) (lf 2023615))) (node (node (lf 1564815) (lf 1135023662652096528) (lf 1564815) (lf 1564815)) (node (lf 1035945575865442498) (lf 111063492804620) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564517) (lf 909830483788398604) (lf 7852564517) (lf 7852564517)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 96218878664843) (lf 1116985074618269736) (lf 96218878664843) (lf 96218878664843)) (node (lf 7583965201) (lf 1004418177973239864) (lf 7583965201) (lf 7583965201)) (node (lf 16443662515) (lf 7674728330355460833316) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 16107044899) (lf 13892706443) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 9150512897748741242926) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14430036119) (lf 936823494652559368) (lf 14430036119) (lf 14430036119)) (node (lf 16980599003) (lf 8117414170323392626744) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 94562832187408) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 8855446081551400173658) (lf 8389107771) (lf 8389107771)) (node (lf 1135030266232520860) (lf 738671705165299724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 1098989367538319434) (lf 17249050849) (lf 17249050849))) (node (node (lf 417827) (lf 92369446043676) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 1004392886789505044) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911015) (lf 945866977925742604) (lf 16040911015) (lf 16040911015)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 116561319460880) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 102266124582956) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020455122562727954) (lf 1004418178778546244) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 990882085223497764) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 123158389325896) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968597014) (lf 131953878499386) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584825608357357895706) (lf 9002677715489687502856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 9002956965054864048184) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237020685) (lf 1135002771930857488) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 990896930509520904) (lf 1564847) (lf 1564847)) (node (lf 15101305041) (lf 891802890870751244) (lf 15101305041) (lf 15101305041)) (lf 3178765)) (node (node (lf 1026915284114751620) (lf 131951865233436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6241738765) (lf 860290893927120932) (lf 6241738765) (lf 6241738765)) (node (lf 136355549839528) (lf 7305649324896429572116) (lf 136355549839528) (lf 136355549839528)) (lf 3162451))) (node (node (node (lf 40134925950983) (lf 954870334661230632) (lf 40134925950983) (lf 40134925950983)) (node (lf 11611226276) (lf 7896134299634698403884) (lf 11611226276) (lf 11611226276)) (node (lf 46734814781461) (lf 1099000917913403462) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 7231952432688632627242) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243039678521843716) (lf 1080981571400237142) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 66524279136297) (lf 131955623329876) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 9002758780282980319240) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 891820485607211076) (lf 1056887) (lf 1056887))) (node (node (lf 270359) (lf 1116992771199516688) (lf 270359) (lf 270359)) (node (lf 6778593349) (lf 105014769303564) (lf 6778593349) (lf 6778593349)) (node (lf 1925349) (lf 93465736462348) (lf 1925349) (lf 1925349)) (lf 3326245)) (node (node (lf 6715398561535624495238) (lf 9298167905236374257692) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465414) (lf 860280998456541222) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389500973) (lf 8117450179329202356244) (lf 8389500973) (lf 8389500973)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 100066832859176) (lf 12416524455) (lf 12416524455)) (node (lf 7583965263) (lf 122606955888682) (lf 7583965263) (lf 7583965263)) (node (lf 7584194641) (lf 7231925407792333471780) (lf 7584194641) (lf 7584194641))) (node (node (lf 3020005387) (lf 1008913530592428078) (lf 3020005387) (lf 3020005387)) (node (lf 368681) (lf 113261375242286) (lf 368681) (lf 368681)) (node (lf 121510330671253) (lf 1098999263142862940) (lf 121510330671253) (lf 121510330671253)) (node (lf 2040053) (lf 891810590002561074) (lf 2040053) (lf 2040053))) (node (node (lf 1237129) (lf 11274616848) (lf 1237129) (lf 1237129)) (node (lf 102816351084699) (lf 1135030259721961544) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 9002893888271801679880) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105473) (lf 945864780647383110) (lf 2105473) (lf 2105473))) (node (node (lf 2214830097) (lf 1117010363385823248) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 115461539381260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876133) (lf 909834881834975244) (lf 1876133) (lf 1876133)) (lf 3440955))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 129205167022219) (lf 9298113868637915480104) (lf 129205167022219) (lf 129205167022219)) (node (lf 131956429430990) (lf 882808887433527356) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846315699) (lf 9002893903664964468772) (lf 16846315699) (lf 16846315699))) (node (node (lf 927837190347636870) (lf 16644595832) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 133602945163411) (lf 8855446057362144362542) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711868629) (lf 1098953083653816328) (lf 16711868629) (lf 16711868629)) (node (lf 16846250203) (lf 7453367412465659838520) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 1008900880973791248) (lf 10537361547) (lf 10537361547)) (node (lf 8389107741) (lf 122604673400840) (lf 8389107741) (lf 8389107741)) (node (lf 778327) (lf 882786895388639244) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 9003002014245277368400) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 8264898035527627112476) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 1004410478975811604) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712081639) (lf 945870276460675084) (lf 16712081639) (lf 16712081639)) (lf 3293511))) (node (node (node (lf 9597689991) (lf 131954482479120) (lf 9597689991) (lf 9597689991)) (node (lf 3020201997) (lf 119858310889516) (lf 3020201997) (lf 3020201997)) (node (lf 133605361377491) (lf 107759388057668) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513108) (lf 7231952430489609371686) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013723795) (lf 963883583041880142) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 14227767368) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 7453223270889304653832) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067049149) (lf 7453367414664683094076) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386186389) (lf 13825064976) (lf 103914386186389) (lf 103914386186389)) (node (lf 1441222253529727008) (lf 122604674187272) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 123709890896033) (lf 990882084149297164) (lf 123709890896033) (lf 123709890896033)) (lf 3178773)) (node (node (lf 56628540203047) (lf 954848888547246108) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436383245) (lf 891817740586237988) (lf 5436383245) (lf 5436383245)) (node (lf 7315742763) (lf 7231925398996240449556) (lf 7315742763) (lf 7315742763)) (lf 3342675))) (node (node (node (lf 79791760605864921497911300) (lf 1080971124227833896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 9298086849239174463532) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 111063493083210) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 882798992701292586) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295474325) (lf 1117012567442522202) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 131955757547606) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 7231925392399170682888) (lf 53332555816989) (lf 53332555816989)) (node (lf 14093889000144529899614) (lf 8117477227315245695044) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1319067) (lf 117653516124176) (lf 1319067) (lf 1319067)) (node (lf 116561454579844) (lf 97862910623756) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990887) (lf 1098976173398310924) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 8486322024707295297670) (lf 6862963506918730334248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858300615) (lf 882810541465698342) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449960495) (lf 8117477200926966628372) (lf 7449960495) (lf 7449960495)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 11342749833) (lf 116559507521576) (lf 11342749833) (lf 11342749833)) (node (lf 44535523123217) (lf 1004418177570586674) (lf 44535523123217) (lf 44535523123217)) (node (lf 140753663541456) (lf 7305739405685070168100) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3020136461) (lf 13087719478) (lf 3020136461) (lf 3020136461)) (node (lf 335889) (lf 131953073193006) (lf 335889) (lf 335889)) (node (lf 1761367) (lf 134155384815724) (lf 1761367) (lf 1761367)) (node (lf 17249018041) (lf 936846586276347954) (lf 17249018041) (lf 17249018041))) (node (node (lf 1515669) (lf 954855485616750608) (lf 1515669) (lf 1515669)) (node (lf 7010609527555859234970) (lf 8265123246295321624660) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 936823496532164616) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056893) (lf 7748569370736682729546) (lf 1056893) (lf 1056893))) (node (node (lf 6509830161) (lf 1135026961187029008) (lf 6509830161) (lf 6509830161)) (node (lf 44535120437257) (lf 120952655151116) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 107759387836428) (lf 1892455) (lf 1892455)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 94568939094032) (lf 10000343173) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 95669054717996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131956429430990) (lf 891820484734795844) (lf 131956429430990) (lf 131956429430990)) (node (lf 68727329415253) (lf 9002902910864219226148) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5435957261) (lf 1008913531129298998) (lf 5435957261) (lf 5435957261)) (node (lf 1089971177395601554) (lf 9298276001523035996206) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711950549) (lf 6567707497755597504520) (lf 16711950549) (lf 16711950549)) (node (lf 2072701) (lf 882806689282687032) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 11677319184) (lf 14698111123) (lf 14698111123)) (node (lf 139100905906333) (lf 860278797419986952) (lf 139100905906333) (lf 139100905906333)) (node (lf 1827031) (lf 945837291111350284) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 1098999263142969436) (lf 3260675) (lf 3260675))) (node (node (lf 88255274378863047984037892) (lf 8043555121041219354652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436432453) (lf 1004423673115541524) (lf 5436432453) (lf 5436432453)) (node (lf 16175112361) (lf 990907372917112844) (lf 16175112361) (lf 16175112361)) (lf 3490121))) (node (node (node (lf 11208351879) (lf 1116999920441557020) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 138550008840236) (lf 7315234829) (lf 7315234829)) (node (lf 8929188018558074372242) (lf 1099000917779185732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 7674728331454972461094) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161436819) (lf 1117005970372755534) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 16643981384) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 738665112927502344) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664395965) (lf 8117477222917199183932) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719763613) (lf 15033171984) (lf 121508719763613) (lf 121508719763613)) (node (lf 614467) (lf 105013292728332) (lf 614467) (lf 614467)) (node (lf 843877) (lf 846767993437601804) (lf 843877) (lf 843877)) (lf 3375389)) (node (node (lf 88859811084653856798556166) (lf 8265096193911231774748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315628101) (lf 990896932388569124) (lf 7315628101) (lf 7315628101)) (node (lf 16846250155) (lf 7748461254658811691028) (lf 16846250155) (lf 16846250155)) (lf 3473751))) (node (node (node (lf 11342520453) (lf 11544059948) (lf 11342520453) (lf 11342520453)) (node (lf 131403384971431) (lf 8043744281021662281772) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416787) (lf 990906273606893648) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 1098971775352274986) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659591) (lf 1117024662070427760) (lf 5838659591) (lf 5838659591)) (node (lf 33539064487979) (lf 136354475212896) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369947) (lf 6936804508817045258248) (lf 8389369947) (lf 8389369947)) (node (lf 2105567) (lf 8117504248913009967172) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 138546787188752) (lf 1826977) (lf 1826977)) (node (lf 47834058006599) (lf 105015977410572) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 909828284765110284) (lf 1925315) (lf 1925315)) (lf 3309867)) (node (node (lf 22542605918217) (lf 7895981175048344272936) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858267791) (lf 1004418176765280294) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194347) (lf 8117513229723985657876) (lf 16175194347) (lf 16175194347)) (lf 3260771))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 2751766537) (lf 9297933724652820332584) (lf 2751766537) (lf 2751766537)) (node (lf 8191291231262545068174) (lf 1098983323579875366) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943791) (lf 6567788577942053109796) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 13087653934) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 9298167914032467279916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804037) (lf 1004423677276291154) (lf 14832804037) (lf 14832804037)) (node (lf 1693423836756623416) (lf 7453367409167124955186) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1761431) (lf 85766739034128) (lf 1761431) (lf 1761431)) (node (lf 11585104750433446215706) (lf 1008906378532159542) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332555767837) (lf 7674692286165279014920) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056383) (lf 9002956971651933814852) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 1008922871206674448) (lf 1237135) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 108864469516300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693637) (lf 1098979471933243404) (lf 7315693637) (lf 7315693637)) (lf 3309875))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 136350717116456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416017) (lf 891817741928415288) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 846766897147379748) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239495) (lf 14362894422) (lf 3154239495) (lf 3154239495)) (node (lf 63225878470707) (lf 9150422825756193669166) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577650899) (lf 828737101985054728) (lf 16577650899) (lf 16577650899)) (node (lf 8255135803) (lf 1098976173398786098) (lf 8255135803) (lf 8255135803))) (node (node (lf 828750302433935496) (lf 783720896249823248) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1548349) (lf 8265123247394833252438) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 990866692060708872) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056865) (lf 945866979670638666) (lf 1056865) (lf 1056865))) (node (node (lf 303139) (lf 1135039055815114768) (lf 303139) (lf 303139)) (node (lf 6107553867) (lf 134153237331980) (lf 6107553867) (lf 6107553867)) (node (lf 1892551) (lf 108858899480588) (lf 1892551) (lf 1892551)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 107214866432016) (lf 13221798021) (lf 13221798021)) (node (lf 3020251149) (lf 9150368781461153497132) (lf 3020251149) (lf 3020251149)) (node (lf 102158438020456222141603906) (lf 936856487451033668) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 9002947946860493013028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 1008913531397734458) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796951) (lf 131953610063926) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 7748299118475156291592) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 936849884811231288) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 1008901980485435408) (lf 1286173) (lf 1286173)) (node (lf 138551150084252) (lf 882780300131205128) (lf 138551150084252) (lf 138551150084252)) (node (lf 12987084341976450695200) (lf 828752495148040204) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3211529)) (node (node (lf 1026915284316102818) (lf 102265050841116) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7315480645) (lf 1004400584444756004) (lf 7315480645) (lf 7315480645)) (node (lf 131956832239784) (lf 134148204101644) (lf 131956832239784) (lf 131956832239784)) (lf 3440975))) (node (node (node (lf 7305658333200028598407) (lf 878304193193394216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460059301) (lf 1008900880974020652) (lf 103915460059301) (lf 103915460059301)) (node (lf 64327672045651) (lf 108858899685446) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 990883184735125542) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039678521843730) (lf 1117009268907638868) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1515577) (lf 136353267253326) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 7305658325498614562824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054572732) (lf 7674737355146901635140) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 990895282853224602) (lf 963870381587218448) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1728707) (lf 105014500835340) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 846770192460890124) (lf 942187) (lf 942187)) (lf 3227941)) (node (node (lf 100616656707719) (lf 9298122869240100470812) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249052440094292082700) (lf 1098983323445657636) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8389533805) (lf 7453367392674450538516) (lf 8389533805) (lf 8389533805)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 7822203205952626606120) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712209) (lf 882798991828877354) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 9002758795676143108132) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 954870335063883822) (lf 13624500363) (lf 13624500363)) (node (lf 385041) (lf 100067235512366) (lf 385041) (lf 385041)) (node (lf 14295802005) (lf 120959097733212) (lf 14295802005) (lf 14295802005)) (node (lf 2040055) (lf 882803390747803698) (lf 2040055) (lf 2040055))) (node (node (lf 14429642887) (lf 1134992876326060048) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 1008926169741606984) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369941) (lf 7748515291257270468616) (lf 8389369941) (lf 8389369941)) (node (lf 1958111) (lf 7674755370644922777670) (lf 1958111) (lf 1958111))) (node (node (lf 1826959) (lf 981902372551442448) (lf 1826959) (lf 1826959)) (node (lf 963883583311200390) (lf 111057050353676) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6778560549) (lf 936852081955274764) (lf 6778560549) (lf 6778560549)) (lf 3277113))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 8265069178910537269288) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750363153) (lf 105015709368376) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 7748515306650433257508) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 16107044931) (lf 11745222791) (lf 11745222791)) (node (lf 11289920815357025861650) (lf 8855392014166615818286) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116066455) (lf 945830694041518088) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 846777892263657528) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644171) (lf 927836086473162768) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860061) (lf 9298167939321234718810) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232471708) (lf 801722100888010764) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249018097) (lf 8117513262709334491216) (lf 17249018097) (lf 17249018097))) (node (node (lf 1351843) (lf 756690504137375772) (lf 1351843) (lf 1351843)) (node (lf 129206509461643) (lf 860278798225293332) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577781959) (lf 990902974870536204) (lf 16577781959) (lf 16577781959)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 117660831105040) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723179) (lf 11543314476) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020456222074355730) (lf 990899676537126980) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028053) (lf 9003001990056021557284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10403094675) (lf 131954482479176) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 136351925076026) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 6125057697579801018376) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 990893080339775544) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569877) (lf 12214255632) (lf 51131384569877) (lf 51131384569877)) (node (lf 499769) (lf 1004423672310235144) (lf 499769) (lf 499769)) (node (lf 17248821469) (lf 909817289648668684) (lf 17248821469) (lf 17248821469)) (lf 3260685)) (node (node (lf 1368103) (lf 136349911810076) (lf 1368103) (lf 1368103)) (node (lf 7315480589) (lf 882810541331480612) (lf 7315480589) (lf 7315480589)) (node (lf 1925227) (lf 7674584206371291693076) (lf 1925227) (lf 1925227)) (lf 3195219))) (node (node (node (lf 40133315338245) (lf 963877533915988008) (lf 40133315338245) (lf 40133315338245)) (node (lf 12617883818) (lf 8043708252224643252268) (lf 12617883818) (lf 12617883818)) (node (lf 64327135158293) (lf 945866978798223434) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 846770195682263082) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 1008926169741606947) (lf 10537312403) (lf 10537312403)) (node (lf 8120639529) (lf 136353669906516) (lf 8120639529) (lf 8120639529)) (node (lf 53332555817045) (lf 7674611221371986198536) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056879) (lf 9002902928456405270596) (lf 1056879) (lf 1056879))) (node (node (lf 270351) (lf 1116994970222805008) (lf 270351) (lf 270351)) (node (lf 4899512325) (lf 93464864047116) (lf 4899512325) (lf 4899512325)) (node (lf 1990885) (lf 891810587452260364) (lf 1990885) (lf 1990885)) (lf 3162407)) (node (node (lf 8486322024707362447522) (lf 6420241649148895789096) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100948774286038799349235726) (lf 860285396503117862) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630956) (lf 882786898073387028) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 11342766217) (lf 102265856147496) (lf 11342766217) (lf 11342766217)) (node (lf 5436465169) (lf 882810542271004722) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132323242064) (lf 8117369123332002562084) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1140957189) (lf 1080971124630487086) (lf 1140957189) (lf 1140957189)) (node (lf 3020234769) (lf 116559910174766) (lf 3020234769) (lf 3020234769)) (node (lf 134705007206549) (lf 1099000919389798492) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114361) (lf 8117477217419641045042) (lf 16712114361) (lf 16712114361))) (node (node (lf 1515671) (lf 819747494782369808) (lf 1515671) (lf 1515671)) (node (lf 138001260109995) (lf 8043744299713359953998) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890977949) (lf 891787500258377736) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067577) (lf 990900776921169990) (lf 8658067577) (lf 8658067577))) (node (node (lf 270365) (lf 1135024762163740688) (lf 270365) (lf 270365)) (node (lf 44535120453701) (lf 115455096930316) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 936856480001851404) (lf 16443547845) (lf 16443547845)) (lf 3506491))) (node (node (node (lf 2483200005) (lf 107213658325027) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 8265123222106065813544) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15034097870) (lf 990896933999181884) (lf 15034097870) (lf 15034097870)) (node (lf 16309182643) (lf 7674737337554715590692) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973581) (lf 16913031292) (lf 1140973581) (lf 1140973581)) (node (lf 133603213598867) (lf 9150593962542034059310) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761493) (lf 6051198663690790535176) (lf 1761493) (lf 1761493)) (node (lf 16846250171) (lf 7674728341350577111096) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 1080958476085461008) (lf 12550643867) (lf 12550643867)) (node (lf 103916399599773) (lf 666607518017028104) (lf 103916399599773) (lf 103916399599773)) (node (lf 778319) (lf 891794094777597964) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 1098992666073202768) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 9297915703657241051164) (lf 1351717) (lf 1351717)) (node (lf 1053955576127045770) (lf 1004411578487455764) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175128745) (lf 990906273405468684) (lf 16175128745) (lf 16175128745)) (lf 3342663))) (node (node (node (lf 10134560903) (lf 136352529055760) (lf 10134560903) (lf 10134560903)) (node (lf 7315234853) (lf 123156845821996) (lf 7315234853) (lf 7315234853)) (node (lf 133605092909203) (lf 122608700719172) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 7305739406784581795878) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161207443) (lf 981897981551394894) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 14630469704) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 7674584199774221926408) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719069) (lf 8117450201319434911804) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 14227767312) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 1098983321566609416) (lf 1597507) (lf 1597507)) (node (lf 17248821457) (lf 90167201529868) (lf 17248821457) (lf 17248821457)) (lf 3277077)) (node (node (lf 56628003266567) (lf 1008892084880998428) (lf 56628003266567) (lf 56628003266567)) (node (lf 7315628113) (lf 1004411579561197604) (lf 7315628113) (lf 7315628113)) (node (lf 16040943819) (lf 8117369114535909539860) (lf 16040943819) (lf 16040943819)) (lf 3359063))) (node (node (node (lf 9740205152082650513412) (lf 1116999921246863400) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154468903) (lf 8265096202707324796972) (lf 3154468903) (lf 3154468903)) (node (lf 64327135043605) (lf 111057922941002) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 7674737340853250474026) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408773) (lf 1135026965952036954) (lf 14295408773) (lf 14295408773)) (node (lf 16711622825) (lf 136353804124246) (lf 16711622825) (lf 16711622825)) (node (lf 6241869909) (lf 7674647250169005228040) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 909834884116725828) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 123151745351696) (lf 1319063) (lf 1319063)) (node (lf 125357547602052) (lf 122607492284428) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892547) (lf 846777889042399244) (lf 1892547) (lf 1892547)) (lf 3506473)) (node (node (lf 1384489) (lf 774711499716657192) (lf 1384489) (lf 1384489)) (node (lf 131405666967755) (lf 882796792805621798) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449927727) (lf 909808495837659156) (lf 7449927727) (lf 7449927727)) (lf 3539297)))) (node (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 12416524425) (lf 117659019165736) (lf 12416524425) (lf 12416524425)) (node (lf 53331750412305) (lf 1004423675128807474) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 7674674287159932289060) (lf 1990771) (lf 1990771))) (node (node (lf 80999653353768227677749252) (lf 13087752250) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 925737) (lf 136351119769646) (lf 925737) (lf 925737)) (node (lf 12618104422856248672326) (lf 666607512983797768) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2039993) (lf 8117513246216660074546) (lf 2039993) (lf 2039993))) (node (node (lf 12416458889) (lf 1008898681950502928) (lf 12416458889) (lf 12416458889)) (node (lf 9224227824150620029098) (lf 8855419056655101018196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218709) (lf 9002947931467330224136) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034801) (lf 8117504252211544850506) (lf 8658034801) (lf 8658034801))) (node (node (lf 794657) (lf 1080987063388209168) (lf 794657) (lf 794657)) (node (lf 1477224663142154308) (lf 122610311200780) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7449927751) (lf 1098986069003108364) (lf 7449927751) (lf 7449927751)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 107214061027344) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 6715398563727063498796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16107962577) (lf 1004411581708681284) (lf 16107962577) (lf 16107962577)) (node (lf 68727597867093) (lf 8117477209723059650596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5435957257) (lf 1080971125167358006) (lf 5435957257) (lf 5435957257)) (node (lf 1089973376418857106) (lf 12214403126) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1843413) (lf 7231790284410349322248) (lf 1843413) (lf 1843413)) (node (lf 70926889492541) (lf 9002893914660080746552) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12550627467) (lf 819750793317302288) (lf 12550627467) (lf 12550627467)) (node (lf 103916332482716) (lf 860288693024784392) (lf 103916332482716) (lf 103916332482716)) (node (lf 1827023) (lf 990873288056143884) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 10773348921001831055364) (lf 8264916049926136627228) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6241787979) (lf 105013293449236) (lf 6241787979) (lf 6241787979)) (node (lf 16711983273) (lf 115455969345548) (lf 16711983273) (lf 16711983273)) (lf 3162443))) (node (node (node (lf 13355835527) (lf 1135014318951071772) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 7822239236948668891180) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206032956583854226) (lf 1004418178912763974) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982748884) (lf 882796793678037030) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7748434236364146507923) (lf 981901280086278228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 16912449608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 9002749773083725561864) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975708) (lf 909830486070214716) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121508719730837) (lf 16107044880) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 81370235961356) (lf 680003) (lf 680003)) (node (lf 876645) (lf 882796790993436684) (lf 876645) (lf 876645)) (lf 3391773)) (node (node (lf 88859811120682653817520134) (lf 9150539909450900865052) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241689613) (lf 990882084351082532) (lf 6241689613) (lf 6241689613)) (node (lf 15772246187) (lf 8117396136133673811988) (lf 15772246187) (lf 15772246187)) (lf 3490135))) (node (node (node (lf 92368171745412) (lf 13087637548) (lf 92368171745412) (lf 92368171745412)) (node (lf 131403384971407) (lf 8855401020266358947884) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916693) (lf 1004423677142073424) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 6936804531906789441586) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 1135043458626453624) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487963) (lf 138553498501216) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241869853) (lf 7231952413996934955016) (lf 6241869853) (lf 6241869853)) (node (lf 2105535) (lf 936856481880997956) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 1008919572671741968) (lf 1269911) (lf 1269911)) (node (lf 56630151028807) (lf 103360468844556) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990851) (lf 936849882931986444) (lf 1990851) (lf 1990851)) (lf 3326251)) (node (node (lf 3825541159) (lf 8043555127638289121320) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967695) (lf 990896932522786854) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 9002956945263654748180) (lf 16175194343) (lf 16175194343)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p26867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb761a582dc85c30d2c170465f8156197a160c1b505810aee0da82ba857f06d415f423f836608fa1cac36307290e461b18390871b0d8c1c6438f86c60e3a1dbc365076d0ee61b283b888bf0d9c22f44eb8a7613aa273c53b09cd139629d84e489d314ec2744ec586ca3b122adc5390ab5413e1b1904ea0970bd4825502586ce4092808c1b3202141962cc8fdea00306bc8004fa9836a3ea27c7c34b1f1d0b4e0d882d28933011424c50638b22195a7f2c0c5055a3f94075506182aa064282fc5750cad1f7e3fa87de8f1b206c3c6505d84560c7282dc13702c141660a58cb2a0af190c82ac3710f5a204a829c0c51fe941463ac8812a09f01942d98394a09b02bc055802486e30d641b8504b869619c408282e0a09314c4393854688bb0d9c22e4f0388de3c0a0b6c7210a6a411c22187e10fc620bc41487eb0fb2151c0b684a0a08f04c435384430995152e298854a86f301041bc50458a7a14e426250438b521722820c5ff0bfa160281fc34b020a0b7281ec68120771fbc40cc81b103140e62d485c4a06f0f1c1f08db29fe7166c7f94f3b9c063c2c2368f3aa06b1be438086de9feb0d6401c80e91fea0dc222ec63708b940ce39586e088bb037422e50318e563eb42d88580a05f0d942ef858086430d24190417582ea05fc093502d8baa020c2b4822710021dfe3cd877ea05705f40c58126a053034c22f502780b207ca812c53b0a7a11622d8c5b10b5a1c4a156c1ad0559408e0d08126a0430d9c069845ca03f1abc1904fad8e563eb280ec36708b91d263f48748a0370414171501986c6169c1c85017836216a40f7432386920c8a80ac3490d5e0c8a809c13702cd40462ef808f0479359e291843e850f0d3414341cd835e16640e64245848a359c1248d92848b096c1228d6c9cdf0964737500f8506403630586070b01402e0d5808304514026804900b1b360f1c6e1500ba012402c1e28d9ca0170f2c804cdb11b5e0f746ca500787b20f541e18ef4a00b02f405f8ca6a0070f341e48f088f5b1fa43d650018b36011c0e54fff8b32195a7fec0c7006e11bc7c38ffb9f0203a23acc7e90eb13fe636e8ff7891219627fac7af0eb71e6c3ad4ff3808e07227f8cd211a5211ac6884fef87ba0f7c6594fed8ae615d435d4f558b663d527f5c71d06a93fa62c485d50356020c7ca82270ef21d8a7f3c5951c653f963c287549fc73f3439487129fc30d8c29f853d07291a46348869d0e251e1641087849fbf06bc02181ca9fbb3f742c685891e193f7671985851c693f6e7ed8eff0b163cda7edc5850b0e3c027ecc0dd08c11ea63a387a89faf00bc0148d969fab16540e44fd386c6017c0598394856b009408482b505c13f4609c813507693f3e3f6875f90521d7a7e6c6ab0d5216027e5c5d70c1d07260d781c883e306c40f84f5583623d527e0cf211dfe3f047784f219e420f241e38db89e433c841f08daa9f93176c1db83b3003e1ac42c04fc783fa39127e2c5910d2e17127e1c6ad0a3a1b927e0c3cf078e365a204c53f01661022229c6b108a6139a7dfc51d067a1b9a7decd0d1a3a0f846564fbb8e521c4c35485db0b013ee67dc8eff07be36e27dcc3dd07c6365a7dbce6507c2358a7dacdb71e660f8477e4fb38f461fce3fa87f29f631a9c09883049f5f0d2435b8fad8bfa1c4a7d5c53b06921ae43894377808a0dda7d4c63701ba0af20b5c6270b0219bc32d416982d205d40b54fa788ee03140754fa58eca1d1e41187469f47180c30e4fa184c207027cfc04f00ed3e7635787129f371cac36f4f998ae215ac1c84f978d8211d43224f95834e00cc13181c09f270c3c0c84803902a200a7c8c6c30c893e3e33d811105c13e3630884389f17008400683769f1311bc06380ea9f0f16340e04f8586be1884063844c9f0703ac7c0c7690eaf201c3ab4f7f8d161a4c3894f7d8c0218727bdc17902ee0a1c38482e29ef3180c1434f778d5a139a7bac595038d3dce7b9825704aa32ca7b9cca104ba33727b8c5c31edf1a3c34d87129e9b0d947a642d38b520854169806103e53d362ef808f076d033606780cd032110263068408850b0d3414246e98a7e183420646e78dce1bdc37447d1836a3d323dfc53f08111ed63f487b48f6320843df47378e6e1ec23e1c80b0f8512661b084988ef320843bc47b3820e064239fc73f0fa11cee39d87b29edb0d8424783749ed70d842cd83768ee3208c3b84f698b22164c71a44998b2e12627b3c3610b260dda24cc49906f10a061a682809ecb1dc4411877a9ec70d841bc4f618b2a164c6a5476f90421dba7afc36106ed3d760d781cc9eb7034c23f80f88ea7202c3a94f598216043c0124109821a04240124103820604040124f578d5a04e42734f5580ca07ca7a9c0d10579197e37f86fb045a0a1232cc65f0ade19627a8c25704aa090c6b64f4f9ca209746ac4e6f84ba091c7374f4d81a218b415e4ec5826a04e41dc4eb59e9a3b141f08eb49e9b0f3c1e48ebc9e9705e40c081669e8f3d1c6c983df1dc53d1e1f083dd1b2106f60d381bc96231bfc37b81370641225e7a38897051e215220ac4151e922c4421589789e93108c213841112fd10562128429082a2c2a7a3c291054220fa7a2c05d00c206427a1c2910542252a7a0cf411e8600a40168d2c9e873d0465b8033193d3d060158031006e328279fc19f06a9) (q (ReplayFast.packedGroup 6 0x12e45778af70a1e0dac1be85bd0b6e0dcc1c68eea817342442198ae7014a2b7484c8327116613b429185170a422c1457c8aef0e3a1a8c1d3836b05320a3c52d8337159e04c485787e50fce1f843e187c90f3220941f283e707e20fbc18383050d9620d42cf8623105d02de84c81a112c22bf405b80c101711d4e3dd87f08173426414c8a5b067a2c14848828f153e1c9c0ce906d064e14242a487f70f4a3cfc17385bd10420ddc05c40c1816e42644b08afd0532296c19e8b05066e2b3c3529091051e2a7c393819d20da22d445885090a921fac3c88603064e03047bc828503c6088c11683070252058c32fc0f301de0092060c0b3086d02e60b1818102ea085c7bc40b7a132258457e829914b60cf45828337159e1a941478a9f0e4e0674848906d064e22d445884ed02be15243f787eb0fda1fc43fb87b90f2220143a987a50d9a3cfc1738add217a3e8c32f80c1014202dc05c8f79217f085c65640c1a17e01a41d183e1018142fe0938103020e070c0248487098942f621b909902b20cf45828337159e1a948488603069a0c9c29f80b303220a141118307020e04c457c851b098942ee3ed84a2a1731fcc2a150b785020a1c303823ca133426452d829912c142d609581530ebe1fb42a250b38eda1eba84cd09912c1427e0c38126a133427c57e85392132424439589cf032e0ce4567906d064e22d4458828f153e0d343018fa30b7a16dc7e68713216613b428884ff0dbe2bbc57c86270b0208bc1428283030207847bb84510cf942ce04c843315ce1cac09581530eba1f848578af90a2a1b7c31390b1897e196a857c6a7074e133284fc42b21320ce456789cf0a161c9c4e7812b032e0c9c84f8548a15b042417150ab81520fca854c1a50ab5429e35c84eaa14b0df4851c66b01fe128a850c12b0a1a066484fc7ed0ebe02640a9509d820a0b8284cd099068d426e2b782bca1334244836834312c20a3c54f90978456180c1419095842609b215bc6b302760adc192509384560a12848cb01211f0a844b0508d884e2b72845c42315b9422609884cca10f08fc136508580b207c27fecffd0a91420e2d481f0a103068c291855aa0ff103c56e84111efa2b9a83ec46f1df541ee2d98392a0f3068407a8162a0ef0c1c11182848f471e8c3f9854aa0eb00fc0e550739f661522838c5910b913f3e0a98fcf0a9141be01f8fb8a0db4174513506b86fa0e82265c12d0d46110c265505d853a258282bc6030509411e3068284a063169c2e4502d8b260dca80dc73f0f55403e3f787db0941400e8338ffd8d9a3fa640287ec9f931fcc8244fbb80863ee62ca81ca9f6b1fec3f5405780aa015c0c84fad80121d027d3c58b20ad3e5e38d850d20cd3e4630182829f0f037431b82be8eef1fcc3bb4f7b8016005c07c48358d9616143664833836240c2418c3651f7520be0d5902c856b0d2c15a416d8cca05b2416c34b203520a61a6900e8a8f1c842a348278b0a3e5a411c58d1f2120867dc8fb490370d2482e48158a66411a408c3cf2005202e3558fac900f069c7fe47f584c63fa23f4c17b1ef51f2e01b8f868f4f0d947e442a980723e9a0d6c1ad055106e60d381b8845306ac11442278356089a1d4c35d07511526298854883bf06a40ef41db8352076a0eec1a903b907660d481d8837f069c0df41bb834e06ea0e0c1a703810abe0d682ae855706b4155444b86be112a1c3c35b070d0e261ad8388888f0d7c223444f86be113a224c35f0891133629984cc87e314dc1f847a58f4e1e923ccc7a70f311ef63fa87ca8f371fd43de476d8f361db23a5c79b0e9500263f480088ea31fa43a847d38fd21f4a029c80b00a51f2640587c88f77202c3dd47db90361f6a3dcc81b0f71201641488268fc720a43f147c190521f023c9c8290f251fee41787fa82e720bc0b947e1905e1f823ebc82f0fad1f1641787c48f2320bc3c84789905e1e22400c80710211e3e403878e8bf720542fd4783902a1e0a3c0c8230f011d8641087608e6b208439a47cd90421f3237ac8330de91ffe41886f48ffb20d437a47fb905a1bd22fdc8050bf515a63fe85688ff31fec2b447618ff215a23a1c8010ad11d063ff856882e71d840b940538e86014a004c74100111cf639e80088e731ce400447358e6a00227d0c1a70b0a3e82834c045092a3d8a265c5330995127e29a849e894314d425044a38a6a128a1f7c53707dd0fb629b83ec87e714dc1f9444d86be1132833c5310a8d150e29885428a8b14c42a25049833e41221bcc36106f13dde29d8f76a04f06c4813502f836640ba80fc349203d40a61b390289fcf164c7f34fd186ca3f427ecc6371fb13e562c48f949eeb06bc7ba437786c20dda229c53b08a53de61a68f789eaf14747ab4f698b2a3da27b6c0451ed90a0e1a6828285130d3414441cb835e072a0e3c1af038d103629f840c846f06cc11b423b836608ea11cc1b30471138e29d84e286eb0d841ba437386c20dca1ddc36507750ed61b283b487670d941d94f53836a3d4a203c53f080d101629f8404881714fc20542df86960b7a171c34b05c50b961a582e488b30d9c22c432586920c9218fc349063d0c761a4831c83e706c40f941ef836207ba0fac1b103e908f60d9823c857306d415c42bd836a0af2230c36708c1116e1b3845a83db06c40f6439386c60e4a258c53d0961) (ReplayFast.packedGroup 6 0x41a45fa4bed975e0d2c1a490bd17de2cf45e280430e0e1bfc1a68bf11eba15b411c8c0317da2fec0af86df06812fc6601834b069242f45f78baf17e22fb45fd815f16ce0f8c5ff4bfb980e1c1c1a486ff17e61b8436182fd15a12fc659e8bc5058e099c5f9834f04362fc25d7cc0309322fd41f08b66967b0b1c5fd821f167a00b488a8bf50b2604745d7900f22321dac3ac80e908c60dca88ccbfb058e087c59e802d03ee06fc2c48c02a22b2fec163821f167a00b40fb858f037e1dac3ac869f023a44645d7510b938e0cb44e84bfb858e07dc88a8bf50592118c23d848d091e2fec6038baf018e442a884c03722110b262c9818902f60b2288ac2c703ee163c01d81bf0ed61d6488a8baf201e03a423b8c070d2a44545d7803b058e07dc2c781bf0ed61d6488cd00f01d211dc603846d17f618ac23191178b22196a88ac2c7036e046c1105113894a4082888c4a5221f169c1c9510d8c4a032c22543798b2e12341bc510b806e1634884cffb037d441e0e0864321fb20043b442c7858e0d2c1a690fca20b0ab43c3875901d1440e1a4834b05760ae42b7800f039543f650a828d151d43ee0208f5ea1f3188c321500f86920d2c06180c505722fba163c2c70d3e43e2163d0f9031205ec26082c717ea164c164cf63139e011409342c797e243e487e84c12202130c25d8c0721f62f141a4834b08ee11ac2388baf217a046c5f78b3d058e0b241048a1f201e288a880c2e9143943fe3159028a1fb1a5487c500fa01e412287dd0f90d3e3eec0c4817b0b2a072c01f8126a1f30d2c05b82f905d62fc287bc599039543d602c81ec8ff71a943fd50b3a16606f2879c5750722115a56ec1b303620a0a22bc457096118d631a8adc8d9b1a9436650f18a9a10da80ac025209a405257bc03703711f7639a875501d11f5e0548af68ddf02943ee87d70f921fac1f986ef21c943be01682090b1a43b603b8fa5037d43ae0a186b909cd42ee38d90baa1d319e417250e78e4e43960ce842f0a953fa633580ff05991b3e7f486ce9507097412b8d469383361412a8e22937b26f454184f5138126f6279850d137904f680881b309d6022c09e823d0afa0092871c111096143863518ffca1bf19943414f298266058206dd00910223bd41f08f2881af036c06b819093d7142428584f113d543760b39013026a08f286dc349026e064286cc1370645435e25f8f62a1ab1bdc30e50898c1a02cc205505d81fe417228fc33b0a3d407e353908892e3104c215842312e1173609b901e8b97172c2b585cca1a702bc0f58286a1a303c407b8024a18f431c09e82b8a19f01340ef416581ea059283fc60d20fd43365678438a18f3ea486382baa197177411e50c9833210a43e150c78c6a139a862c3f121871f243f850c185ba19d415f50bd81a20ae285dd0671fd21b2a051c0a501462ab27fec71b1ff9423e8268286a1170d9c1b284e4a0ff02cc143505d8cd60b2a823c40920222b3a3e3d0bb0f8d2bf637c86fb15f940561168284960b1e440b9830501f60a941704b0183c20a0c140870915dd2bf60f0828715df061c1714acf8166411a05bd08f16022b3c57e873120fe02da567d08b016d167e0d1859e953f0d245774a27807a015c01249cf80820dd24b0c143064122d62b6857b0cb522c611890148f331f6c3f740c18fc61fb205bc961016e03020cad0b306e102de4b089cf032a0a84580828f153e4284582905d144e02dc45a88b10f322b3c1968d8f0176341c10e8272a1031cb48405099834205824e7c961139e0a841478b01153e06548509099160942863958fa2a13302dc19a80991b1d425e85287d70fd6152a848c1070961405615880249dbb09cc57cc5950b911c76095871c95cf04cc09a802494b708ac137471d865e1c7228fc137202906560ca8961016e22d4458909103460a741508299051e289c5808a5b153e147c2198b050a9a2b9c05b88b511621e640b38acf02723f441968af909fa0e9c76e5091a122258414c8a5b053a289c1478a9f016e09cc21b821301663de23ccc79902f204dc40d822b0f320584068826900864132846c21320c941b6339871295ef17e41f84aef8d660c8456ec6310e252b260218f5c905f3b142064799826e1e623f3c5dd047d1e7e35b83228ebb1ab428a86e4832b1f9c4e78961016e22d445882a116020a741478a27153e147c58285130329147e301834d0e6214e42de85b71f9a1b9481987130a3e189c32d419592c2273c3f382a1160210cc573828f153e180c14c8a5b053a289c0528537013206543ae9097159d1d7619a812b0d4a20bc3ae875f0f2205cc3cf8305060e3fac16382231592078414148b38456424c0c09014905f04ac19581528fcf25843f3829d144d209619790a08fcf273c57e850b12c202640ca80b7116a22c421f87270a920a3c54f834d0c060a6452d87e7160a1cac2de85b71f9a10dc819853f01661c4c1428627045e16023f3ca5b0fda1d7c0ca80b7066a42840a98acf025204b41158af90d720c8a3e1c50d0e3615223d9c22b0dee1bec191818121251e6611590930e060c8a38ec6a5060d167e398855a87df165c7b143e5833e1c9c2a540b98a7a1eca05bc961211a258484880b70e6202e4848828f1f462a7a060c29914b502e684c829914b602e419e8b048173424421980b9212241b45738add097e))) (q (q (ReplayFast.packedGroup 6 0x1e0038b7283a707e40de40078922001c5be81d51736163c01d823903b60b1c0e98b950c5604748898b79170e0b140fd85a100a206fc0ef87710ec9074e23280cb03a5076e5cd870703060e9427490ff172a119457441d58692057c85e400797ce00ec2c781c10ec61de43c28c1704720bf400382c5023a2de20d6c4cf2051001e15581ad0ace001c11440eb96c62cc40ea8463170200ec2c781db065e2dcc5ae8b7d17ce03140e087630ed61e143ac80eb029e308c5cd82af090218945ca432f88c6163c01d8b7316ba2df45f38ba7018a070431187630ed61da43c2875910020abc154832f0c89076e5c081d508c62d8c59883a90d322dcc5ae81db174d1a662c7803b04722dcc5ae8b79018a0b140fd81bf0ec61e14156862508fa2e521d4cb631702163c01d81d508c62cc45b98b5d018a076c5d383a91f021a620edc623018a163c01d81db04821d0a0edc23903f2076a3a1d10303811a661a4834b038206fc12081f70682193c17c43a988c603a20eac1d517010a9e3c2876283b700dc2c68bff037d07563a18b63166208e401d858f16e62d7406281db16da07545bc82c503f606fc3b1876f0f0a0ab42b2861f0c4a077c5ca804b00a22e1c1a4834d094a0e4c80e8573003a08fa0eac1d508e611dc5cd8ba70dba2f520eacb3116e6076c5b680c50b1e00ec1ac823906920d2c1a68ac115962a5c15381d1037e1d8c3b681d483b703140ed81d384720d241a5834d15822b2c0e98a9683b703142c7803b08da11cc23b8b9517362e9c31581db16f2089634c8ff883b708e416281fb037e1d8c3b787850f620ab40d685670aca076c0ef8225009601445c384a5071e11641f584c7099e0ea45c64bff86921dac3b48759100203ac5ff8644a20703147fd41d3844a163c01d8359035207440e99122a17b1b741a1474396fa2d8c0bd818302c22f9c3a14c2385fa305e1638c0b878e2e820eac23903520d241a681d48e8709cc60541d583aa074c3a187350b9e020411f4c0b86922fd6526832b13712f9e1308ba097bb001c1574bd58d32196240fc7a5103d2ba62648ae896871d6c0744b39818a00e48824b3196622d8c5e68ba706920d2c15c82bb0af60d3400e823f0c3e030c59c8b4304722f545ae8b8116da09dc23b803906960d345b3cb67151d2f56881821b16f12ebe3b781dc96872d0c2c5858518a52d0e1a4834b1686161c5d78c9896630a94598858f0b1a305a598cb3117022ce45ae8bf5172a00ec5ea81f904712f565ab81be979f44dc3b54bcd86920d2c5d74b5788de031c7fd4b43854a305a59cc349069642f2598c34906962ebc5d34b0b84c606f2163cb6d22522e32121c62b203908e6163834b069a2c2c80b8213042e302c59891390472090c01d802f1671090e1a5834d0b5207d400b800b202e084c1218be7179a2d0c0af8b6307be2f725a1c49101f1090e2c7834b069a405c0fb81bf0ed61d241a5834d0b5207d4025901703ee4464611834b069a405c10b8b5716861a547fc912e84730d2c1a685a903ea012c80b81f7042e084c5e78b45005a08e40dc876b0e922f5211cc241048608e460651318d2a170a598c34b069a405c10a821716622fba630cf9f0f531ea41b84b3198160d2c1a685a903ea405c0fb821704262cc45e7858d168a00b40df876b0e92012c5eacb81169b02ec0394b3186960d342d481f50096405c0fb8217042644645988bd508e22f745a6913118c12f562c5912f005e44ec1b88bd50f5e1db40df80bb16c544ee1cc8c6107ba3192897cb4d07ba2d42598c34b069a16a40fa80170096002c80b81f7042e084c88c912f166144de3a4807297ab00bc89b4b318b162cc45ea8b3916c600bc1cc80bb226f0dc43d480749663162c01d81bf0ed61d246118b30a25f162c23180f902be2f3401d81bf0ed61d246118b43869e2d0a611cc2300ed2f361a78bcc984701cc1cc913698170d2c1a6901703ee085410b821322322f246118b3f184e163c01d8399181606f43b58749225d302e12082430472302a89cc34b069a405c10a821717dd024e049873496632cc41f08b50a26f02ec5c3512f984e2de4027912ea0d324a41478a3c84730d241a5834d047241a411b49ef851e27ba89ac54d087544ce2678458a2630e64877505388ee414a897c0bb00e944b63a6809e890b18ac0698485203931660ca81be982f0d241a58c59175e305a895c54d087d44960279124a2530d241a691278bbe023c11f511da23a06f2892c74900ed2c2e2c98b0aa2471cd43b181bea24315cc1db4b0b858e2c2c7af511f818e1884225511d9f4a01da7a4cfa503792c2e1a5834d001616a40fa47d3889a1f4c3b5497192e23d24585841712ed446e383818308f6121c273511986960d3488ac5b300ca07d2834c573002a07d2807c045092a0dd2603c05b0725300e2cb837297ff051c35e834497f7003411f449389260dca5fac3490696037431b82c097e7164c87d4bf1900617ba5f6c0470b363d8a5e2c623018a44145b3c2eb16790bb631180c5220a0bb459ec0e920a2190a163cb67058d2a761478a9c858f2cf45e282c7043a2fb45f7c18902f6049a5f6cb3d178a086c1634baf8c5a0aea5b3cc0317da2ebc60383490e0e1bfc5b38bf30dc21b0c568c9d106562b425b3cbaf17da0d2459e8bc5058e1c1c37f8343067e1b7c0e28b6707c2) (ReplayFast.packedGroup 6 0x464614f8a069a93164c6a44e27883e29ca362d03b0a95148671385910a4216548c845218b2a460471391930b2a087c66e85931c66394438186fb0dc214845458a690d8a0e741cc8e4d1c8a38ec2a683fb0869148671387030df61b848c985951ca2164c71985bf043e337414882a1124e183449d8939125a1b1419a863f073a393448189311c8a148421e51958b2a46028c9c69f0b95389e2ca8e26948b24dc1478a44a3230d3c711518f84fa183a6c6cd8d078e3622712ce251c560f3c6a54e2587c20f1c6a74d499c4a0f846a44edf9dbe3b628c6cf0d1e5a0f246e3518b94ba0cb45264edf9b260f2476f518987a60f6c6a551878e8a01d28c2ce410792355a8c1c05b072146068c0825b04b2355a8c0cd4904ba389a8adc0431fa9452e062914a826704cc06f4cbb88de32ea7c1c0331f050ea601983a8a02b2b7480a50d58e06435215ac57f0569001e598800680f3081c03c43058e2e0c12870c4f321c11bbe20e86eea29f03648ad50678332419a857c4f5229d2c2e0198b0a83af0d240eb40a7834e029a27dc131215d132e27d84caa2fb09448be5171842e45c28afc10d22bd039608280e483b700ec0ed44578ce6115a889c47f22251f0e0cc87c28f97069c3e54f3f8e4e3cfa8b5c03f22d53d5e29d8f56a2ff00440099040a29b11bc8a6517d81061754113517b899e0ee28bcd0b7046d45de021917582be03e28b9c0cd01f145c62c88695208545be2d185a50e2545b62ca8220a193145c2cf46cf8e4a179c36790c8a2d708747ea51698272139a8b3c5770ae2170a8b2c17f02ee058a879c017021643ca8b1c5ab0721458602f8190a2bf079c171515d843a41ba003c0071701456e0c2818322b318d415f506789ea419a8abc5df011e14741dc51558c0a16028a9c08d09ae0ee28a8c6fb0e061b7a83bc129030241da8a7c12d0332054a8a6c0371975452e31182aca29318b432b5147842201fa880d101158145163da876aa28700ac7cf4fe18a7a14ec7f04bf98a7a14fc5fc514181a203e27c0cf81227531a61f08c68a27f43f40df513d8c9e0d1a89dc03701d12ff629e853f17fa413c62f513781c240aa3a2c76f0e89316601d8c58a1db0134876512f891614a284dc0d121362b22321c6210c85448e0af85288feb120c3fa4bf997f2413c61f4c098a7a14fc604904f18d93006600904f18c5441631690ff81a20afa155c58f055532ee3108cbb1f113f8622d9025002e15d47f050e3a0761a1a85ec64519e3051c678507b8a7a14fc3515051890e0dca7ecc53d0a7614fc1da83b3003a15ec2304f9d8a7614fc04785df07753dae31682be9e93123466a4cf18d7a14b266dc0471ed5335629d853f076a0ecc006856d1ec5330e40c8686998314f429d86f4997b0c2419f4cbba0a219120e6c04303991c1638286fd02be12643704079805202ec12a8f4900f1305e1c7838d001615ac7af4b7784ee077259bc53d0a76030c06380c517322ddc31b84608feb14f429d875a8ec3118c23b846d17562e6431590248eb7034c22d46f586ce3f62351c05b071d17de35c81430645151e032907a860b14c4282863f0a8e40ec34141d78e563e72072c2f305c5014e0208047008a009c006902d08c642f43108053060a32dc063848719b605340eb8cd50772131c072844c83af011c0208045196e121c66d814d018e1884231802703ae03963ea875b01c90c1601390bd205a0c14020800d100e098c2fb8263182d17de2438d26899301440ee43058bee42f42c680530c4240b42318041008a009c006825503821d8c3e6844d098e0ee466184c9060919a62e385c90c021a42331c5a90f6117de0228041018e40b46658041008a121c1f18cc8870b43ac2738139068503f621983b680a742f48168041008a014c07e80c719860f34182c487199103f681690bd00a618842318041008e0114013800b01fa32dc66181a70b1a02141c2876306090e162b985cf06be1f343b08735089612741c28cc0860b3e5466540fda05a42f40298041008e03f485e8255100d075e2318041008e113426490e281fb33541e690e2814f098c3e540538082011c0298cdd008e010487f4053814e0a9401380450082118c2ef85cf0c420d7c0d3858d00a6448c06380c90ec61da459b8ccb19761de43b0880104c6208c3fa900b0c8a190c2fb86a50e2e198c3ff87930609029e0208045220a014c06580c71979014e231858d0016009c02086210bbe448c3b488010c86191438b81a70b9e0d7c3b187610f9a15cc226844b0a6612743518393225e0f8c029848719e1014e33481a701061fd439a85f701fa029c0eb838500a61bd2897ccf31a2e020c1c28734a2473e540e0824b19e54416023804119ba43fe1f190e3890e336a85ec041004e011466680c7008e337c81684631a563e0c0a684871a513e0e7c18f948eab1f343aa4cc1872633027fdc6ad09c5308e2b981f0982f069c2378621018e05347c487550eae1f343b4844d0f96131c264824b1a3233cc5ffc5df07712f9e19e8272972b013c0394b878246045c0c84b5d8a4e04e42974b438a4e14bc09c84ea95d31754128900a8f630b3c0f947738d5e1b823b2c2cf05791d0e5a187d48d33153429343a99ff63e52197c67b21c50b1e2b6856b07ea0e44157c015076d0aae01d81c083b700cc0168caa83ab077415187830ee5)) (q (ReplayFast.packedGroup 6 0xb8416f810d03e1298653082e494d3041c2624a6182fe0c9249bc1b1036a0b7a3ffc7e30ffd22162d185c2910718248aa4689833e1a22182c60d0c063da40ee8883110a40348578709060a1b1c53084b714fe13045448937097e2a1249bc93703363524344c72705d6152c34487ee860b180c7b4893714d20c12341c7170c7e1a0a534cf69215e18343018a73014a17c438486c7097229845348a7f14f310743e34305a15e3da418286030c1a2a146a48a73126e02942f887090d8e12ec530905d14d10c163068603150a352449b8a7915120674390854b0fee1e943f788190e061bec38486c714c20bac79f8667060a1a0c1938a8b0c761b827dac0ff1f691a2640c86890c76437a8d1c1b506ce18dc2c050af8c06077430585c68d1319ac07f87030e121f6c3c68688a0bb1f1c53f46ed883a02943e346898942417422082a50c711a1634486ed0d0907760ee86030b7a249a523c939051e291a521ca43126941ce09c81629f6f041484e812701a2122c8bb4f51833215143f6809d0ebe42ba3e3c0ff0f8d0c0e35283028f8f0df433587c694e311e42754a6594ca108c2088a7094cb299c2098a649a8b3d446a2425384a64602521c28f14851bae4c1841112f50c1e37583069f27180421b4e778e42152a4ddc099137527be00e80170169249e4f78e77052a0a344934e7793de2444145891293df0a7414c89ee9c4f13ac23c852e9afb03fc2504d499c4e24da3e3c7c707e533be28683351c8d2ebe1758a6a948b0dac2888d9a8e8f01d439cc7470e7125e639390731e7d2036392854a8c2746b43098a44901310647d947bda38a347230bc3150321148675a8d851af20f1c6be443d8b420e221c0c1430276117a0eec52114060e0430691ad0c1a077452243818a42280c0ee81b70702095c12a856b0b26367421e84391b7110f621e8f732306369c1cb91ae887b0e7405f897887db044417143818a42280c52c81dd853607721bfc03b037d0776309860d239209d41f681f70b0615ac8d18e772306185c2c9821703ba2c2c3b1876f06fe10f421c8fb71cb90dfe309860d1cee10e41f08ee683bb184c3068e772346472413a87bd07020dfc404880d03b9202621c8d628f7b184c3068e770872368230bc3ed0c26183473b91a300d207dc2c185f10b7e085c6a4871f0c2e20243dc83a10f7a20363b7876303751ef6309860d1cee468c8e48275087a10e473245e3975e1d8a21ec38106fe07721f6c1b707da095c7a88255235a469c7b9827d0c1a164c6ce91af073a0e646dc8da7087a15647c943ed8c26183413a81f70ada160c8d18e770b26076c0de87630ef20fb421c85e31f823d341db80810156089c677828087db16fc6a4871f0b26184c3068e77234647242f88617101a1ef421c8db91a3a3bfc1e4839907d94726150892ea38f10745724cef8c1a09f40f1916319dd39de73b8a65084224b25f8cbf10ecd471677f91c387323c4a264c5a1099139de218841b125d33be7388e77073233ba8d9c0d9236547060cb83351fd546fe01b81bca34f094c7f3c25704aa364a501d1a114053d861c880af050114868ce85210b2a46b43069199235e469c7b08397087246ea7b0cf611fcd1486290919d234246b48b6827d0b2a35128dec477058a188c59c51ad853646b2709c06103e5333e10581ff199d35166a28e129ec309747b051b9890e0dd28d7c29b235d46ae8d58e32a30b461471951ab84ba352a8d3cd4d234b097471d51a1853646aa290c1250a4146268c48e3307aa355a71bc1430649185630a8e411c660f14726498180ca07c2290c595233a148414d8981234e46b2709ce13048e355a6a2c25d049235124c0c29b235a18348d591af0b22164c10a91a1234a3e4c71b8299082226028d0c60d082a46e48d04e3799ae38dc71651bb9c8a46e612e8d50a36f199c18251a5834615448d2519b8302466c14051b580c612b41c951b386160afa8d8c29912bd46be14c8978a35b0a641458948a3570a6414a8920a3530b4c0c8519d9ed22962501cf69140542de70d919d19a13e4e388870f0c1a406400a80af00c642dc7c982809ecb3d940ee51a78c1a10e28d2d151068d468e150892ca343105421e8e44a33f337c1cc8e3c9c6f0e6471b519d873238723a9c7530a95466e187808b216d465e187823ca32b1c8453a4cc386aa330c3d051918e221c3c15e82bb061603540c850b9833e29d27dac37d09453ece0cf87a29407280c14e89369ed30a844944e47a0923ecc79f47a38e4e1e8c79f4e2b8c1a10ea6a4c2a112712a363538fb4949336e405d8d1c8c270a4415089268a434654290859514b2184c5248593069e386c1f08d4694eb438c2a54a6383c20b8a524c6fb0c261c0c3848e190b221b842f391910b7e0a445468a4905d6298c363c1e101c91afe1fb8f4c8c27164417387030df61b842ca8d4904b6466c3098a8b0d7e1b1c3618e4f1ed2087c2df8cdf151229a41ce8e470d12153440e90b91509184e38186fb0dc216546a4825b0c261b0c150893a94d7199c34346158c2a38c41e58e2a8c2b0f1c1ee8e3e8c27184c30a919b04b60b9c2f88f69043e16fc66f9197151a29ac148839914921a24306881d14ea1ef41e383eca32f1854723825b0d8e393c14882a1232e249a8cdc25b14b2096c2f391909a9316546a4519980b640628cbc60d2269) (ReplayFast.packedGroup 6 0x1a22419c28f08561c8454889c302560cac54247d78f461c2420f80e5134e0414179909d0432077405186850bfa469c8af87110e061c3c55289a10856475434488330c5a40cc193828f0e4e2a9c0958a848f4725740ee80a3083e041410c8685033e02dc39089a70c021c2407282f3213a3e1c53985fd234e457c3d087030be225544a8893d108624144ac86890cca0ad4544895b12e205042a584eb0fd60e943e287d68d131e842b781c5116209b220fc689083e474a342c1a1067a28fa20fc1dd134e086434480b70b7a3d0c147819d0c021e8455e8a952082107c3428107200a1e8c4e1832712c128fe3a9826e93530cf47e1468992ba02dc55c8219134e1a240ee4961953209ba344c60112e225440cf87a10d121e8c193832b04de2a6448246899086041c2de91e5208108664d3868903ba028c19c8aad04322af44b046898146269c0ee8339155a086442189608147077438480a3147e4254344821301c91a264d491d313521a2454780b68d1326a40ee80a3147e42544d387a1016e17f42ff8601038a1a2251fc9a9134e07743848a3f05e642748af8abd111b0acc3d0888c947f26a48e980b7135228fc547c28f1e862a840ce8a8f236e12dc54b4a3f935202dc0ee87a1134e3d0c3008abd0d0a41048ec8337155926a63848a3f01ca077405189a904264256139826d06862a660d0875294e71c2486f84b0947f25744d48ab9134e18044b891d69353269c2ff85fd03ba1e8438489a905e6039484e82b3147e0c2484a4a3f955a210c2c049a992ba02dc55c89a9033e258c4a791b7096e255a4d4c9a70c0217c451f488da186477482040a3934e18042ff85fd03ba1e840838105014602dc2de8689957a16048e98685851e2a6454a8a8f083e1a22051c0a3020a041c2f88ab9016e258c4a8832d12ba258c4ac89510a621c8453940a3820a46bc0c3817702fe269c30081dd0f421c0c2f8811713520cdc342888d0386099c19291910afe47841d280a31e8607744d38685020a46bc08b888d043a186455140a3934210ac051488d820a1e841368221046201f4081888d15491a160828ab903ba1c0c4d48337064e1a124d4c2730386479a051c9a123aa26a44c180a3218a1f0a8f3c105020205fc3d0826f064208c415e857f020547964ae89590d12253a8f1c3f7102147860bf81870122040a54ec5d707ee0eca4d3ca9d134d477e2158a84a3bb071413647538e221c3c2ec823f0ea6021c0c850c385661e8418488b1038609ca55dc2a1157542ee28c86de84331c0c37d83390dc217343168218950b067454250098c7e141485d4811a012036c40883e307be3bda857c41310952a1604c8a8492c31e842ff85fd0e060ce4556903312c21602802c28f215e3eca4b0c6fb0e061b94861862d12c214a255ec28f110d2ab60e28272954740146bf80bb1a0509a60d981af04d1260e4c1828f155926a655e89a883bf01440ef46cd8bce1b3249fcaa3127d2ade429828f1129268655b89a08fff13dc3ff4f0b9e0215347854aaf85422aba55dc28f15752abe1478aaea3b7262414889449cef067473b51d9851e270c6778aa0a3af067c3d18963065a2542551c2a115452a965528856a3ab0a3c4e24abd851e2af253fc72114fd473606e845ea173145436f4a3f816e25744a9893d12aa25643908a3e8ddb2a4c54a8a990dda2a3a7a1c28f05d62a3a55cc0b705d6253a558c66715612aae73784b0911b0a3c4468889112a199c1758aaa92d7199c1758cc2887b014421e493f927e25aa555c19d15552ac639190b895571c842178a748d0b02dc555868512b922164a9895912aa22144a74aaba3aa258c6778904954b0a3c44c4a79851e028c5528aab155a29e4558488d851e2232551c28f154524fe148893e934f269c49e4ab58716019a54ec2a11539269e148895e929b253414889a6933f267c1508ab4933f47344cf4ab7851e2ada55ac28f156926964d28f43051e2ae24d2cf431349259e3438a6b0cca259a8eac95d23a70a3c54d51cd8522251a15ac709056a0b848e6904083ab01440ea42198e061bec19e86e50dc2149432d4211843208441714753811646b21d0c753074147463918354a39f196c36f51cd80460afa8e5c5ab072947261e48deea2ab179c7fe48b1916245548d651c58c5a0af2661c723198546be0308e0ca35b176411f51a7801a070c8435155803a0afa871c5ab0719006600c80150016079c0848066a1bf01948b150c38e061bec32586e0856b457c15a4f3f84da09cc19b823e8f4306cc0d7826c8d0b391c79f84ed0f42454440c86849587199456150af86562a42855c9cd06562b32706c7110e061c3c37d8e0ca0cf175c1db505d8a5a126a7f5c62d1ffd28fe0cf8a3e9f9f002c00680b49f6b247c20c891a9cdf017c1c84e0d8b6207d20eec1dd0c060c14145c28b053224f26a4c12103212a3615f82e49517351418246858c761a12544c531151a419a542c50b1f9d2a0e12b82551a810916737824493832a0c4e04a7f9cee19948714a4199d2081c7064a3f88320df42a590c3215524ae05484190f8d22163338fb483bb07744424305860a41a240fca3f051e24aa341c197066a3fac40f86828c1f15d42bd860e8fff14dc27d86a70ffd24c6520828f1261298638887030e1e1c248208833036606d45304a739e7e19943fd879c821b)))) (q (q (ReplayFast.packedGroup 6 0xd348938a3c969f00b4039424998a60d241249011147b31041e78b808493314c606873504920d3451e4735847209dc60645e386d220841ea83d11b850c6634a907085cb04141a5871305ca0c648a743c38356020c39a435d86ba0f0c62842ab83520aaa1aec35d19b62f822b1c53d0a7e488a1aec35d169e0f0c5f98c5087872e7c1f08c9286bb2e7c01985e3034e14f429d8c010786325c2c6835d18e63e746088083040e06f43b1876b0f5a158c628835918c60dc439a846308d6030c22d8c868ac714ec29f83b3076a15b47c5435d8786325c2c68b9f040e02141ae8c010066178c0d381bd07921d8c62887350ac63db45de43c3973e14e429f8f4918e60f0c21b8c7e980314f429f804d009e30027a4cc9307c23d246284c638a7a14fc1cc922318c5307e2c6913f0fbd178e12b8c928ac7031c0628c1f1982321a2afc0c708de1576310844c844f020c2b1855f0aba3d941134563837a178c3b185630ef2089a2f1c5e303791f8e22b80b323c11f6627c88148ca31f8c3ec46498ca219242c0460b869a182c38952238b4e0e32910c2170b95487e3958658a41f101490787bea43b122458e521ba40616041d584e8a2072bdc01b91028d070bac34152198686485e29790eaa42b050c35c8320a427169c60352118b221952907c181080613aa906cd250e2512c620284070e12061c258520b830213aa904c6ad09d5429e0a190a6a40f12dc58e520589561c4a901c6b10d6a1602900c6010f7d406e2c5901aa3ff02341dc51fd895a100c0c851f1843a17228f7c5a50ce616028f6d1f107a647b48f751fb894a11e4267917b0af611628fcc0c3221147b68f691f107ae0f6c5ce51f1a3e232441ec8ba2a3e347c48f6d1ed20a147c68f88c54a3ef046c5af51ed8b2647b25ddc48f177547d62018e6ea053120c81451f3890606b280dc46b203547c61ea8ba2a0370dc480d84478a6614d431084468eab1d547c451eda3da31548f7c3db170547b61ea83d3174511262998535018e11222cdc6250559074e2c781d2808f011c2cd8f5ca3d71c942a44979833e25e28a3c03f00b2451a8f4c34b0ce21c4a5ffc08f17fd478603291e0a3cf16ec2da85808ab71cc4300855b02f2102a7a2cf4503e947967b681629377026c4dd51e18b660e42865c311219546de3018f79236e0a0a8eec5730ada172256fc63505752b5656f91d715a9441e2c69106a3b722dc8eb88a4a35346a47bc51d9802a02ac0f98f78a3af18fc05b51d58c6618bc38951cf8ce61c4c31984b0a39b119c7174e4988d639228ddc80b047946de055823ca363099c8d351afa032169c73780651ef1469e10d8f74a32316a40f9518f8d3e40c28b1c6290c4e1c4a8afc215208545362a68fa2a1e71cbc7d1466f8cde19b42c050df85ea20b286bc6710d8d43163008a138e561872489c91314260a3c4904aaf955e476a861c38d21c642d62d78712a12b45bc2e14ff58ada15ec7fa4fc19f82172a489c2a10522244a242cf570d5a121436f50918a8e0a1c30690e2a00b03cc077834d209a064409a865e9feb1aac8e74421886210845694fcb820a049a7e3c627222d3f0611085a90b853ede2ba85c285370a6c8d84fa78aea39ba766c07f00aa016c2054eb98726017c3df4dfd80b601fa6f1c04506e937762ed83b29b6314943734d258b7616d47e64ccd820a0b920dcc5b70b7a3f32076c58f08da031c88440e7817609540dc8072800703b400180e6998f169c2e34b0b840e2602556c0c7018a3a2a552c5a322612a6623b819494e716348a6416d89de05b22ecc5d914e52a5e33990f29303162458543ed8cf60fb222bc5b31301042e08584568b9b0cec2e646698a7e19a2549cfc107832a4c1e983db0782365254aca95152e0f4c1ed8d78952f35fc1f08eb6952b3b1c75e83d51b09094602091b8849b093413182511c2109366b4824d1a952a4e54983c307aa3bda549cd9d077a36c2547c05b22c52a2602c8960950b0f146d54a7988de36622d6c5ad03dd29ce2d6918e94d3168c2ca85c6940b281417589f2947f39947e38d1c934311c42328d24855701447d641b99f4a06e20cac2ab0b1e00ec0ca4995818e162c2358ff49307376c6f1846b1bb925b6063846d1fe9259e2358fa692c316b40f8494b805e3e9a446c88d08ee11b4766488d9d7e11bc75c4885910a32fc663846b19992216442847708da3492442cd1508de343a419c6230c891f7e31086448faf424426247c788023f2a3d1cd4b0732353231bc63723991e6e01b8cbe8f2f161c7ee471da376095c6dc825523751bb60cb896a8dd729a409346898e221c3c342c0d708b5107e6fe846b1bd90c8e1158137066e0c8a15ac22b067209aa10cc71d20d61e6c3cb41d58b420752054c28f1525028e0ee87030e121e844d385fd0c02028c0d28219234e02a41798105213a457c3a98f870d1209bc13682b5042200740938fb7097e435c07c91690766204210cc0a3034a269c30081dd0e221c3c38480a905e6041484e915f111a008405a8191062a0c2c13740a9934e028c25c8601015217c414786ec815302a405189a7157212e4300872312ce20743ef88848153269c05184b90c0217c453c89a70c02260c4a580a9014612e44ca897b12da1bac2f887c681470774051841f04321e8c3eb91d3020a1a1441948b1833a026485a46898ae2) (q (ReplayFast.packedGroup 6 0x3a421c4c3e107b61f4c74483cf1d0e10d41fb83eb00523a1402885a106b606a400f8dd50062092460d83e31d1a020c2c1861b18c61df43da80090712030c556849d099e15822c1c08307c20f6c3e98e89079e3a1c21a83f707d600a474280510b420d6c0d4801f1baa00c41248c1b07c63a3463182770efa1dec3da80090ee20e240618aad0992127426781f703fe11842e58e810d3a47522b0d1d508c110d61f083db0fa63a240148e8508721f4c1f083cf1d0e3d34735808300a20d6c0d4801f1baa00c41ed8e890492306c1f18e8d0c32318c13b877d0ef600243b88aad0992133c0fb81ff07663774740869123b900a63e983e107b63a241248c1b07c63a341e78e8707ea406400a8063076a135c0c885550ac1007e014801e835b02241fc83b4803f007c3e983e107b63a241f1854d1d19007e3e983e107b63a241248c1b07c63a341e78e87003e135421a8f6f07c21f4c1f18e8d079e3a1c729801f099e135470b82c707b63a241248c1b035a15841f583f507f20eac1d68e850b4201442c183890f6e1dfc3b6862f0b9642540fb859513023852317c7d307c2394c1f18e8d079e3a1c7bc8c631cd6449c11d8321066e0ce42974583893a13122b0c3e107b61f4c21b8e88886b18641fb8434835b1be430d862f0869007e70b83e107b61f4c74483e31d1a0f3c743801f0ac21be430d843507ea160c74581ad0d1715d42b785c28b0711043eb4561803e1f4c1f083cf1d0e0f8c7468e170a52057c29383db1d122a741248c1b0ac2160c3898ddd0c5f0fd43eb45839c2e1c047e386e0803f0f8c1f087d31d1a385c294815f0a4e1ca400f87010d161b8200fc3e10fa60f3c74383e31d1a306c1248e1707b63a2454e85270e520d9438985db0772007c649843e8ac347540d6402987c21f4c70b83db1d12092460d83e31d1a0f3c74381b10b5200a474584cf035a2a742b791d50c5e186c2a985c31062149a014c56100510bee26a8ddc858f135c0ab852880531f4c1f083cf1d0e0f8c7468c1b04920f6c7448dd719ea16a470b82fb00521ac433f83e107b61f4c744824918360f8c74683cf1d0e160c2ca8f650b7638542a6869f0d361a3c89a8e8107ee0824389898109aa1da429388010d7a1902014c02907c20f6c3e98e89079e3a1c2e48595058e3854742804f0176081c5e78b0a85f71f4c1f083cf1d0e0f6c7448dd719ea00a40fb82131c2a260405d876b0e920bec1638b951d090bee1e783e10fa63a1c1ed8e890426385413185ef0b5206c470b836507c63a3417d86bf1f9a480c34c46bf8492306c7b845ef860a1afc13642fb83ee0f843e982131c2a26043b388030ec61de41e78e8707c63a3412483db1d12085474085a90362385c1b286110c3618642e0834f1d06057c17d85810a9a14bc26281b90fc90bee1f087d31c2a098c2c483cf1d0e173c2ef85ef1cd609b435e8ae905f60d122b0c3e10fa616a40d88e17079e3a1c1b282491836159c2b0861f0c423d947488581205e42342eb85db049a38547bf85c90b8619540fb86110d7a2fc44c046b18b8e186c30c86b10bb6177c8f48e9383e6405c02e82848d63186430d85a903620d94337858119261c4c35887a70866149a6ebc2171bad385e1f087d307c6122c7464dd780b200f403f47d39eda0f8c3e990611bad33e616383f51ebe002c006912107211f4e1f183cf07b640b43e9800d19f23d7c24390711d3533e68168487205a0f8c67c848d1d4933e61f18e170b2633e270bc3e3205a118c0278cdb1c2e024c74f47d3a05a11ec89f87d3205a0f8c84347d3a1be1f4c0278cdb205a118c1f1848d090e3a940498e168fa740b41f187d3090e3a4a3e9c7d30ada3d7c00583e3079e40b42b9839107ea121c74b514f87ea0e4289fd02d07b60f8c2438e9aa1bf1f4c2b6902d07c6121c67cd0fb19f11f4e816848707c61f4c8168e9f88f63a7a3e9d02d08c611040639061091a336c3e95087890e3a7a838ce97058e3a4a049c0c706be00c40d380a71f06024c3b147d3879e0f8c74b8e171d4a3a7c1dc8621014e131c3e9506d8f9a1132830c59320a140c63158f8d899e117a7b2c5910b263a427a4c1e1050d3cde33890de992f18041c5840a99271ca430c920c990f003401f908698ff12e46034c738542255a32ed1630b22197432b85b50c92176c7bf4c6384ee45f23f2c53d20d91f262ba856f0b910fc631a82c082df0e9c353813109f603043f2816f0f920fc2180c12b06012cf631080c716791c6606680f902264182266c4f1074e03062a480c109991b3638c86cc930722344c14c538ae615ec15f810c987730ec6e38d9f07a636ea628c637065d311e1ec83d71b39166e06582a70b3530ee61d83d518830f8479b4c3b9e1a0f6c7804c118e122a241714b638b7216fc2c04007800e2d8a2f1c3d30bc509961328d46981b057c1394c0187aa0f847224be18ae615b42e14b9f869a1cc43018712970319c41704b458b2640c251ecae702c109361268e751c66092c6ce47dd952615344084735835201343ee4249970228f4124823904da1cd4100915d16891cd651e8c0d18a61cd48be877b0f021dc412482410472132461d8b9f18820f6c62383f517c22d1405d8f8d05452f8651e8c0d18a61cd48be877b0ee208e42648c3b173e31041ed8c47177b0fd48cc4b9f879e314a51ecc530692) (ReplayFast.packedGroup 6 0x152c3f788191136170485088ff175e230c1798afd1f45226e147889b0e56375a70ac3991b41384e39590a11baf18742e080a29bab0d941b392089abf08fc1374d4986c60d9447b4cf586c60d943008433080923ae28a8bc88fc714c429a85370fc62362465c867214e21c2462c36506ce231485388ca917b22f419788ea99270d841b287dc98eb27dc8574c59908a0cbc42747258e42150a38fc71f11f61c9447e471f8e3e1c8447c4bc986ca0d9c7fd4a8f8856105c46c47c3904a1f0a519cdc5017634a2502c7312299280628b877693ef18344fb49f986fa1bbc85249f786c60d94059840c907f27dc14e828d107d27de41c828f10c126ae1b183650c021032481c50309ee23c247bc6010809202638087d68fc712e446a47778272422a374c50f09ee23da26cc19f065a43821cac36106ca2042188c0b30dd10c0e7b58f8701b23dda16fc67105be16a408642d78c66116211ecde302c5024e1888c5909760c4411e8121012508f62d78a33230608367aa907e8127016c03f800d01260c444a28901047a13641a6907b060608340eb91ba841b244483d890100b601fc01e8c59140e08345478a00841b27dc11e90e705ae06043f180b313f20834173839514090b5e3fb87a50fd61e44083834d1ef202e47aa877713ea0b5c86d82e113560b9c8e04777865a1a9483b430381260a6448a420d901233bc1938161135504463f587910605024e18889451202136462c834d20f631d43f191e11eaa28cc08880930e262e7c395820d053a186c82382050c2e0a5449d893519de240a30bc1a121b508364a2890118ea4784188834d20f63d5451984d901261c4c30d872f208e1cac5cf8c59047a04440e7916b053a08345e4893b0a1224d2106d16b00d2185c5e4893505de41243bb820c979346041848c9281273d545198901047a1774049431b9c4a4612049c901047a31641a6907b012508f67c887e30509024e3f18f5502222f2411e83170636024a649c12505c1321e19a910a89b313641888c750fc625144808bc92126478402d807f228e00f40208273102201441fa8ae921420d0a574c1a120e51366188894518ea1f8c8f08901212631641a6805b00fe451c13984d90f7e048405c84d715d113668a382730fc6415c1178c591eaa04445198901212612ec1a6907b0f92186c38986d50d7613646a44c7f865a402263ac31120fe4662631c22b068609ca62cc54720fe1a8a4a2c9450b952f260068dfc95d3003c00681590289136e38984db18450c46401856100b601fc01f85a72332301c4a291dd124e09cc1368311190e186c1878bc900b601fc020907b024247f454943119792016c03f89270b4e2514603890120f6481401f827304da0c445744bc99006016c03f803f047207fc0fc81251791308e8ea845e941b0a3c5064bdd84da2bbe893881095d347746434a8f8b4e31fa534c33720b528ce2d7867b180d26ee1f083c918e926262ee8311047d25262848503146925162d384bb180d24063008a8e906333bc4804803922a0a3c50446bf8b1e1afa1cad07f07da472c1ca82870b5e2bba3e9c929053a27c2358c7d30d62257a3e9c29f0542245230bc923052a24e216bc2d70c2d1e0683f90670f011ed61da8a928f033d34141477d810e02242f0477b8c8e19342c046bf80761afa3b8cafb0856257a35fd0b306e11ac614e8a248d33262414e8a328cd341fc7a6465d869a02ac04681908c5f0f6c6af45efa0aa19122c1c28d053a251206bc57b01ad158614f828d053a25222aac603014508a617e8bdd045112a62c78c58890304147094253864e094a21ac4cf0c6d0e2611986b70649035e11788288053035c26784790d0a3e34254857b00510b6e4dd892c83531204818411f8ef61e0415140938322047c170405187720ea46114029a2a6064200fc7d307c20f3c74383db1d1200a472981a91d0a0f8c746801f00a216a46ea825d0712024c00a808f03e20a1430c8a690bdd024e04982da87d7176c26a83b885b70f843e9801f1baa00a472983cf1d0e0f6c74481a91d0a0e242d481f103e60b6c1d44389806207dc10b821319ea385402780e683530fd48f040938fa60f840148e53003e3754018804b00b233d404981f70426039c70a409387121f4c1f080291ca6012c1e78e8707c63a341ed8e89003e01442d481b11baa0d941248c1b03de0ea426784d503523a2c1fb83ab0a9a10fc30d871307d617242ca8f651c2a11bc04943eb8b7619ba1d4cbff159e0ed21c4c7d307c200a4729806500c201641e78e8707c63a341ed8e8900a216a41b2824900320b6c1da83b90ada176c8ee866917010b6e1f087d3079e3a1c1f18e8d07b63a2400f80291ca601442d48dd50492306c26784d5155a3a2c0d483f70a9a10fc30d91e90b9216547b28e1508de0ea20d4c4d709aa16a47a69067087210dc142861b0aaa3d1438982db032101461fc90f080531f4c1f0801f1baa00c41ed8e8907c63a341e78e87035200a404483f9035a0edc7a684cf0ae639ac5568e8b1cde020c1af8e8500a200243be8c6280530f843e9801f1baa073c0148e8500a210d41c48e6b07d60f8c74683db22563a221f5c3e10fa60f3c74383e31d1a177c047917b1d162ffc26a83db1d12454c0d983f706ca092460d861b1ef210cc893823b06420cdc19c82672432197470a84630126))) (q (q (ReplayFast.packedGroup 6 0xe54435402382e2008425d84c309820f0443a886510de21b4011887280d717e4495402381fe19ac29a8869106e02941ab836506ce20e44fc806f00d60674011886b13ee26ac43080a10302140c2a287ef0fd61fb43ed878d02e6201425184a105260b2c16680c90b42111443890a709d6375443386a110f20bfc097871b0ff6002441a85f50e810f0600d81710aee07cc1f483c1053a21221f4c69f00410f0610080a506c20d8c72b83991ca90e564fb883e86a727dc46d4351872e340a0b8c02105ea02941b083650a4105be335829282a70cb436640a582de22840a983c113ee1f8c1a9835105ce00841a7836506ce0a7443584bb0986130420e80a51c4a21bc439886d0dde27e42a588650fd619c43e283f30de61bc4251849f02e2110c58288ca82df00844508153078227dc1a983511072212c25d84c30416213c429837d18ea0e820a9cc93078227dc1a98351114200840a9841502de0a8446d84bb21ae0e520b7c9f711421054010884b10a6215425d90d7101a213c0b78844878320fc0a98896872b22fc47c909711d905be3cc90a482a71704010413d8b82233a088c32d022104c62d080c7055504a6310846b220d036e33882e2804710bc44e402180420d841b283c08043104c2188129004604a401084130262036c218857f0ae20d841b2836702a6195409e8527214e21dc46388c90d421c8431f86c9206e3be20a9c02122ce104c09884310afe15c41b0836506ce196c09e81531de63be42378de7113e394c3fe8d951daa096443f4153882600842b8857f0862196c1b2836702a636b41f08f2682a70d841b2846b0dd104f61b0836506ce3bd4792846b1e5504a60108413086215fc2b8816f027a196c094413d86c20d941b3813d0a9a3bd42358f24827b0d841b283671de211ac78e412986ca3c8c2a68f2a8043324c20984310042008e2768903179212c2010c41302620d941b38021098e429c463802302520dac462412986ce0d9485381311eae216c0cc8dd502521ab406d87210a861fb43e0875f027a15c42bf843122ce090438f8416827b0d9c1b290a710b6006c1b08013110204f404e8d6907d2093c0a9402386ce008421883631011008627d84310042149c1ca4021a2ce26ac0c0836313ee10c42bf8023004215f41b387390fb21abc3fe823b064a1ddc15e47fd8d5e0ce481947d993ee04c4423828f111513ee45183a7115112c6258850f09f6217a3bbc32f09891ce6218857f0ae2196a38fc131113e0ce443f4131886215fc2b881310caa476c1b083650dd11b263648fc910551ba68c690371df20f3c6cf45f38d4a067c63f45f1852619443ec44fb89da1ddc37444b18a261444474413182620d9c7ab84b110b1133639c80768963036c391832b0262375409488eb1156477c4214413886222920b7c4ed072905b66cb88b71b6904c6649813111e210c446f850320921fbc40c80db11e21c84218836306ce13141978baf117504c6098843109e241243f587e109f605bc4fb816d111e0a3c426416d81b605b42098891051e22220b7c0db0862234c0b68413117104c6098816f118610da0b7c0db0e46352446c816f0bf2428444a44138e4221748244293888635f2098c0db08620d8c1b283670262218c14988e511f223cc0b688ed087e12c2149c13110c627dc20984cd112a0a4c42944cd8d4e14cc4fb871f01b60d8c1b284f10852150c3f984cd0ffa17c421f8404899b1994333888905262242209c89305262142098c71f026205bc47982a110a105be26684f1082605ba266c0db086222f43ff88e282631bc42f988f911e6067c20981310999218e38f80db0862234c46c88db11ae05b421484ef1172150c42ec7ef10322eba404c80910ed215e6cd8dbd08d6371220bc65b2065036e42b82a111fa105c47d842b0862239c281819d0a8a1fbc40c886301b61af442e40db882e23ec21888e70a060d841b288770a4e036a43bc36506ce13ac5ae84e290c710c41b183671011217642b841711f61c9c218836306ce131414e832f10ee230444d8898882f459c67a88dd0862239c20b88d110ba280447a854d10c5217621888e7082e234442b836110ba229e04c854d1489105e453916719ea237442b841706c20d9477883a711ea280442e80991b2d229e21888a711cd22de2358dba914f0dac468488788d63cc2431c36106ca13dc1d3836b1de910c625b88a710c6221c1b18365097e22dc47888530862459c46a8d4911b20e9c787837d1199235645b8395097e43c4461c9f7156d10c625f88d511f210c446648b79086218c8b386bd0ae215dc2e4889b157922762158848910f14645e44863916e31642bf8023016e1c5c25b84bf114e22ac4508e6f110e27dc451819f0832152c3f787db214a227453a82e705de230c4314a7593ee228c0cf87170832321c53a4e6f851e210a643c36306ce19943338c8698b321fc14c8842951f0bbc67748d5881e352454748bd86c60d9c3328667117922e61b1836711720cbc46a489186c60d9c62c488986c60d9c444832f112139ae0c28712990f227419788a686ff163c1bf4ad1990e2b42729c023002645d2113c033044d3896437837d10d5385e10981f29baf163c0de41df8b42077a47fc7010dc122662e0828f175e226244dc89b0a8227dc21b48c383c22c0481f822b057d226e0ce87270856) (ReplayFast.packedGroup 6 0x2542c6806d05ce40ac422835d0a7214ec29385290d7a03bc320861f057a2132002c06d05ce21141ae85390a7600142938529032a1c148154195830a01b404a8209005a069c1bf876b0e9206547cf8876832b01b404a8209095214ec29c884506ba001429386bd032a11dc1bf876b0e92163c016884506ba21c47cf8bfd0fea3f845db41a7830a01b404a8209005a31742c681bf0ed61d242b18f9f187d00160c2806d012a0824422835d08c6121c2548c5d00da02541048463095221141ae858d21de21c4002804f22122fe42b18495176d065631085ee830b21141ae849700da0b9c815409580da0b9c0c5817d10e6025433f86fd16762eb443c85630d2a3db45eb8beb17a6214423583991295025637e884506ba14e43858563012a2eb43fa848b0fad025603682e7226d01b637e806d10de02544278bd2812b21bc34f90450dfa01b459d886f0ac62f5c1cc811d175a21141ae848908f22fac4ca8bda80db21bc43581850d3e1d8408e806d0d3e41142318255032901b61b48359005a069c422835d0a7214f41cc84c508c6122423c856310c2317c5db80c7100e03b4074806d0eae025439e4761830a21ac3b083990ac62e2a3b0c86f10d6061408e8b610ec221d20c2c86f030a213c08e8bb4830b21bc37e884506ba14e429d818508c612242438479170a315c62e8fdd189a3e5442480c70ed23e0c40090bc830b0384422835d0a7205f40c2853b0a4e14a40b08327067a21fc4278b8504c6315a43fc8450a7221f67238a5690d721141ae8b3510d62d242438cd516960f3c5aa487b8ade171243cc84506ba2f6c3fa8bac90ef302462e858f10e121d610384a890df05f40c5886f10e70384093486f8dfa2f2c5a0884506ba14e429e8bb1091621bc2624871805a07f4876486f908a0d745d887f5185a00b433f86950ac63db46198c29184a18841cc896690db162c82946fd90da1bf4422835d091640aa436c70f031e21b4021885b0b2a072c14390450b82269a436d02b0dfb086c37e486b96aa0f8459a48698ada072a433c5750cb51bf634f884506ba1c3c37e853f0b9643c430e48658a7214f429f8ae306fa2bca431ca19053a254a427c84506ba121c29c853d0d3e1312331c2150cc5125e24b884e90c32d6c62e839918d9217e422835d0912213a42ec02d0412307a42dc59504263f7a42cc5a91c2d21562d485c690a7295452b84f314b920ce2c6883290a318843118bdb19822f1a427c6952089213630f86210c46409460e4505930a14144ce484b8b2a2b22423c01500fd211629f853b108a0ecc42348498c42188c6268cc1183521164228847908e2e941e68c78908f0f8c1e58b90908b15b429d853f076a3e2c4228c5707c62e12422c3dd07be2e92421c37506e6002c7cc483f8ca2187241ec66b1af920e6147829d1421091e2ca82468453188c2c286c30baa191440787790f0a08a241bc0ad01621b3a41ac0c708da112a2f7c58f007611ac2f7482b88f640b23d0c5910d2e45221a9c7a106a621f2414c7310c0210cc30e406380c64582190c1430d7243ac22e832090331d7c0b1423b811e177c11d4815834205d40b0416581620092096c51b02c9030609681990181091e10d8fde8003000400280e8823f091c08f917c889b031c226431386260d0a406c6ad0dc120262c0880b0b851ffe19e81688ef718b42cc8f6b0576003c0f081ca86c716ac85a416f86c605ba009c0130ef51f8e009908e81af004c06b47d980262d8a324c0130c911f16009921a8f33004c901478d802647ba3bbc01314791d7e0098ae68373004c0dc475d80263492337c0130cdd1d0600990048e73004c856471f8026479a00cc01300311bce00988828de3004c53046ef8026405232fc0130cbd1b3e00990d08d93004c80646998026289a328c013208117e600988288beb004c7f1416b802605aa2f8c0131f99042600981088207004c08145e380263d62012c0130049160600985808aef15dc7a7457f84fa09b4545457d84aa095c6ce457784aa095c6e343d7830639aa1b2c3d706c915c619c88b28ac3103c2f1455b8d5a42ea0e9c03b03a5152e2c88aa48a8700ec6eb450d8162325a27dc6031e9113ae2468c0289cb14e45cf44b18866156a251d1ed189112868f68c7c893f47b45c94445a3da3202221d1ed19050d5e009827506ae4132218c4f11ea1105e0b481671d8a204424c86e6882710cc84043f38e5a1d72134c35304d20d5c147883c87d304e428d907882cb04e40d0816487831c6c2a54395836206cc7c843678256477a1b2c3cb07c636aa1b1c65110290d8633585f086af06cc1ab8add035e1e8454543578f4221ec1a9c1af036635121a8c50d0d9d0bfe3908a6a85db0e6401782c503be0b2e8928774855716a410b9026852712942a341738072162c17641718982149a09ec179025f06040b14041808201fa07fc0130d661adc8f340c98b420aaa052c72f1ef902862b0891280df13ac27286ad0a5d008e57883351391008634c82a1053e2472009c0130542210a00dc58b06e1004e009801b02e2008445f88550976130c47688f913f20d4c44b401380421704009401b802604f4010401380de008c1ca88490026006c03f80a1192610da037c29d00dd0286052802106c20d8c34f8cff06a23402037c17110ca20e443480210976324c437887313f2)) (q (ReplayFast.packedGroup 6 0xa2c03a8217048241fc8b581dc80eb0a2c0238241117a1cc47d1843300ea08547bc919b1f2202ac7a690cb0fba13ec81649678e4240f487248bd851601d410d821520fe077621b81dc89f7121c246907912cd07764b8871c80eb0a2c03a87f509f6077203ac28b069a16f41a980470482044c08c8ac91a8a08840f1827b00e9077614582410b8207743fa8287042622f44e048cf896e19f424b88ce92cf3e6c1a349658bc216024a5c11d04412506481822092570dfc7e24923a08643a21a2c5b501fe063c1a2491386d60922464ccfb1d2a0e6474747978b16163c3cb8e50864b0c9435988c89213164424b865684ab09547b949038b52106247ecdf30732332a47cc6b30d6e1f62282c34902fa061428247a38bc21e3212bc70111f109562be839904aa15f41cc87a304ae369a47dcebd1a0a0e6476143bd877a36ba47cc5e1114123d606a884e91e71ae471b48f18a724072476c123023a058a475c4971ffd23a6002839291cf125c32d856b0cf9095612a91a491cb1c1440846838cce1a0a471c0431eb6122c44d48bf8daa22fa44ec89d1021237e450817c91bb1c0418682e083e701740f948db8a5e14b423c90a691b33ecc51548d79e9a1f7246ac2d502f9234e492863f1245096612c8f3c91a311cc20f4677883e11dc79d45058d661602279c7e50cee1602218c8751f6625da14cc047064e0a6448489850862261a277c50509de13cc4c648cf8a72126a466c9df164233bc59248cb856e0c94464c6b70b01231e1a683631fa523166d48d9f073232d212ec57304b9230e23684771b81230669a8d4308d634f245fc6db02f922e68e48df6916f34d46a083c71a7122961b18390914319e433a85809133176c0be457d8afa46aa187c7e5205d09762bd867c84b72a0c696825d1ba1096623b84751e11094e214895c848b05f4192835d0cf901d629e8131061e0cfa023c25304823dd41208075048a08ec129804704b2226203ac24104a6011c0fb827504b222dc2ca916b04263d7456488a520fe228400580272032013445c839909921dd43a4914300ea096c69948bd85322ae212cc8bd069e096245ec21b04a522ee0dc86e491733b6c12e8d8a916f3b6412e8d88916733f475483991d5522ae6538d79073235ea04ec0870169026e04e809b120d22a6089811902612296685825d1951228e7a68a92913f227c6c748a19aba097472d489f817a02ec683425b84ba02ec6854259913e096c12c8d84913f35dc12e8eae913b14b4297879914e1226e037852891333b7c12e8d8c912f1ca43704891852a2242190c14308a60c8244ac4770951224e0d080b891230a6448c488f869a09f42d485c3111719bc0c74889801e213a129d18104a63f9a441c121022a04c2440c75f026121fe068802490f304dc0b148778be21b7a1ddc799077521d64b282eb12f508d61588235004921ce0318a4a90e33e0457b44e38f32138a437c6f90e121872435c28d128d2196136830f04e521862c68037037d217e3608c1e90a343ac893430b92820a3448c427186160c54138484f86ba0af2426c82d1e6e16942e443bb8bb60eea26fc4df07ad0b9679b878f0b9216941724849862e09ba422c79909d120d62e491dd06fe0d2411f480b8986172a07fc34901fe05f209fc17d0dbe0d241a1413b827e04ec01248099f6a10742178a2e8feb05e484f478f8696041409847618b4e46d23a0c3ab0d6a482c206406180c20174098473d83023f44762860508151c661cb886c8e27188441a470fa07e0fb422e441f883e1c3c6ff84711bd51c3e23284671be1107e20f8e028e17022c0984705876e0ed42ed84e68c5309f48d646278caa1c1431386290c32186c0be47059f6e195237ec58903751a6650a806385d602da002c00500c50d8e00283628d2300144044685800a2b7a32ec0050cb9136e00284da8c8300146114617800a185a31ac0050e31182e0028f6e8beb00145c343f1800a0fc2014c005005117be002860a85cb001417245b1800a1a122c3c005239d158e00291588a7f001484a453d800a1d0229dc005235114e600291d4892f00148b14495800a430a20cc0051e890e9e002917286ff00148b741d7800a075a1aec0050c690bc60028698849b001454f4057800a015a0d3c0051015065600285b083230014348418f800a17d20c5c0051efd06160028fae819b0014066417d800a1c4a098c00503210256002806307210016002853f012a0d64387818f0a7605f442f818b032a069c63c8ba5178632747ce80350b1630541428fd90766020c0c28c8b0b9e30143108130834f02540be885f031606541f080950b0e0d64002870f031e14ec29f8bab16c22cdc5c880391f3a2dc41428fd9076a17540c28b9901022dac31080c8832b02541e3809507922e920c5c0950a7e00148cc8c691715061602c82172105025604a8005108a09441ae417d8236001204ac00522ba02540be8c451f3a09341368a4e82fb025429f8ad30a760e9c56b4095800a41ec61f886500d20254002907b187e05f41be88650a7e10bc4aa417d800a41ec61f88650a7e14f45708419000a01a404ac3a30f761fc41f2406d8aea15bc2e3400590d601b4173884506ba062c0be80050916049a002c005030a01b404a8209005a0b9c29c853d098a19fc81585631eda21842c681bf0ed220043c782f10586) (ReplayFast.packedGroup 6 0x247a418c91f1062249253ac0b1156907565d881d492d702ec4b5491194ea08845518910980302241dc4bfd884e108c48f4091830e0242506ca0d17fa0f7c1f08ece97fb36141ee8d8297f31abc19f4bf5a1b217dc6ee4bf19e8e362476c83e31dad2fae245852e97b714bc273467386a6449c339902e861f44a41874bd78c96194c2c04a0d9d7a3aec1f18d7886170c2c5064bd38a7211625e5c2330b012f260ff820b19c928365068918978f08141058cd6978733fc05d8d78976f180c3f14bb59a0a080472c4bb199fe080472a4baf9d72488a5d6c3af00492eae5f881bc974b177435d4b9f8da6125c1324b9b904a102a5ccc5810536175a412c5a711d11d0641287409727102c5c8c0b1210529c653a8a71199d2d561bf85809457228417142898c1a0a223cfc919085628aa144c0b305111a663cf85808cfb16a4749426582fa0d8c33e410d821a405a12fc26516aa097c711426596aa1a6413241c9808607225c5d083002e314a249c59709252d566bb8e1904c63aba129c42d04a52a16379840490432e2c1c9456190420efe2b08c471e120f6c6cd410982120efc5428b549133462444c4b8b9fda0d8a5c3cbff08112a161ef8a84951b05fc5464b8582ba05640984b718da60dfa56fc70904ad23462b5905e9173035456f467794063de4493441f8cee107c23a88d0916f22dc45c83cf07c2379a5b5cc6304d92d8e2eb83b2862b46cc15f831504dd26568e2862d01b3036406a899505752d862eb83b8913338b46008d508baf175c44c4add84822b723d3d0670f4d2d6e267845a96ab365c1e68ef09697063c1a14b498c9a063a5a0c309057d2cf65bc83e1185d2c8601d8b2093b7142c4ed48df8696237a59dd08911451e9e3d3817c841b0834844425584aa3bec2338f00966f419c59ac3eb02f919e633c9084964b15cc2b685c693bf00d44ef4b21806600dc69a4add84763512153c2a7229521ee2ba887a95af1bcc2054ad391421ce2546c17702c103fe39780fe846b06cc11a498588de2612060c4f50181092e0828a8c844f092c113477784d21dda29ec1a10a79039e10380e68213103c08448db8a16236a194c32917e923d60c488f482e711dc0b947e395ba1f8a06bc56d01ad0e561ca81b88bf30d4c2fc42a3808e0a8a507cad315ad1d060cc8f968c0b18143a041d3808e074a0cac1cf03291cd601587348a770d3429d40e7805a039a242c51d09090c16023830492cb0d4c4b245838b0624741478a0e86170a741854847801a211a589c33904e52c1e30c861b07ad2c16134865f21310efe0848f1f1b6e0f2477e4109877e0422491c9230b912bde1368309047d234623488d11e0d09ae893826a95e7340c1038e1e95cf0ecc1da8573126f00540f8430984da0c241394739926e1ce20eace6d1d66075472a4ae3867208fa570cc2f04920f845bc4adf81b204c256bc23904022cfa569c1ff04712b261248ac907ba0f7c5d04ac9991e0f845cd40c99bb635e475e8e811cda395475f8eb3006203142ea858501912af62758810911322240e54a2989ca3ecc511496b99fe0f8468246ed958a02dc37689ca8ccb065c4b58cc30cca28a246dc5110a262c8a3f3c3bd11b61f9a406c6e7101a14a255bd1ad002a3832556c21b04e525963288964954b09a43ae869720652a7e1f083c91a31022e045823e8cef3cec33b8f03083d2a2e34f82f8877b389c29641098212401c1de42ffa0760bfa544d1e10b4e0fb41c64a838ca205f20eac27703a913ce279817c945f28bc52e4a7594e233441008e0894e307e4103820519c529ae04683b494c30c342b144d189a2149a52ac3351f6528f624b9116945f0cd44dc4a278d5e40ca50dc7030dc91e8e38087a294230c341224a0997e207020cac239032927de2b9857b0cfa0612084cefd200e366a048c17f01220422199c33313a1271e278850b13651c6e28489f686530ca419889c6800f001c07543d98e36400a1dfc3d9077e0f446ca4a018a16140c4d84655892e19524fbc5131369277e01c8d2c8ce719cc28249ab8c062a224cac3490261263625d90e288e7038c001836b155909662398258930b00ac59e494b87363bb245ecd971c2a32b2448c3b7152522161a5858111420d7408640c986b60322404cd1d0412391212fc25f1b091a6613082631aed15f62cb8f5e80d7287c50a8a09144601ac50d44fb802a07b20e3c1c71faa15b400683b689cb1a641a2c2ef016d0a6e2d2867c8533019c3af429796262c1c37689d6852b228484e42559e1641f46f44075910a0e74442839b1dde37942378ee880df046c4a5404780ea468414d807506a6011c1208927069a180c03785b50e5e16ec6a2868f0c160a2c1a290cb090209ec0d0870a80df0a6c6a2806f024a01d41208927069a011c8ee889104b617d405580b3219646bc12a85930b9216942f784e50c361c7414a880880df0a6c120804700ea249c6a2829704f60d348ee90430b26096c454888300dd096e045919680df0a6c2be80750b520c642bb825b08ee22442408241124e05d47b98127204609541ce81a5235e01941c984a50e3a0fd425b806f05310a5e03a8241124e0a6c02389c11a8a47748db8309207e1a6414b8ab88537090403a8f7485170d3414382830c1602ac865407580ea0a6a0eec7f5050d01d61458075042e2fcc83f8f9111ae))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c3fa824d04ce18c4122903f07da20b47e5801904ae22840d284c50182064c24d86f501ba0ec40124193848a02547e581a506a60a8c2de882d114208841d0824d04ce186412b8193207e0a943fa863100320c9c7bc81c3081e13b421b83af07560094158847d23a60a3c4e188b1152111f64ae85450fd61e444a88fb112b50f961f28fb3051e2aa21f2c97b12ee29fc4ba40c1848a0fb404a8fcb034a13141a982a30b7a20b411083a1049a099c30c8257074a064c33087f51ef22fbc0ba861b081e18ec4848ff908fa0ce47bb80a90182474c4b383e5051e1fac55389c515661f8427a901e818325741b7890d12de266c39386a701810dbe39086c506dd02a6054895286df1c843404245854602541268bef044216dc2de83a10c32186c1a98245068606e40be86651f36153412680950c3618641d082a30b7a16dc11087f50c6209141a1835303722fbc0be86651f3613b433086bd0d0a099c19381750386103c38a829b098a187c2bd853908c6156c21b840d074a0ee4040876718362ae4376819d0a8a1fb43e087ef0f7202dc1f389670c4a0e8c1f0836f19951d9e04a861b0c322fbc1518353049a0e842de85b704421fd43188245068606e40be8665038605d413386850e2a13142ad829b0af610dc20683b90102187c193840f01921d9c3c1c8fb07c222aa3b3cfb3052d1c561a981070f1a1e8c253806701be2eb421b4665892e445c25b829a848b099c1938bef0fea05d41a983390a0a0c9418688eb0cc2213c7d48245117212e425b81930cca14bc20f8699816e0bac56046659306330c4664631812a0a8c11083a1049a099c5f781750b6e16f430c8353236a049c0c981a50c6220b454483f504ad18c61bd83270b6e16f430c861b081e0d4c31883430d0a1af40dc817d09560e341328b9f098a0fd430f85391f36118c276852118362ae43768545116e1ba43f787b906de0e7a318c3530a0a0c9438084ab0c620992126c0950742186c30c8bef05461c541a985bd0b6e19dc33283ed1f960694262882d0cea05d4126903f057e3e1c24d88a104de177c3fa8f79003a1f9a332c66506a6025430d861907420a8c2de85b702ea09345f787150cee1fd47bc86850d322ae47a180b68d332b4473f8dd911663aa44368eb08ccb025430d861907420a8c2de85b717de1c543fa8f79236a049c0d283530c3618640ba824d0cee09bc893889c88bf449c290424d849a2f2c34c42a387420254207861123ba1f2422f832714ea3eec5388aa3067243fc81f84e5182a2fec13a866511f642dc45589810ece1e0c4b582a28ccb23644d7866514592fee5fd8249184e2cfc1cc830a984b124488b4c15900641fc8d74bfb84da08fc0458b9b810e22a2551ca751f76117c1d08343154608ac7c84a759736165442684e50fea3de453a880296e32dc418c4b9b94e22d9e3fa8b119ef2200a22fc3a108be11867dd827288bf02548ee83a10c321fd47bc845f1dba16940eb82731f722fec137445f8742117c45e884c88bf2fbc04a86190c3624243fa8f790f9247741d084e508c22a8c2ca8fb90b9209bc006800f0b4a08fc7d5845f1306160a551ca711005118604a8bef0c32186c48487f51ef21f248ee83a1096e12fc14d82731f7209bc006800f047e3eac230905c917b165413943e781760f9c1ac83991ac234dc6b780c50e69212e2f68644874322f442583a094f710cc1c648bd8fea3de4409c04720d111ce1cc8d3686df0dbc1b6864510261d6423980e9013203140638d72902b06947e547159212125c60a91168cef17c4370442f895610321d0ca710442011c4f841d58fea19da04acc29184a16dc6198b9b038615540ea83a101de2edc04a815f0ac1025607a80ef03420d4c437826f0c3a1cc40898095224e2a4a04ac6ff162204dc7d480950fad0e860ea8c250aaa284c30e873117d615820eacc250aaa30a46198b9b048216dc2ca81750fea2fbc1d081a12046205444991b5064e099c53d861d0e6225c40ea8c1b117a2ae20eac611154607546818ec1073210c21d0c7f51ef205d45098353152a306c55c8c3f064e099c1a1861d064a1c543988fa91fd61bb42178fdb07420dec45ec7bd117a02ec1f08d0c874343943f787b9085e06741d0839f1fae02ec6b58d3b1ac636d46dd88c304ee031c3108b66987f2ae41a7889e812b00140988095015a0092619c047173621cc5518928913f227c05e80bf195130b639588ba8ccb12e43324c29844230965cd84e51529308e450882c973721bc4164a7b82ea1fd45cd4a5f94be0bac53d470b810e1c2a60dcc1b016d307621184271269306e1758abe8d33093434c4c15891222ea312c625193d0b6e0688562855f0e341c78573055d026e04d82da98130f54798846d1bf5281e1e98db508da34ea45dc353117527fe182861c93fb06e47cd44db894e136a4fdc0bb1a210a667a5829893eb153450649f3a24e09ba1b0c9f3140e27d44fd89ff06c227f25e4c3f902612ed6231901d13052ec6369818a974b0c5c5d24b39a42a149a312cca5194632ac6578625058a11b459c4ab58e5e0d4c07f856294eb2ec45da83e1156921f65e4820b10f914ae245852a924b02ec492410f821e29d2602cbc9041607fc674839719cd21f60ff8cb919c205cc6764853a316214c43e4c0399d609dc6794ab5994e08046ad49259f66) (q (ReplayFast.packedGroup 6 0x53c698473993f6366a390cdd91d5a05346bb40bd817e02f46584289970e0a22141c3050506184a38ac047233919a6334823a8deb0bcc7e546ef83c20fb2376c46b0fbd07ae86981eb0e121ce2176c20305d907560ea8ff083d307a403345458a261512375cad11dc1101e3df84070c120e4a020c059008107b67aa831103d91086482850b12b90d86204845706c1106e20d8421238d1b168d981628837255420d895e8d4f1a9c01880371aa11a9e6e780331a750e261c483428ce70afc18744ef83c61bba233c4ef08cd0db61b682f88ccf003c332c7650aea1ec2319c75308190c36168830d02f918c61a482b8850308b414046258cce2b0a30fcabb12990c7e567831e8ab741fc2ad83ae8bef08ac86645ada12202bc059838e856f17e415b82808ab712e42a3431f863e47842b58f608a8b13fc597453d8436464a0fcc20103f2335a27cc669224d13d668d8db71cc6390c02680e688fb345405d8d9e85030d5c1404467930e268c27c899888cb36dc05d8d1a886300340e543e78a9a107a1f2ccc9017634fa1ddc54f16690ec683f8438875f2b3c5ff831083cb06cc0f2827d11150e9606984da87470a8457d43a198e62bb21c0cadb0542254a1b6c8a1061d0d86203840501622582192c0bb1ab10c867d98aea863f2b3c8f085f91f4e0a0218ec5250ffd05860c0817902c10c561a48ad083db115c0f685ad00ba10320e8c1d1128d0596056816483b7076c2c681c121fa20ca187cccd05f10b5e8a98bc88563047484c415b82b6055c09842a3884a109c49042999c5a39740fe8d0c849b10b44b942458d5a0b5a0c7c245031e0932145c0170f61095e29c902084a7144428789b6849b473471a42459c9e392471841d59342343c2338d14832706840c941c98bee18dc18f831d0c660e020c9c169202643fa0c7c47108ca392a0c6c0351aa1036606c82bc8193094c3b8408b83d6022a060c34513e1022e082853d2045021e7f78d1307c632aa040c15502e901ae04085bb0b8203240358fdf16cd01ae06480810b821a3c26184c1097603042dd85b51e6e0d4c139826d03261864043818f067a28641a6818d17de44a47bd910f00d5021e04085c10d1e0d4c79b80c10192064c30c80ff04da09cc2608a19143a0d0c0438f79045a1fd4057865e810f06844899127098612ec30585dd1312022c043882500d7103403541938e5e3df4087c8a304d9032604085c10d2a16ec064872f1e6e29c4507810f0c323f7c444887c821f02042e080c90e5e18747be8fa3131a301418540c181021704060915b03a9030608786190102170434a84c109761cbc79b835314e203043ae86e10516249a060c68f06a603fc2dd85b50b82064c060860a83271e640238360821f020439789fe81e30dac2c140c9810217040878fbb021e03c413980c914e202042e084c301e209cc193868f0e5e064c30e81c9081e2de44928b3e839316ec2da835301fe2d2a087cbef0fea02042e084c1097616d418c872f021e3de47dc800f0b062ed44c185390327186454a410f8fea02042e08a71162103c604085c10d1e130c2da85bb06a6030408781c901e203fc305818f0f320d0412f8852821f02042e081d481e318644e0891081830d3449340979182230c53c8d9e812b274c17589d88103025430d86190182068404084b9097e10cc2a680f101de044c04b81550fba2b24085c13111e20224382409786a6030404a80810a9a03c408980f3097210cc91181a1012d03c60d0817502c5025e14c8166810303041d0809506a6020407a84c5012e09bc0aa815f086e043c32f80ad1592224a064c15f1419025e04a80c1010203d426283ed0742103c04b832704ce29c41108a28812f0254060808101ea13141f680f303420d4c04b81570192306c21b810f0cbe021c449824906d61a6204bc35302ce025c3af40c9812a030404080f5098a03cc0778bb7074209cc2ca861b0c323eec2db867306a6055c21b810f0cbe021c4498c2f16f20f3c6154097821e10da040c0c103420e8404a86190c36103c1a981750fea2fbc8118fcb0dd63de4449816114d2058c47a846308f2209419384ed1ff2146c878840d074a449c136859501ba3ee408185b701022e6430f80c918362ae4085819d0a8a1fbc3f687b90f820f9c31283a3012e0db41f08d2b19962f1467d40c981921e0c21883e5033a2b6206ec00d038647741dc40c1812a18641d080dd0696030481f80d10c36158c1a982a30b7a20b445082330e02178433a83150442070c07c8f5b1152122c87581ac81bb03041d08095054608840e180dd08663d6c25f854d01f2007406788e481bb03041d08095054608840e185b70b7a186430d835301ba3d6c13780f1098a122c248881103260d0c0dc86de83270d4c1a489f721d647fc0c940f19eb616dc2de861906a612dc07c80cf01a2232c1a181b901e20d4c3d1881112ca3fe431c419394220c92085c0b705d62b12078c0f10b02042c1fa8a9681e315ec6128f9b086e0eac89740dd81820e841518221038616dc2de826701ba1314078848b176e20442ef902f224e023c19083b881bb025415182210742099c06081c30b6e16f430c861b06a612dc07c801d019e03740c9830f0ce641fc1dd419386a6227206ec0cf0b6e16f430c861b06a606e445d830f11c503061d08095054608840e185bd0c32) (ReplayFast.packedGroup 6 0x22867028d43114226866a18e0520c20f8c701490387ea10da450c3e11be11d9e2528dbc8dc71b8c289850913ad1b8e4ed8b1483af15d41a988a121d2075c15f41f3830e0b840f946e1a10601aa323cf091a4e0e6478b460f8d2a196228fcadf213913c637c87010e1205aa18acc370dfe1c1c371831484ff09fc136410989e213f451d40ff826e0d241a984c30976130407f80ef01e622a41ab81650212057c370876708ba429c29387290a3e191c0d9805d1e6e183a084c4c306a603fc0778137069222a40798165086e0d5c2608de3023a046c0d089a112063cdc030865f01120422481c613120601aa4d0c1a1066e404a4cec5ad211121e60d0887891f3068453440ff834229a41a4868f06a60c1430580ff11f2280a346c06b0c2519367828f0d08de37ba323c72f0692289c36886470c9a1a3454143c3878644b24cdd0010b2a45744b749998df20b4431842e399b60e92048c09115be0b8a42ac21310a9263610480ec92eb164489840e9818e1d5c074496f8b96410c035496b8b1a00b410481be92d3086c7dc49219d4e007c6ba490f899e2ffa47fc5950436463a44bc08d110521ee3958a028fff1be418746c58b221a542448627242105ae0be818b116a05aa2e2c06b087d105e1f08c38863b171419e831d082d171624c833d1b62105a209c33d0b8a1b1420987bf84d21ca42dc85bf0ced104e19e84130b8a2a34139821b043a408a209c33d0d8a1b9c30b8fbf1b62104c097868b205209cc2ca85c30b4e1f5a099c0ef02651b1634a84130d161b143df87fe8d8b149447146178df223fa2e2c33d117a2f9c8ae833d1f762a340b084130342408c30b8f290d3e171481c887b0b4a19ca313c6d70da2125c5aa441797da09ca209c12f082e10dc70984128a471554509441388260c7481686270a4645745f34627825e105c21b90a12106002c7dc8be68a470cf40358aa50f92445c20b833d025e10dc230d0d52065105e209833d0ffe14948168be7074a058419e84130c021ffc292902d17ce431420b85950b92169c206915704dd105e2ca872b04d217043ae8aa5112e248483a913900d507f602681fd0c4d104e20b84990825105e19e8269206606e42304413867a09cc7dd83a58436243a121c59110ce1722097c12f0d2a105c291872d0dbe04bc1a9875c825f148c09782430dce0cf449384170a46090c39686df06a606e2121c41708260e9429190810ab21b1425f84b904863d5c4b28abc825f105c301872d069a04bc24b84bf222d259e2c48baa8d8b0d4c00780171031096e3628168825f148c3738417069a40d40d3825b21020e943018559025e0a12242c5932085105e1d290810ab21cb4291848502d2058c3ff8135082e13ac36f90cb12cd105e1d285230ffe1214408841712cf2b3c30947d98b262152354c6e70dca219c2cc85f084b70e9484085590a460cf412d46358dbe1aac35487d884b7096c0b14485887242021d2cf6d0749105e3968bff1f8626a419d9010874b42042ac872d0a460e9437286ab082d0e96291833d060a2b2425f89670e5a18d47ab83a5090918d60aa84bf12ce1cb484085230c6a40d45d888b507660fe4454463582fa37742ac83f916c2003431a49679eda1f724b2ca6b02c51d96289850b150d0a2e2b7856b05161d9232ac59102fa06e432a4961807e08746fe49559f5243ac863494d839e08e40d88b48928f085c83f462f9cba18bc72f49319642277a492c9bb18162e3237dc6fb1435248630c818b1479244e2d3914e8d3b1a7430d85ca922305f41688684921f084c10e806a921b00cc0de4627805a44720d9c0f301de06cc012875f17350c2e34a862681e303c418540b5801e005c03f405580aa02d2401c181100513ee1d784fb0771242e69080531961235683f860d11a91f1e6df8f0507923c9a2d5c5ab0f8d210e42184b3182d1d1e062874691eb0d745d2817c8e8f0d6c027874691d71a5447148e790f6445a370c5cd167119e637d87030dc107e60fc8a4085bb0b7433c909c86c70d8c1c948e38d16445a460c3f71181236620688c1811a23041eb48cf91ae09b2466cf0d1a560e6478d477386721dca465cc511f1d231e36b86d107ad1e5e3cb8fdc8e871d0c7c240658362019401247918f2205f2307c60f0579230e36f8bf90dcd230627083b890cf15ac433489d8b5a0eba436c86d113906ee0dd8fa5169d018e0318ac68f5300bc3d44331866228ba307c60f0c6122ee26085ca916703d4458848722c922c62478126913b27442858afe8ea726f43a9488f826a3b1412e8b609007061c06f816488cb200c23241d192d2074448f488b9cea020c6ce484f808e291a199c1e120fd0cc619883328c6318c44274889808e24c243fc8c7050d187e557861f0c7e2692429cbc715e519be4858509121d17be68f80bb1b75004e009866f0bdd1c6e38d8853136d21f62a289eb13da13f44f4428f851e282a412c825133213f44d1486d8a12144c4e548538a1628ea401c29d1005119648a828d127902f605e8464904b1424278899c8fcf342405d8d90813b09ec04e47c181122b5a2a2c50b0a891efe34a8c248ecf3d345fa424f8dee1d9a114c24f0451035e1a980d68f6306d443f47a38df2233a3c8c6f911cd1e0e0d8888e8ee31c243d146278b22189a3b3c70314c11d4e5438a810a0226fa0a8c72102a2))) (q (q (ReplayFast.packedGroup 6 0xebc21b4281801a0a020c8c00703210ac600381a111010a0600e8280855f13bc3f14269816a0afa0d3c0070b6e0d4c39581a704d10a3e1fa82ae851703ac2064277a24e18ca124c4790c6d08e60d087768453083c14581ca8327064c8a042278c0242245c9422580d602820c4c22b056d060e300867711ed04ee03d807d027505ee51983cb07c636ca09fc6031c5503ae7c9843e800f001c8168007069a121c246911b097e269c0bd80eb008e1c1c38886ff03061c347cd88ed027e0c54139875282f7001c0c4817b044a2fcc45842258592001a075ccdb000f001c075824906920d344f98924800f03ac1248007082e2df2003c24906920d344929127062e02a41b5822516622dcc5d08b6d000e08a45d34225869a08e449381f70692249489383e118262f8c1a78277167a089c10f804d16a1074e03d807d004903ae165824904720d2438886ff069a089407583e1051e249c30981f70c3a24945f1912703a6304c3b182770ede089c264804b12263192147c24906920d341584225859609241ac82390e221bfc1a58225051e0c5c133839716622f341f0863122ba2efc64c8b511826030c23b80830e690e5e5b9801f18410c5e1a68927074a184a112c22515c10a3e11c834b069a07fc162893f074a0a3c48b422584360892165c34d059616547ef83a5134d0b2e1248349069a204c158c26d224e2492112c34b1515053e2a68489029e1a54262414f891215344d784a521e20fec255814f11360ff4275843f11261c1c88c8b430dba0894158806a844b046c84c414f918e2d72086c5a90219052e6f9814d1b4d052669380bb1b85038e0a68d26813f43dc0078f6a810b457410d896920023dd4005800f004e09040a4814f1a26367404291b11cea222c05d809f0e9a1dbc0718e8f0cca397c2d089fa81c7086c800814f1b3a3dd4120915d1a26021405d8969004e05248d8888b013e1d3c3ab814b018a038a042c21b2002053c6ce915d1a260524123808502d202ec4824085829e086c800915d02923dd404286971b3a344c05d890508263fda042c14f043640046ce915d1a26052c0a48f75048225a4013800b048e3c3405d83d91cbe216433182c31d1e452c4f687870c9a1d44042809e829f45740a78cb305960c5c1128396862f45740a78cb3029634ac23b8a9f12d2003410d83170f021192165d15d029e086c0a58149048e0b2c6958477062e19cc4d6829d120919ce0b086b11ef2119218bc14b029225a4013800b22ba216433182c313da33ea165c21b1eea053c8ae814b0292165434b82cb19660c5c244839787be349a18bcbd508262722165c46308da196c3158d22829f086c4b4800b0596053c007866523620e5a165c21b12d23dd447f800b001e053c332826f05960f5418b83d98176080448a4317862e3992165cd651b4e08041cc8a18829f1a7c10d859520861a7c10d8595035e47741b641498292052e12389188293086c7ba8969004e003c800859522ba23fc34f8149029646c40a78ff90de2410c800915d07b232cc6ce8d6d1aca369c10085a107320b2a1ecc14d1a4e3c5c3238e7b1cce3a8c0d58083040202ec3a3414f9a56371c78d88cd1cfa02ec02790431cd208048c385a082971a7c10d91dd0b2a410c0a48969001e06bc17c836d0696053a0a4c69f04361654821814907b20c5c34f8969001e086c7ba85cb0f9221bc86a814b045619ca18bc69f12d2003c10d8595035e172c34e86190f92277c8ee85a505f20c3c46f831704950f660a4839784363dd4137869f12d2003c2ca81af0b9647747c8814b049e0db20a5c59512d2086c34f85cb0f9245fc8ee88ff200245740d782f90152237c30d87bd073a252a0a4c69f11fe25a4007800b043640048ae8b511a2632cc4848d17029605340a491b107b233ec332824f0b96277c7c8837f0152186c1cb8d1c87b345742ca8d27236223fc68b821b2002344c5a8869f0e3234742a685cb0d3a410c4ef8f910c32300c2d2837f153622fc35083d91541242682c8d0a8f43186c30c89088de33dac19c87a0829f053c3788ee50296371a378c9990c5a1e848e28f6b0dae1b440be86f1125527ee47f8eec810b222c042890f1ded27de25289f68b43013c2d0820116ed27de23c8b5b003a47ea0a7c9f7029e052c6e149f79b2605347714743818e1d0a4f6c6231fc927ae018802b007232aa4f4c63f1275246666d8def024a332c47f8df307321a7c2ca821b2086374c10d8201123202ec6a049df84362be24edc58508e21b0432249d9810e191c68883e1196117e62d485f884d330b42de862704d117c62f886e49047200441147df8b121f543e6876d101e1f7c0e049d3811205941db47df8bda1f7a0ddc04f01cd000600081ba90971614310846f0abe1f543e6876d101e212c3e549bf8e5a26fa4ccc709133104ce080813292630da4498409d84fa2ada02ec05d0139093e383824e8f4713043d149d19716405a0f2c34d03c9136e26d88f093971b645b849c587c230224e1c3e1140d09561f382548cef169c5d7426984d219da4dfc6ad217126f653d84c48f830ee43e083b2937712ac2d649b7894a16b2390d07f086d05460a887211b06052c6ef481983422062304c27315c609b2202c6090b4e10122d9d07f0b664222459c1a1116526be1fa90f090ab165442a49a9897e03224d2c4530f89) (ReplayFast.packedGroup 6 0x149c294801f0b9a303c0148b0902ba0bf461a444987c200c221ec5370a6a10f21e4c067079200c41f08c4e880b0f3c1f08c4287930f8c018c3c918aa019c1e48c551eda164c5e09051006232440a68f6d17820e5c4158c890eaa111a1e4c40518ce0f2463b89af08b510161cb844907322d4c0928c3108b2322423583c9088e31dc3ea83e70eda0f7c648854d07d610fc07582c90c360d3c023840517ca16548f8445988920e645a9839707be32442a684790a3e11dc22c451f8a6614c41e48b1d099e31da224c035072e0f2480d8c771912112422dc3df1921116608d8bc0889314cc298854d099e2c3a221c5370a6614c453784331501101e23d8b96880b1634102890c87ff12941474397872e326a1eac43705f6154c2c3439797520e5c5f483e119b6316a1c3c5370a6a013c1cc8386872f110c1ff8c5b078e31ec1ea8589072e31ac1ee89af19291006023820703790ffe5d4902d1eda118c45083ff0ec61f34224847b19190ffe58583d596b22ea41ea83e118b50f9e044871087ab2ea41f1825119290e5e023803b0a6e14d4103804f073206f48a28386871f0f5431743159c360f8471142e58a320ada12ad19f1c6908f609c80190342483c3eb81b38726100c05c40f1802a06ca03acec50b61019e231902c8033068425f806700ea153412a82e501e20dd41b9823d001a15b40c083b9081a0c140d082e500ce12fc03a854d01e208f40c081370032459412a8375001a0dcc2b683b904ee336c13640f1862a01d41728433034212fc25c855704aa03c42a68019098604bc0b181810cb20f9c1c782f300410e3e25f810500ea0b942198019102a1d44010431580ea068425c855704aa153400c84c302c61adc3ee42e580ea068425f80190a9a0954816896510210a26565832d15e103c620c869d07fe10e430180f080eb00640b28289097e273c08a807509862f842e5875118021f72144c2550032068403a84c30b961bd45f084bf205a1a2c03383530fba1cf41d987c1180242242ca84970dc1095600c81658a2e2ba2078c68913de116a03ac1650e6243242cf8067003212e426184bf025e41843a683150f9211641448fa30b0603c403a825485131cc47d180a882cb1cc426184bf0e9a273c864884723ba0ee43ee410b8b4201aa033c12f00ce153425c81a102ca182c28b854f02160a242018404851312fc0d084b902ca182c2b5837300ce153c0978517000a1a142a6854702160a2400c84970b4223e4346416580ce12e42a38517034204bc2a7810b0032130c0bf8181026e1a1402d812702ca454c35b84010ada0bcc172416580ce153c25c812f0a2e04dc342800b23721f72085c38f071a0e5c09b8fec80cf00640d081630216155c25c812f026e04e434284bf00160dd4033410b897212fc0d08561108608f41ba8373030204d409c800b0ada0ee4203401989721d3c0858157003215840ab8067851e204200cc10b02ae1d3c40881130e9e042c0ab8139098612e408d811d0ac2155c07983530ebe060403386b71fa2022c00c84330141042e3a780f301de0d4c2d881650216145c2a6851f0cbe0224549451f802a1ed2085c1a109721ddc2b9856d01e603bc2d8835706a605943a7811d0236044c25f87910872155c03585fd00c201741bf810b0cbe059c3be851f11ba0ff23c8c74f0ac11dde1a980ef01e616c44e9874f1021040e1a98357045a040a13bc31104ed1d461a9807d00f60ac23a7c0f51bc5040e0818130871f00141c7474d8aaa18723a3c665004918de0be86ad0c6d1cd647387198e561a5a0a5c14b1e2d038e66580e31965065e0cb89b88d471a8c6038573080a454c20185a087ab1c641ea83e11cc91c666b283d31ac50a2e2a690f122a60a2a003c0070f4113c600384f08e23001c44b470b800e1c2a0b5c00702d5189e00386268d8b001c3624655800e1952185c00706151c36003891086c7001c1b14707800e23520d9c00703651bfe00387908de3001c47a46e1800e2502186c00706191ade003888e84af001c12b43bb800e0eea0adc00702b5136e00384da85af001c16b46a1800e2ad216dc00705b51a760038bd28d2f001c51e4691800e272a085c00702151a16003882084cb001c1324677800e23c2339c00716c1199600388b88cc7001c5c24651800e1e9a2ebc0070bad19060038b368c6f001c5b144f3800e13ca319c007117d182e00388e88beb001c3d145b1800e22a22d0c0071105161e00388a48ac7001c4494061800e0182002c007000914fe00386908a73001c34244ef800e190224bc0070be90fc600383f0892b001c3f24029800e00a220cc0070b61105e003858687fb001c2b143fb800e14fa1ecc0070a710e9e0038496872f001c24a437f800e10621aec007074d02e600380b8869f001c1bf434d800e0d72178c00705e1015e00380568317001c0c540cd800e03320bec00702f904c600381308697001c39586ad06fd0d26092859122e228aa18bcfb92002002c37043158f9248420c3c18715550b2e003870b047d0ace15985c105950ace165800720963cdc159869b062a0bd433883530b760c5c87f871f0ca21fd44e8860b0bba0a1218bc007060a0d7218ac007042e02d415f8563135601b2159d04b05660d4c18a871f05950c5600386b7060a182a165ca0321ae184a0b8c4c302e10b26003860a856f)) (q (ReplayFast.packedGroup 6 0x29c0d08353213a05f408d86e10b22180c30386c900261a2a1bfc30f027e03d434a8c2d11c50c3e09f85250dae1b440c582e988260c120c5c18b0d2d04fe209813e834f19e430b81a6827f204c174830f027e1b9c19d815501de03cc1ab85b0867706840b1916503021d440ba42098e5218d209fc13f2142104c38a413f827e0824174432fa09e21fa104cd67072a40ca09fc12f065e04fc31986d50db614740978437159e41fc1d7889d095e0822197c6db1f460cf438a430f861e0cf438a830f067a0ba4097832f10de085421b907f10250cbe187833d05d20d4c182863313f90c3e17486790c2e069c18782730e290c7625b910e861f086c174430b81e60ac217eca0320ae249a174c413058f011c3e94263a0860db2124d043061d082613d86630dbd07ce3ae82c8818327c406082e90566292a086c1f3050a04320bdc06702f620445f98f6d19b613ac7b3902d1e82002c231910f093a0f2c1e78d3f0ece35546e280c70c421f7c225417b80ce169c30c861b1022164c7b68cdb09d643ec7b3902d168a20ac7a0800b08c607dc80c910f08661274023817b1c7e0f8c6a7417b86a6138c43b8589037a1d8c3e6820904922094360817a84933cac792911f1be908262c481bd0ed220041a984e310ee18444b385cf0b020d341048f2b10663a5a104c545104a0f8c0bd8dad14e634e20c9c4a51379053e2c883a70b01019e30d891307ea005491184ab032500c6255828e8053031c2349108803f00a400f854d029d007e104814f00ce00c400f8531013225dc1b58489130d082603382090a62053c00f89d706d612244ee4209829e082428d851d00520c2c00f420980ce007c2998531161e0dac90e41a984e626e20d1c0191ef5064e2eb83b6829f019c01883e108b5029e882862d2282064c19d80ff0cb100a6014803080cf007c275803100ce31542518031014e10140a78bd1034606a45a3884704120fdc83342098946211c1f5801f0393164430d818b069e17220d4c4a30a6e14c410380bb123610cc48f41a38062053c5e88263014e1014251801f0a6e14c40fb89810ec61cdc0d18b470b2216dc30c861b074e02ec817826d126a20a449741a38946068c61e843d042e2fda0d1c3f500b60f520a7c0a7003e0d4c25183a50c32186c1d386c50ae60c62053d12b0945019e62783e318a900c600f803116be019c24c8b8280cf00c45af849f003e2e8c1ee8b9d029e2e240338b33005e0e1c1cc87b70e9604747cf8b7b03ee08248328b6480cf47dc018c0a71706019c0188489003d029e018848d003d00c600f8031173a2e8c1ee84eb170500c600f803109262e0a018c03108da2e5c24f854d003e18ac5d183c7171e06a42679133003a149c25386d70ce500c60188b83014e2ccc5d183c7171e127c29985310a9a43c458e83f909ae1682053c0a71712127c0a7801e814f00c45c1849f0a620e642a68b0c8063124c00fc031205a007c0188407003e029c5af8397174614cc0d1884b16c9068e66d8030814f3db4018c01f170600c400f806797460f745ce4031803e2e0c0188b5f003e2e8c01c839708ee0f1c5c780a70a6615344d78b8900ce2e5c2af901b0f9e212c1cc873b16ca2ccc21e914716d1019e299853108f2133c58e4031803e2e8c053803116ca019c5cb854d0392120c26791230345019e01d801f17460e5c23580668063007c5d180a7072e00c45cb846b088e1f3c1e3873b171e046c5998387135e2e22018c01f1746120c01881a303930f1c5c741a3803e2dfc24180a70a6614c4267890f086a47cc54e8b6f03922dd41ec82fd0aa62c22053c49f003f007c014c029088900c6069917680530f8425183e320c2128200fc03107c2092441582490052007c0188397034631bc22387d50eda0f8c638900f19b62ee40538bd88347092400f8031072e14cc66d82c7205a068c18e83e3065e32145ef884b17750cbe29a85310a36110a18ec4b72059068e25989bf19b600c429b853503463d3458c85ed04da29b20d1ccf90a6a181421981a3063a265c2f38992863b14d404c89e70bce27920d1c5171d8a068c8f242c78a6e14cc29a8531058e2c9c58b84331652263c2f485e7013229f4595831d13c10b1e16384b320590b1e2998531240d0926014801f072e00c42c285330a6a14c46218249058e312c1af8621088e1f543e7873f0efe1cec1e4843707ea30f421e8bf706fe2ffc4778b27181e0cbc2ea917d0ad209d42ce821303dd0dfe0148c4307920e5c01882c7086e0fd41fb83f9003e0f8c62782490a62135c1bf85191eae277404c898686ff0f8c62785350a620dfc28d84b70887278c04c899086ff312c22387cf0e7630f421e8bf70e7e18841af85850a6a14c429788e116362c8c19786c30bca17b461a856914ee099c0ae859d050a0dfa1e4c03107c6153462742c780620b1c1f18c4e858f00a4621801f0a6614c4267854d08f22c72124c0291886007c018839717a20f8c62782c71896133c1e4824918310f261cb8bd10062007c0148c43058e312c1f18c4f1f2a1da440084cf04c614cc29a85311066179c1e48b2d163e12cc59443c9899e243c1368442858f00cc033c7df088d00a61e78030803f118c1cb803100ce0f242a684370892007c625846f176600c42a68437080a0fe416385b0803f15342998531080a133c21a890f07f2) (ReplayFast.packedGroup 6 0x85c10f83ed019f011c00e85c110e6033a00ec21d04da16dc2de861b0c32045409d818500fa01ec1a981210e16009410b821f07da051408d821d04e604cc2c080d70466177400e817d0956129c06f818104ee10da099c6190c360d4c1ec834d092a037c09981b9062506165de8417205d04ee0a285c1027613120a2cbf3043a20a4467413b822a048408d807b00fa090430c861b17e6085c10e85bd0b6e07dc1a98463027609b4385902f004a030c45b8871063504ee08a8121023601ec03e83530af60f641a6826d0e16009406f818102763de411f401d86a616dc2de861b069a1604318853901b200740c2823300aa1dc20a1c30907e1033e10f8bf313ea103c10b85c1008e16f403e8143109e290c0a280cf031d01561fc8054831f011c1a98811012213b440f82ff0e49051611d85208287087c10b8bf313ea1c820a0c34d0b01033e10e826d042e3e441f3821f0b8215545f98a0d152a0fac878854d081e186c0be83f90cc2011c1a9807d00f60454158884f1486065c8ca40ad898a129c1ec853f09a205f2040ce3b1c660e6466e4079842e17042de915f04263db404085610c32186c2078353086e12e400c84bf04ae02b43cb89fd008e20447a68a0d04da26e4067818f0a2205040ea807910ad05062888a4506d6026478589e91271033e023888903c2297a040c5c10c02020424880ad243e1872056c5c10c361a5a040cf6d0b8216f48af8081141a02b40a280ce815b283408980ad0302056c10840ad82320d4c2d88061015a197c1088a0c810320a430082130b7a17042db83530102033c0c08141028a27f40d48547098a103423f86cf03c6079c0a18add10e506a61a985c1019e05140c085b70b7a1e643008f6d03520eac3c68b070ac106a620684a509c505160c08139105218042458beb09ae13140d3842f0c65033e1a985b70b7a1e644148601023217042d88061106e02b4059865f03ea131433d817d0e562fac3cc84e708aa1f12040c82902323db42e085bd22be16dc1a980810b62018441b80ad0166197c0fa84c50422232c0d98810810320a408c8113042617042de915f042e0d4c0678081028a08444fe8047068e06a2108c829225d06a60d3852b0ea60cc43f38928828b0604185804703ce21ca040c27304da2194040870b0289050e3cc84e302860e14135418b886e18142944151842205440d485b703161244244917106f20d4c34a863b02d2011c0cb855510220f9c3c083bf0ac2213c30d814f0bae19841b784bf148506a60d4821182a208740c5848906f21a540e6c26d036b16dc2c885611022155430d83a7205d06a60c5815122e204940da903f013e06a20dac5910d2a062c24881510b6e12241bc8353036a2f5c325853f0bfa17d20dac18b02a204940d4c49109120cec1a341518d2a16443e48657024a164434a9171109a062c24884890d22457427280a704be05440d4418b8d2a090c0da818b06a61644278873106a61a5432a8619215106d60c587310d2a15343a6418b8c1e062c2db83530d2a1644395853f0caa18ac48087d6832b166c37e416b8e3219620b0c6950a962f8434586c48217269c115871481d70b4416c822081ab37b46f783e31a69027e31680eb06720afc00780d5003a1b74181816102d646cc36c86d3013e042c2cc81cb074a065416c81ad8ce620420cac0db07f5042e0b580eb0da61b6431691b30672027c15f810b0cca06b40b08194835b18b419c82bf003a1fa43bd82d904da18a40f4410b8c5a03ac19c82bf003a1b74181816102160ea4408410b82d603ac19c862d057e007406a86d30db246cc04f91050fea042c0f482d9001e1b741818161036a07342cc8267012206b42b041cd8672065636e8bdc82171c248d68c11042209b204fc62d057e0074386849705e6027c136827f235903ae053833f032a05ac1598cbd0b2205840b5862d23661b6436981b50cb612fc21b80eb087e07a446f830d0bc20b641fc810a832b058436e856082d718b48d986dd057a00747d4816111ca18b415e801d0dba25543e881610db21b4c0da816b0ca6193c37981e9032a073454283b90ae617d20e6c4ab04c906560da862d02d6194c37981e90fa205848d986dd0db21b4c0e48995092e15642fa85a1032a17120e4c3f9102105ae31682bd003a1b744aa8161036a158436e86d90da620441dc8a9d0ada05aa0b3c3cd07c63c9a0b0c62d02c20afc007857c82c318b40b3800f0672165c0538161227a0fba0b3c3390c5a0af4159862d0b2e0586246865a827f06540f840a7827e004c2098305140621ec30e81c9014e149409f80f50da605a2053c0a70342104c09f81cd02c204c4174830f082604fc0b48305118d05860c081610dba058a053c013082603bc0798113014e056c1ab8926814f104c00980f3034204fc05385cd05d20dfc37d8f4b02ce04d417e90dd22f215cc4a688b486ff104c09f830f860a07a2174c13f03171be4380818a803f007c3fd41e98db21b4c0be41cd951a1b748b24013861e104c09f8013039a469c19d401385d20c3c009833b024a06840b18181027e05a436986d905ee0bcc8b2841306a6192c25b848d0092206418283d704ca07a42fa42e980260c3c0b4813f06760bdc36c82e90d2d004e08e837f027e1b4c36c80f50026062e384818a80270dfc0aa813f0da61b64079830f01ea)))) (q (q (q (ReplayFast.packedGroup 6 0x401483a5002701e4037400180520e9400e81f70026122c2448797000200ac02a8037197e011c01681bd0ed61d2445b8d35135e02ec5ca8de4806f011c0148013091200e437480550052004c23c8489007207dc000802b003a0e9424580370f2e06f4056876b0e9226bc777804f006e11f4039403983ee00a4009846308f21224000854d0056015400e83a5091600dc3cb81bd0ec61f34056876b0eb200e405489af1dd2013c0738d98815300a402a801308f23c1477983cf1b31015601581f70026122c0008055008e118c35f801d015226bc47e83e108e6327a054c0130052122c45b80558026122401480550dd2007400984630912000401581f70052011c35f8055135e23341f088c480ab00ac0fb801d0052004c23184790002153402385430ed61d643b187cd086e00ec01c805507ea1f1c1e383e11b59015601d85430ec61f343b5875900721afc02a83991e2a0f846d140558076150c3b187cd0ed61d6401c8d2307c232ba01cc621089a307c7c484c719e100ae0008029074a004c24487970916118c00e81f700aa26bc01580391b9a32dc01780e88073007401483a50026000402a802b135e12243cb847908c607dc01c80bf015238e466c80e987323182054c9af0a9a03a405440bf8072095466f8e3d06e21ebc3a591428153031c21b855d0e26131c24e889d017e02a2074c039135e1e5c39f87ab06e202fe04083e11a9a0e64650402b935e011c244879708f2122c23181f719a6372c7178e351c5200ac063804f1a9602ec07480bf0fa903a66a5862106be38cc2ae844b098e2ffc1368e11125a20ec2ea808307063eb205fc02b0e9601ca02ac029074a0c6a000c029074a226402a8013091600a400e8001005a1e6a025d10f009601ca000c01d0052004c231848b08f212240238055074a1e5c05680011bd237bc1ed8d348003011c0fb81bd0ed61d643b480e91df602fc00040ad997e343c4038d1480ab011c009848908f2122c231801d03ee01542a18769015a03ac1f081211a7600ec074412188f236d2075c03b1e6203a46fd40ad808e1afc1e9839d1996348c4038d2a80ab00a41d288988027004c2a685c100a9004e01485c10b6e004c21b8523086e21bc262852f0a4e2d742b18187099e2a4a009c1210b8213142de85b706a61804075861b015a05f427984ab031618140098526824316f42db83530f3206e429340eb8c02131443790d51efa1434395852f0a4e08f425284cf11ed033e01b80ea812342a4262407b89b619dc2778845094e137a029cd571a82371c7a080eb1b7d00a67b6801d0b7a16dc0fb835305c63d9c816882b20c213ac7a0846313fa01ec04880530052033c09d811502ce04ec08a8121079a0f8c72080eb1bed04ee1368d451276142428984fd126a26e40b2893282430d7c4d08577018e05341f183cd1e5a33e478d804f022a39f404183c2822b0d4c7a68bff10521e6408a40cf83ee00747b682e31ece20ac275902d08c60244029802900f6186430d835320c227f47a085bd0b8216dc3088121019e371c0bd8140819f04ec0678d56824334f46a981211b8105061a989fd205a118c17185bd0b6e07dc06789a10aee35646d48589009e2f3c8df40cf8d8216141e5813b1a5a353c023893b04da32ec7a68829019d04ee07580470275014e7a08053196632bc65a885f1941014e02983e31a4500a6048807b0c32186c81684631eda00741718f4109d616f42db81f7005226840238141017634b20a0c0bb027716340de876910020d4c3088d410d82259c41985cf028234ba014c09109d640b42318f6d003a0b8c7a0882b03ee184409d83250176371c6e08589005104ee0fb81330276031c31080bb1aae1b042c28cbb104e13fc836880e827702ec6a9413381d602ec090c8610ed220046df86c1104e159c023896681d721843b587590ec61f3460f855f0a023e22048d02d097e0b8c415906109d63d9c00e890b008e3db40488a3307ca03ac40380bb1b7903ae05d8d54812301ec1719061008e186430d840f06a613ac4fe902d003a16f42e085b712ba24a47b3800f06a609b4048834d028603ac2c085dd02f902461398f6d064e0d4c7d982e7157222cc0ba8389052901ee2759061205a118c7b3800b1eda00741718f41105617040489019024202f43a6873112e201ec6fc8e431e663cd47978f1112fe25dc06386210fbe0df422541219056418427590d506a627f42e0812100aa0452090cf6d205a20ac83084eb1ece002c006809106a627f400e85c100aa0b8c4b8871d02421c147a68fd104da1d944dc412186ca2922048c35313fa0b8c00e85bd0b6e18044148091024212dc18e90790e7a060a090c87d134a060418e840a822b20948b480e58cde033e28585131345024641480bd12ba01ee023807b0846254a03dcdf91c863cd44038f2e803b2fcc00e85bd02a2087403d826d21aa21bc10b85b71526158448784f9205e0c2431c407d97fe204203dc01d10de085c072801d042e170403d80470e9a204c398907f14c901ee00e85c1016e0154023887314ae2ac452540558e621d3200ec1150242046c03d807d003a103c0a88217043e01a42de83530266033c611903f008e04ec7c8809107ce01543a3413ba07e088c3858235046e41fc09d83410472293c5298a4d14a2297410c89b88277029c19f81a68267) (ReplayFast.packedGroup 6 0x3b02034ca5903ee0d4c0f086ef020a1b1c0348afd16020ccc81f80d715ea1c04384822b15ca0cbc6118f8707fa0b6c0e2916d018601bc1a4859315b622341be88711c39039637886b907f901a619980690032105407f406986662b94580822b159a1bbc57a822303c2035c1a989cd215640fc61182a522da0c04034879515b61ee420d906a803f007c2618afa803f1af486b8ac712be007c4e684bb15b62bd438a89f901ca08ac5678ae4803f1504064801e81ff0b9c4af801915f606740538b03134e007c05b82eb158e0784580903f044608ac15283c102222b3200fc275014e2c0c00c8afb0e4e257c0ce80ff21ae2b3456386a5065a14242a48ffd0fde1fac3f685eb0fb6201436584c115da18f44af88af115a12ec56d8af50cd627e48518383003e17442fd87f881cb2c0c3a08acc81633fb41a740118b260ddc87d8f5f19b60dcc006801101ca02c400080e1058e186430d8121000209cc13681150266410c0ee41338b6a12f43cc82b682430b2408fc34f01a904564c482c9106902c62c98373016212f421f41098d361a3c00140b1816203962c98f5f001a336c34f915f01ca0ec421f8109022a09b44c4855707f5045634f859322be03941d886128213039434f859322be0ec466d82730c2503960008cdb01ca09cc16340e58b261a7c06a861b069e3d7c007824f0002164c06a85a5049102c666d859321f63f02038d02d00e212fc4b840719352121c247847b091a038430084b12112102c0c080b102121814229818109ce1c047bb90eb02f2058c1a980e117e63d9c00090830e3e003c1258ad101ca242c0718071022a108c1cd81d11cc104564bd897d12ee2a3c483407180e210ac14b410981c226a4300840b11ee30042b9856d0bb603ae16480d481cb1b8c21380e4805304240148a3881d3252451d850f1461039e064843f1e610386070902c81c72ff43cf40e18b26169c7b380d5001612d488740d58b9200042e140cf8a8e088205fcf9b10221ab45ff40ada05a0122054c4c10976407204dd15d03fe08146e48e0b1c1e05cc70340879a7637a41f08dfa8103021c1bc8080810f09440378cdb139e270423d8087100e38846a383e31c45021e6c08ecb07c63b22040d0611da2361c1f18ed280df020403790611bb501be0378de0810334c46ef83e31bc101ee2d3807280f30a043c0407392ea000418c406f87c234c2033cff312dd01560c088d880a713ec0f6404b907221ac48f403988ba0fb47d44037a0c61644395883e806342142ba8268805721542ec826c8053142451b401d881a0c445c84015883e4402009c1ef13a22212003c0d715a5000e0be87990ce5000602380030b82004c001802b006e000401483a5003a17042db81f706a615840da88110aaa186c136814f0bae00c400384631262029c4dc80150296038c1cc86bf0136355a00ac3dd07c201bc6aa40138aaa0152001c047006e000401483a50006004c00a803907ba0f4430a8e3b1206391201cc37b003a00a41d280370006004c3cb81f70071005600e8029074a00dc00180130f2e07dc00a837b00730f747288cdd010211c40178c60802b00a44148731006e00041d285bd0b6e0f7430a80151c75004e0018012802b00541c6401380520e940008e4d006e0f846aa4003806e0004014801d03ee000c1e3802b07ba00e41f083d30096004c02980671bea240c6fc4067900e36dc6d783ff1b79014e79589031e69004e1f086bf07ba004a025c03703ee1afc0008029003a16dc41484b9071a004a00ac4ab203200543284039806e170400e80290002000c015836b07a6107c23181f707ba150c1e3876b0e9200ec1a989fd15aa34a47958f351f3e0ffc78c40139b4a0e644ec400380520e9400080030072004c7004039800600dc1ef802b1a81000e0fb80370a861da4400876b0eb20004014801d04b21afc001803907be371c1e283d1019e012c74c8e9d1d420ffc464404b8552144c4194039a2063a8a001c003006e07dc014800104b21afc07085430ed61d641d2879706a627f400e85bd0b8216dc01c83df00a6468c2fe80728073191c6938f3d073a201c79981931e71000e01b81f708c61afc000802901c2126c2a1876b0eb20d4c4fe801d000600e425984a508a21514323403983ee00dc2a1876b0eb2118c00186bf000200a43a4803b06a627f400e80390c8e349c0a4804a8073051c25f886c806f01ec01b801d005227ac02380e100020e942de85c10b6e07dc1a986110aaa20442b0861b015227f43cb8067010e0f8c03c8d4b1b3e46fc23a81330d821da40ed88010071019e01483a5000215844088067003a38c46888d9b03763baa054c0290002158430d88110b82155403d8037003a27ac02383a50b6e07dc1a986110c7606d40a7826d0b9e175c33080a91c62366c39c8e7312ce260449c811f0ec61c5c34082790ef2205c00f900a815316dc2e0855506a600a400085610c36053c2e7807b006e00744f58047074a07dc30883e31a96259c35e800680f7011c01b80e1000200a41d2801d0b7a17042db83531e12344c6ce8555102202ec0a685610c3601e405389fd039a26e203cc13b205e0f6408a407386a6442400180c311b61cc403d406f86a6184435e8bd70b9e259a02ac5c102d500e64b385670b9e19148d18920806f000401483a5002600a400080d48057)) (q (ReplayFast.packedGroup 6 0x484c06740dd81ba202c06e8bf301ce0f9c3ee40e781ba130c034821717e6039c83f89a681cf10e444840dd887e0d4c5f98113043a085c07385bf0b722a4c2b081371146023c27c86690bbe40bc5ff890f20fe0fac1848f3f04e6182406e8649243104de136828281cf10fc5f98a9307ce044c0348bf3043a10fc44c85611526032402381f706a6074c8bd811b02c2021c7ed8c3b100e47e477d89c301cd044e4a2843f17e62a4c5928847076e422405041038882485a072c98b05de247206ec66d0c7102ae0008457030d00de0c68273006e01a41a980010b2a098a01bc0010f9206340578969006e277c0078731069e212415f40378002119401b818d06a60004301869f0156186c03480af12d216544ef800f22be047c2d2826f01ca0db2057c273031902ae34f818d015616cc05740ab81561a7c0c685a9015f277c13940ab9ef206040c682811f461ecc86a80370f0225c405583bd09d221f43754037831a2a9400087c9006e01a439580a7015e1ff440686e704e625a447f800d05ca357a057c18d154a00043e48037002218640348353024205dc1a5827312d20374408403786a600dc23040ab815e02ac0c08b0481eb05bc87a4007960208b400340f18452002c33340ef84da0b1a074c049100500a607780a701de00a400c80e8805303bc00c80ef07d200a2077c0f101de094c4d88513146903c607784bf0e3503be07880ef144503c60788511097e2872078c0f1136213dc4d980ef136a0fcc34889be81e713ac4df40f181de12fc4da40ef89da271c50084c10d5a03bc3958f9b0ca6047a077c8bb1401036634a807311a216942d181e880eb21445ff406180c201d4136819680c301d40cb80ef01e60684030810302aa09ca030c0d900c203d407981131ec615b4078823e8227018457740d980ea30340cb407580c2065c0ab80ef01e606840e5856d00ea044c06c407582ae03cc0e5856d200203bc1a9881113a601d206cc15f02b609bc1ab82ca80c304740308197066e04dc07780f303420d5c191881b0f1e1acc06c4061832e0cdc1378197066e04dc0ab80ef03420d4c118865f05e20184050806b200209ca0cdd0c11059065e0ab82c682ff0cb4566415782ae03bc079800106ae269a0abc1570b61052600c814882af029c0cb8019000206040bf875102aa03d409c80f306ea055c0cd8467087e227a0cdcf471dad065e09b800103260cb456682a112a1064e4b182a11605009601281e30fc5019e2ca91a700cd063e00c843e831b00041634071881e01c20c5c00b03d5061e0008226830b00b4200417b8ad6075a0bcc1af0d5105de2c8862682e7175c460416f820a0b72045c1b1011505ae603854700d5059e284915482cb013c877414b897e273a09fc341014e0cfa09dc26d1e9a204207bc0010ffd011608e814b0276026c021803d008a003c00580f7027e01ac16c90830afe1a843e48b40827f03dc0a5809b0086003c0368b4081ef052c358813b209603dc09d8f8f008a00f40358547029600348ee8227112103de0a5813b0136010c00580f301ee04140b281671f1e40fc17086f90e021c2409f85cb16d61cd436f8a050989059e04d8043061205940a587c921fd059609d904b02ca1cbc0b3861905b5059e04d80430611059609d814b013602842fb904b00da43fa0a6c5df1525052e021813b007a08840f081458002269a09dc14501e6026c021803d0016047411085a9000207d409d8b6a829310fc2b041458d6200f4022800b023a4644035413b801600f402182210b5207d404d80f7027616fc1368141845e079209dc00b0b5207d404d8043008a09b413d813b00d2238c0a08045087e2a4c2b08143a2a616c20a0c9bf0ab504ee21c88a2813702b4163403b8e02237416d82e080070d4c397800117e602d408d8695098612ec34784c10d3e00ec001861903e60b2433b809b083e16d439783530b76141400086a10512412c8808320813716d42dd83530f32000416384ed0e5e186433b85b506a616ec28280010d422fcc825915d04e60c9c04d813393060c8204dc2ab17e6026c8808a21142a285c0b78a1e80071a3c00084bb108e2fcc2dd85b50e5e0d4c001861d0bfa224201dc0010b6a12ec34788470b761cbc1a9840f0076000e3008003030500ee2618970806704cc01d80331b2d04ce0c68e2c8257180c2ff8601126e419a094c6030c0227ba090c59101a9017e23c84a50eb6134c888805f0b6104560358cc6822307e434f8484820f1654080c5a701a903fe01d812881f716a406a406f8b5201bc24080ad80021c52037c06f05a616a4240821302fe05dc10b81050dc2040407d80ad055d03ee2d48481042e0b4c109817f02ee0414370827d04d902b62d4848101f6085c1098113098202b207dc2d30b52120408281010226000408380fb039e03543458593176a02dc1d08625097e1c8c343881d102e1fcc3c482cd158a2afc872894e80df16a403940698ae615b406a401f803e12ec57a401f94b2007c58180a7139a257c0cd8069158e03fc0e781111fd201bc3c587890c1a2b3c3c9879d0ae2088c56690ab02560c1c1aa411180d22b1c52c8111159e08bc17580b7003e2c0c2df81e4822301a4563895f02222b9207fc95f20fe2b9407f811185d602dc2618afb13f22b6a07fd07f00df257c572849d15b616b420e837d0872) (ReplayFast.packedGroup 6 0x276c6da816d1b6e217424585e715d904060758d5106d21584549811d1a7604041cc8da101da27dc6da41019b7635440758d3b0e3a2a6207dcdbb01d60da46da816d0c8503c610780f081d703ac6cb80fb19b6354207dcdbb004e365c0db80fb1b6a3db469d86a716ae218207dc82b1b2d03ae2758d9681bf0da42b040d98a8e0e4c2d7882c81af151c0c340d38d3e1f2401b89df0b2a099c2fc40cb870200044314015a086012400a4007838607140f08006813b0984361809c815302d405440c59aa239141f18e42817f39e41f08d6a80470c9c144905b004502ee1d983b50ada10c2051c02f06e101ee7b6800880cb164c07d404b8b260352013c00919b607dc004802717e60022016c207008e07dc42981f9198a012480b8d1f05860b3c3e582a719ed009e0888852802f20247634009804e026c004831f045a16b4025807b094a3bec00b820d20fe0e2c161802d1c5a165442a90f3020100b678080090096024c6868047005a081c2c681bd0ec61e1403280a3100e37a2051c0450f61019678086211d12032c15640178012009c2d684a51df6026c18f822b045a012c0498d0d0b4e011c8f091af072239742e3806d2326005c0c582011dfe16541608eb71c5a3a2416281948097009c13a80090b4e026c0fb8001009634340328eb70436012410a8e2d1e023f6c72e907f030a01343b1876f0f9a076416180a3093a0e4418f801704561a7c252868b1df60b04744910d08de03aa051c02700ca3adc10a800920fe488a032c00905ce02ec10980cf004e026c0518acf045a08bc204860d0012012c68680bb042638b405f81850ec61f342d38353093a044c78080d700ca030c06280d101a63a2477d8623089e131c1d440c58176009c04d80a3159e00241098e2d0b4e0d4c306822f02263c0402380c481af00242d38353004e028c306809b159e08bc0898f010176084c7168047008a03166f4880705263bea051c009004e028c05dc02720fe009c04d80d705022242025c9472331009e004802705ce051404984570449009e0a28eb7004e38b40248fdb0012024c68681850ed61d2422b8e5d009a0a641bd804703fa2d3c1cf869f0f7602dc3f88e772326012c41484b92445009e004802711fe3ada013c00912c21654173814508ae0452004c02700121192013c001134e002606c810d0436043400481251a190026773804f01b204341ad8fb9048e012400580271b2e37a478080bb122a21041008e5d01e2216474480df018a1e1c0048083167639c2086ceb7021a365c09d8d0d041602ec48a413b821a41bc06c410d81b209d477381f70426087472e8d0d009a13243ba87491b2e3f5c5a640eb823a37a206fc2c3059e452c74440d9a112043c04d40bf8b123bfa051c1e3203101be506806f1af222ac653839d1afe26bc290406f80de0f845068a951d6a26bc47d406f941a011c03782c700022964212912b1d6d01be5e18cff014601ac03785a9000205445068a951d6a18642a690f1017e13542ed8bff0a5a0b5c0ae826e817f2a5450690f10a9a3ad416480eb00d2165416b831504e605741038830814728348958a94812b21d404c8094813b1624504407d83be1d148a1407390de0432024c0d900e6012425f88ea80931a5402440738d2a01cc21f8049806e0122039c0730b4615e434a80690aea1b142758560809301cc2d4813a805716a400a80d4804305341364015802a08540a89192802b00ac010859504da09f445e8001002a164c5068633225626ec59d402b802a01242c9859508be09b2010c151101610fc0124015804a005401081e10b2a09b402491270002164c3ee843e8043028c00a859504da22f402485930b5216ec015827d0e5219c40be86330902412c260803b1f0e107c01040158b2a09b445e80490b2615bc209809d00fa464400b84e50d1e130405486331ef6005203ec5950b260004136912b087e26fc03e40a3817e172a024c595162500ae2b787290b7e420c80b82df002e1dcc15f40258b52054442a80250b261f6406a826d0282269a012c15f014607840a88855056a00ac18f822f0f0615bc15d91e10812023c3068547042a085c0d88161009200942f181750526037a0b0c15f0056028c8f084090c1a0c7c04780b3036201140b08024814700ac2a3815f042a054488a816f09760ce47c78f870cf6054434590ff014618cc20f849b155d05be42a8272805700ac0a889a6805705448448855005605bc451828482df09ec136402b82a242240154161823203320afc6b102a3000405f90a108c9053e2d48001090104ee0a884eb00d504ce8a98c01092d02fe05f801102b601a430c83530e5600040bb8691029e06341a5807d04dd02fe05f813300020b1c000815b13360044035884700d2182483f90f1027504ce05f801102b601a430c800101361ff417c8105024604cc13684f9059641fc3ee8436826701a40008fb913be003c0bd40bf831a056c00090430b2a16a403980110c3209b4139813305f20b5431980be8267056c00090430b2a09cc193826d0b5201cc00880690c32103c0af8433017e18cc0b083f922a62ffc4878519098a19ec2d884e5026505860f6801d0cf6151a0afc8d7086d056e30c835303e5055e0308ae882ab0184811413780c24502090c3290d5e0cc2089c14f0d260482002c0050365039e0c0882e819f))) (q (q (ReplayFast.packedGroup 6 0x3de401483b905aa2c1c900400f80c221e2005c2a112c5000e35880030d3e002a001c0570c32000c2dd85b50e5e1a7c3478011007e004c035400b80161cbc02b815b0d1e16ec2da8619059200e4163826d00060044035827b045a09cc5b5814f0cc606b2005c0570c321a7c2dd868f0006004403581cb0016003c42c86a1029e2e0202bc72f002e3e8c7be80cb00ae0a3414e84111285015e00b80570195017e00b80dc80bb2a4c8998560800b000408d8f6d023a046403585a900be01741b08187015602cc002810702d63d543e480cd1f1e0afc13882c680bb017425f802880bb047408c811b1eda01ac03080450b5200047bd80f906ba04dc0f880b302520174039405f82363db408e806b098612ec2a381870051016e2f9895080b3109c212895e80af038c1518411084e20a448d400786a6001a028c35301d101361a9810880270d4c009404386a60822020c3530be100fe1a9850480730d4c3cc403386620484372403181322752016c10502aa009e00081a100c2009c53482c6804f00b403080810062009c0148601000600b40d0803300b6015c03480e6806701fc290803f09f203ba018c0270052000c423802d034201640208521152a0fe4028813907d202e4262402d800600c40d08061008e00b2018c033007200c407a40398066139408281a1004e011c0149147018202cc3c7826d02722ffc04982768067139408280b5033500b653480c0805325c421b8016804f2fcc01380170e6200a4300800100923b3442384c3097212fc854803f00d21a8c0c18a95187622640c383b901960e3c28a842703f6234c0724029802e1cc43ee83bf07ce0edc32082fb0ada1a3c08f40278866052c26187dd07ce01a41db4017807200b40628001002e009c0148017004e00cc0168001017a2452016c0430072391400b802c8087006c1f0802da0c2002200bc0170036013402f802d07c222546fd402d802e00cc01c80430059017e0008369006600e4021801b00be0f843de8457147d017e1b480170066006c1ef83e11bf61ef47998f2101da27dc798404d8092310400d40178036005c0248c40802f000408e8369006600e4021801b00d602ac02683e11e4215845738017099e221c254404d80860da4019806b08ae006c01ec3e10f7900ce00080cb000601a4423803917e600cc004804900360f84790836b0ac230ec1db917b077218047668f31098e00f43a18086808700e4000804306d2009c0148bf321e6019483084f4808715840c690a104e609b40878b3b01662674256866316d500e68ae80390086006c0428cdb07c20022021c001062d00e600082c722ba165400090f301a640044b7401b809a01b4656863b007236e4075801b1aa2163c1b4804300be01dc3b587690f5a2004051839902a23c842b08da113ee1d842d38db501f647d4376867f0cc617b4034880722a634ec098855117d501de075801b1aa2163c0c2405f80da32b431d803900363544075836908ee05b469d811d1afe01ac03b805e808718ec01c8db90c2203ac1b4801b006635446c7809d0086174c2ea847102da36ac6b5890f1b6d01b601c80eb003635442c7836900660004001811b016a1f2469d80df00da1d5c3b4871d038101b600d8d5101d60da423b913b018e36d423c8f8d1525010e7d0809d0ed2159c4114039807235fc02181f70092006c10f8101195900e601c80dd195900e6075801b1aa2163c1b48033008607dc0248dbb037e1da440082e700ee368401c80fb094a033a01cc0eb003635442c783690066010c0fb80491b7606fc03b8da10ed220043b1876f007219fc175868b00da34ec889810d1b6a358c37685470d7a12dc30f406d81d6006c6a880771b420da44c68db51e4227dc2b04043814200e601c869f007219fc021806d012632b4075801b1aa2163c6bf80491b7625ac3b48801136e03ea036c043007219fc00d8d5101d6368402380490d3e36ec6bf806d00ee03fc65680a91b6901de1cc8164808709d403b8da103ee03ac00d8d510b1e0da40198047008501de01c84bb0b5900e613a80eb003635442c783690066011c01c8da10b9607dc021c1bd0ec61dbc2648d63019636840758399217d00e62e5804701d6006c6a8858f06d200cc0fb81bd0ec61f344dd831f0b5a127425684a50072298c6da80eb06d201243458dbb02da1c4c8868d3b1ea635c201cc0eb06d22a4c04782150f01006e00d91a704361ac4017c0d308c9006e0179147009236ec017801b1a7635fc0758cad007236d4105804300bf0a4c6d0402f805e01360248dba805f358c00d8d3b1afe1654075804d0586017c656802f1b42169c3b080db01a9017e2ca821d109901366b1804d22ba32b2026c0eb1afe006c69d91bd1ae200e47d48db4808711dc2c583990f52450a01cc01b1a7603ac2c5898512da19fc088402f84060e6403e401b9afe03ac1b4811b195a01246dd801b08c605b42388db700be368442d8d6305da00e46b8401b90b603ac6bf80491b76162c08d8cad005e010c2ca83691ac601ac101804d00361ebc3d5874b100201dc1cc8da10ec2041c06d867f0d3643e46b880d10c620ae484d81890b562a4a00dc11b01d60da40248dbb195a00bc00d83991b42169c083869b0d1e2a4c2b091f50bae050a088c1071c2904360008dbb01d60da486781df0aca36843458db92226) (ReplayFast.packedGroup 6 0x1340cc8003001a141c8f587f70f4a002c010801523a10086009867f08c600dc1738147003e2ae4363833303c21bbc5808afd0e1210dc7a682870e1e02440c0889a803f0a84001400b809a000c005863f066a0d4200ac2a10136004419589508007012c0238055003a01343938003002e029c0168011005e0d9c013401186720042001c04700aa000c0168015064e004402b4003802600dc001801d009a29543e182e700a6009c0288b00802b004c01b8003009a01840d0850912f20b9c0298fcb066610dc02f4003808e000c00f803680230144137400d885a00044a9400980121534006872d0022019c25f817904e500460068067097e1cb409786e710ce01042cb803317e100362618009002a12e4024800d022e06940048011001212fc022400d8042003481f882d013e40d2006c02b0e5a002400a800d0972130c25f803110220fe41f385a1007a138437f89be8063478c00a402b809200d4006872d097212fc018804f098612fc34c8a0c801b1cb425c84c3097e00244e78de309d603841ba80f3002a013c3fa9151001a00f4206402180420124021872d025e00ac461402180921cb436f86ab137e008401c80588043041402e82e1013e1cb436f80210986069401d812680bb01742c8903480bb40d433886752161016600a800880631b7c122841e801312fc39690a90a2a00d425c8031205a01240044031825e019401884250036255c04c89c880630194126812f003600c44b940098ac22a4c2a8800900ba10642bd8c008013025c4e2800907b61932005c00b002d0006000805880cb000457640638002289202bc00102fd01560008a5880a70004031401f8002007a028c00102150136000805680970004064403b8002488201bc001134d00be00090aa805b00044e6402980022b1a013c00115990076000895e802f00045814015800210e2009c0010d61003e00080dc800b0cf4033400180020b1c0028001005e0014007827304da000402a4005804e004c0028001002e01ac408861908ca000c1638015208643c42ca801d016609cc03290930685005e0088013800a0004009836100521cc4013804f00a5004e00b802700e201aa002c027006e01dc009802d07ea000422b80051eaa151c2018037004e415c850882921aa01cc5ff402d8196004c0c380110b5200dc0138601000200b480b91d9009616ec037800109c900b600082c70002004c01b8151030e00441fc85a9004e180401d9057011e012c2ca802d16d5012e026896e80770004232403780021a7c01b802f009500de01d80130d3e01a41fc83f5013609b45ff806d00a200dc24b40518076026c13680510e021a7c30d8013000201d438382f880a300ec057861b00260fe4300817302fa026c136808f1312048c29d403b8026029400b80710026000401d81072112119201dc051001e01ec395803b0a5e158201dc013002e011c028807900f609b40478069096e267406b8af7007501ee7be801280a3000400987c900d2009c3008731034a00d485484bf022e12e4099906122a644cc09883ad09aa0eec1a7829b13be0b440284079983a24b42158a6680ef01ac0088071002d004e7a6801304da0632009c00100ee02ec7a6807901e223cc09581c704de004c33e834305aa1cac31b40798002071c03c807b01123f3c43483b680f701dc00080bb00f6419c1db86b5032201a203dc077011a125a03bcf4d0002336c013806b0256216c33e8815005101ce8448293011605d425b8bda804f009c8ae8001013611940a88b6a804f003c013406d89ba125a027c1a5009d0156232822b02a20d0a027c105024e00d608e84c3097e046c01a8de300d6068c0d287dd00d200042d490830902197407e8004808b15342ab8ff50fba40d48a8828f07f2013a01ac4bf006a3db421c81a50032153402281c906b9013e02a8130807b19cc12e83b8806b3db42b0803500b2032a01ac54f097e068c7b684c3023612e403d801b00da00d428a84d506c600f432c8ad5187500d600d807b006a0d6425f81a31eda130c08d84b900322ffc0398a951f7a02fc1f08095068a06ac04180d9008a3c4c07c804f01861332039c01b00f612fc0d18f6d023612e47de83e1221e470a036cf2100f50096001806d0092010c01280670daa0b22012c04922a20004064843f134e01248308025001201e4790406d8b821c52033c00300921efa032c06b005a3d5202bc3a312b9014e7d190168097457403340218dee008201fc06111f1007e17b801e80771cbc07b40399eaa014a01bc1810515008e214816680431c0c01d4013814e004c01080230032003c39981a100c2464c02580ad02ae29a405840238026003c0a440138026008617b80028027003c00c80132326032401c4013801e064c8eb83a10a7a004c01f83e901362a4c01081328027003c1738019034201842438013006e008c8eb81928027015c01c801280af006400780c8806f032405b8037032500fe007818e80730bdc7fb8125022e003c173803909da0c9c3318e470032267c059895d087617ba01ccaad0135004e358800f8002004c007869f003200a40ac81a105f21e3c0598464806f18fc1904013801e018401b80a7213204e40b8400f80c205a4000800f027e2a2c03081a102c604d48b28157027a029c000800f00320bd403487c904b61aec49185951e7e)) (q (ReplayFast.packedGroup 4 0xc00c802d0196001400084bf00ca013c04c801b139e229a004c0b70052000c0048017003200b4341800b00c9003614e8005800a001e2618002800b026c05b80030012258c00289050016255c009800705e61a0c4a74007816e000c0048905003a258c14f8683052224544a7893d000e2daa005c4bf0005001600c8003803e002c001800d009a0054482800514aa258c0088951065610844bc4005806e004c002801f00160b9c55c800703c2003a002c005003e13044ab4015814e0134005819f003e000c4b18015064e0cdc4a886a50045005600f8963009a002c002895700060034096895b0bce136401f8950801f003c110400b808e3da400140058006011c7b48021000600540058005066e296a002c00b014e001405b804d003e016c4b140058016001400f8963004a0134001800d033e47ac3f68805004e0c9c19b86cd12a1009e010801f127a002c0028963004a0134001800d033e47ac3f6880504de08ac0a989508017002c00182a112090096281804c8017002c010c275006d002e0058003002b0a8449e400b80060a8400580b7002a00944b14015809a0664001800d0a0e47ac3f688050d7a0cd4366801312a2002c05b90d7129e12ec4b1804d0332000c006850723d61fac3f087ef0fb6051c2318959099620f4081895a8017) (ReplayFast.packedGroup 0 0x282a1000e0034031800905e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26867 : (runProg 6 (evenMask 217) (s26867,get4 s26867 0) p26867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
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
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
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
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s26867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z976 24),Z5204,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2015,Z6280,Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R Z7168 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z194,Z4268,Z194,Z194⟩,⟨(R Z1176 u88 88),Z5408,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2168,(R Z6647 u118 118),Z2168,Z2168⟩,⟨(R (R Z3092 u44 44) u52 52),Z7568,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4751 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1468 u31 31),(R (R Z5584 u26 26) u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2358,Z6820,Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z7753,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4880 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1772,(R Z6062 u70 70),Z1772,Z1772⟩,⟨(R u113 Z2540 113),(R Z6976 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1017 u88 88),(R (R Z5230 u26 26) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2040,(R Z6442 u118 118),Z2040,Z2040⟩,⟨(R u49 Z2920 49),Z7234,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,(R (R (R Z4384 u26 26) u90 90) u100 100),Z300,Z300⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z5430 u26 26) u90 90),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R Z2212 u44 44),(R Z6714 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3124,(R Z7621 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4781 u72 72),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1496,Z5848,Z1496,Z1496⟩,⟨Z2387,Z6870,Z2387,Z2387⟩,⟨(R u63 Z3270 63),(R Z7801 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4899 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z6094 u70 70) u118 118),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u49 Z2610 49),(R Z7002 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3993 u26 26) u72 72) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5320,Z1076,Z1076⟩,⟨Z2083,Z6538,Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R Z7270 u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z375,Z4464,Z375,Z375⟩,⟨Z1287,(R (R Z5514 u26 26) u90 90),Z1287,Z1287⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6739,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3194,Z7653,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4803 u72 72) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5984,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2454,(R (R Z6899 u70 70) u118 118),Z2454,Z2454⟩,Z3325⟩,⟨⟨(R Z889 u26 26),Z5087,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1927 38),(R Z6163 u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u116 Z2691 116),(R Z7026 u70 70),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4196,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1094,Z5349,Z1094,Z1094⟩,⟨Z2135,Z6586,Z2135,Z2135⟩,⟨Z3018,Z7366,Z3018,Z3018⟩⟩,⟨⟨Z459,Z4657,Z459,Z459⟩,⟨Z1390,(R (R Z5560 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2341,Z6766,Z2341,Z2341⟩,⟨(R Z3225 u118 118),Z7714,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z718 u70 70),(R (R (R Z4824 u26 26) u72 72) u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6032 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6923 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3460⟩,⟨⟨Z948,Z5178,Z948,Z948⟩,⟨(R u38 Z1943 38),Z6220,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2750 u118 118),(R Z7116 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R (R Z5208 u26 26) u90 90),Z984,Z984⟩,⟨Z2027,Z6292,Z2027,Z2027⟩,⟨(R u127 Z2849 127),Z7176,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4320,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,Z5415,Z1181,Z1181⟩,⟨(R u108 Z2174 108),(R Z6667 u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R Z3097 u44 44) u52 52),Z7590,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4761 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,Z5698,Z1478,Z1478⟩,⟨(R u38 Z2362 38),Z6835,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3257 127),(R Z7764 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4886 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,(R Z6067 u70 70),Z1791,Z1791⟩,⟨(R u49 Z2548 49),(R Z6982 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1048,Z5241,Z1048,Z1048⟩,⟨(R u38 Z2044 38),Z6460,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2943 113),Z7248,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4404 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1256 u26 26),(R Z5469 u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2219 108),(R Z6720 u70 70),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3151 127),Z7633,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,(R (R (R Z4785 u26 26) u72 72) u90 90),Z618,Z618⟩,⟨(R u32 Z1502 32),Z5854,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2396 u102 102),Z6880,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3291 127),(R Z7813 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4903 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,(R Z6099 u70 70),Z1897,Z1897⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7008 u70 70),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3633⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z4012 u72 72) u100 100),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u24 Z1080 24),Z5326,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2105,Z6543,Z2105,Z2105⟩,⟨Z2994,Z7279,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z424 1),Z4512,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1345,(R (R Z5519 u26 26) u90 90),Z1345,Z1345⟩,⟨Z2300,Z6744,Z2300,Z2300⟩,⟨Z3198,Z7674,Z3198,Z3198⟩⟩,⟨⟨Z682,(R Z4810 u72 72),Z682,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5992,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2478,(R Z6906 u70 70),Z2478,Z2478⟩,Z3357⟩,⟨⟨Z913,(R (R Z5108 u26 26) u90 90),Z913,Z913⟩,⟨(R u38 Z1931 38),Z6186,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z7037,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3684⟩⟩,⟨⟨⟨Z141,(R Z4216 u100 100),Z141,Z141⟩,⟨(R (R Z1123 u70 70) u88 88),(R Z5379 u100 100),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2143,(R Z6596 u118 118),Z2143,Z2143⟩,⟨(R u63 Z3035 63),(R Z7397 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4672,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u32 Z1399 32),(R (R Z5567 u26 26) u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2345,Z6772,Z2345,Z2345⟩,⟨(R Z3229 u118 118),Z7735,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4834 u72 72),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1712,(R Z6039 u70 70),Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z6936 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨Z953,Z5183,Z953,Z953⟩,⟨(R u38 Z1950 38),Z6231,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u38 Z2769 38),Z7130,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,Z5218,Z999,Z999⟩,⟨(R u38 Z2031 38),Z6336,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2859,Z7192,Z2859,Z2859⟩⟩,⟨⟨(R Z244 u70 70),Z4348,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z5419 u26 26) u90 90),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u108 Z2178 108),(R Z6695 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u116 Z3106 116),Z7596,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4768 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,(R Z5783 u100 100),Z1482,Z1482⟩,⟨(R u38 Z2366 38),Z6844,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3261 127),Z7778,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4890 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),(R Z6072 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6988 u70 70),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1057,Z5294,Z1057,Z1057⟩,⟨Z2049,(R Z6487 u118 118),Z2049,Z2049⟩,⟨(R u113 Z2953 113),Z7253,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4414 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1273,Z5497,Z1273,Z1273⟩,⟨Z2241,(R Z6727 u70 70),Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z7642,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4792 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1514 32),(R Z5954 u70 70),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6889 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7821 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5066,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1917,Z6124,Z1917,Z1917⟩,⟨(R u113 Z2635 113),(R (R Z7014 u70 70) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4032 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1086,(R (R Z5332 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2110,Z6556,Z2110,Z2110⟩,⟨Z3005,(R Z7292 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z440 65),(R Z4584 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R (R Z5531 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2327,Z6752,Z2327,Z2327⟩,⟨Z3209,Z7684,Z3209,Z3209⟩⟩,⟨⟨Z691,(R (R (R Z4814 u26 26) u72 72) u90 90),Z691,Z691⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z6022 u118 118),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u108 Z2493 108),(R Z6910 u70 70),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3378⟩,⟨⟨Z922,(R (R Z5114 u26 26) u90 90),Z922,Z922⟩,⟨(R u38 Z1935 38),Z6195,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2701 49),(R Z7051 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3703⟩⟩,⟨⟨⟨Z160,Z4236,Z160,Z160⟩,⟨(R (R Z1127 u70 70) u118 118),Z5393,(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2153,Z6615,Z2153,Z2153⟩,⟨(R u127 Z3051 127),Z7446,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4696,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5571 u26 26) u90 90),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u38 Z2350 38),Z6789,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3238 63),Z7741,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4860 u72 72) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1736,(R Z6044 u70 70),Z1736,Z1736⟩,⟨(R u113 Z2528 113),(R Z6964 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3500⟩,⟨⟨Z966,(R (R Z5194 u26 26) u90 90),Z966,Z966⟩,⟨Z2001,Z6246,Z2001,Z2001⟩,⟨Z2806,Z7136,Z2806,Z2806⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1010,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1010,Z1010⟩,⟨Z2035,Z6411,Z2035,Z2035⟩,⟨(R u116 Z2891 116),Z7227,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u38 Z262 38),Z4364,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R (R Z5425 u26 26) u90 90),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2182,(R Z6710 u118 118),Z2182,Z2182⟩,⟨(R u108 Z3113 108),(R Z7610 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4774 u72 72) u100 100),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1492,Z5827,Z1492,Z1492⟩,⟨Z2380,(R Z6861 u118 118),Z2380,Z2380⟩,⟨(R u63 Z3266 63),Z7793,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4894 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1822,(R Z6080 u70 70),Z1822,Z1822⟩,⟨(R u113 Z2576 113),(R Z6995 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3984 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1071,Z5306,Z1071,Z1071⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z6526 u118 118),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2961,Z7259,Z2961,Z2961⟩⟩,⟨⟨(R u24 Z359 24),Z4440,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1282 u90 90),Z5506,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6732,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3166 127),Z7646,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4797 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1535,Z5962,Z1535,Z1535⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6893 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,(R Z7838 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5074 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1922 u102 102),Z6139,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2682 116),(R (R Z7020 u70 70) u118 118),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4136 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1090 24),(R (R Z5337 u26 26) u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2130,Z6566,Z2130,Z2130⟩,⟨(R Z3014 u90 90),(R Z7341 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4636,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R (R (R Z5547 u26 26) u90 90) u100 100),Z1382,Z1382⟩,⟨Z2331,Z6758,Z2331,Z2331⟩,⟨Z3216,(R Z7695 u118 118),Z3216,Z3216⟩⟩,⟨⟨Z707,(R (R (R Z4820 u26 26) u72 72) u90 90),Z707,Z707⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6027,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2498 108),(R Z6916 u70 70),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3418⟩,⟨⟨Z938,(R Z5155 u100 100),Z938,Z938⟩,⟨(R u38 Z1939 38),Z6203,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2739 113),Z7107,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3718⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4252,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 Z1133 24),Z5400,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u108 Z2163 108),(R Z6624 u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3062 127),(R Z7472 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4712,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5579 u26 26) u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2354,Z6814,Z2354,Z2354⟩,⟨(R u127 Z3249 127),Z7747,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4865 u72 72) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1762 u100 100),(R Z6054 u70 70),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2533 113),(R Z6972 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3517⟩,⟨⟨(R u24 Z971 24),Z5200,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2007,Z6256,Z2007,Z2007⟩,⟨(R u63 Z2826 63),Z7154,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z978,Z5205,Z978,Z978⟩,⟨Z2016,(R Z6286 u118 118),Z2016,Z2016⟩,⟨(R u127 Z2841 127),Z7169,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4302,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),Z5411,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2169,Z6651,Z2169,Z2169⟩,⟨(R Z3094 u44 44),Z7578,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4752 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1469 u31 31),(R (R Z5585 u26 26) u90 90),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u38 Z2359 38),Z6822,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3254 127),Z7755,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4881 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1773,(R Z6063 u70 70),Z1773,Z1773⟩,⟨Z2541,(R Z6978 u70 70),Z2541,Z2541⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5231 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u38 Z2041 38),Z6454,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2921 49),(R Z7236 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4392 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1205 24),Z5440,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2214 u44 44),(R Z6715 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3127 63),(R Z7628 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4782 u72 72),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1497,Z5849,Z1497,Z1497⟩,⟨Z2390,(R Z6872 u118 118),Z2390,Z2390⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7802,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4900 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6095 u70 70) u118 118),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7003 u70 70),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3996 u26 26) u72 72) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1077 24),Z5323,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2084,Z6539,Z2084,Z2084⟩,⟨(R Z2989 u26 26),Z7274,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z406,Z4468,Z406,Z406⟩,⟨Z1341,(R (R Z5515 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6740,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3195,(R Z7658 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z660 79),(R Z4805 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5986,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2475 u44 44),(R Z6900 u70 70),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3345⟩,⟨⟨Z902,(R (R Z5088 u26 26) u90 90),Z902,Z902⟩,⟨(R u38 Z1928 38),(R Z6164 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R (R Z7032 u70 70) u118 118),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4200 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z5351,Z1095,Z1095⟩,⟨Z2136,Z6588,Z2136,Z2136⟩,⟨(R u63 Z3023 63),Z7379,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4660,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1392,(R (R Z5562 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2342,Z6767,Z2342,Z2342⟩,⟨Z3226,(R Z7728 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R Z719 u70 70),(R (R (R Z4825 u26 26) u72 72) u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6034 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6925 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3488⟩,⟨⟨Z949,Z5179,Z949,Z949⟩,⟨(R u38 Z1944 38),(R Z6226 u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2756 38),Z7117,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z987 24),Z5209,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2028,Z6302,Z2028,Z2028⟩,⟨(R u127 Z2850 127),Z7178,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4324,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5416,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 Z2175 108),(R Z6668 u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u116 Z3099 116),Z7591,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4764 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1479,(R Z5764 u100 100),Z1479,Z1479⟩,⟨(R u38 Z2363 38),(R Z6837 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3258 127),Z7765,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4887 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1809,(R Z6068 u70 70),Z1809,Z1809⟩,⟨(R u49 Z2549 49),(R Z6983 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1051,(R Z5273 u100 100),Z1051,Z1051⟩,⟨(R u38 Z2045 38),Z6462,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2946 113),Z7249,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4408 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1257 u26 26),(R Z5471 u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2223 108),(R Z6721 u70 70),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3152 127),Z7634,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4786 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1503 32),Z5856,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2397,(R Z6883 u118 118),Z2397,Z2397⟩,⟨(R u127 Z3292 127),Z7814,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5057,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R Z6100 u70 70),Z1911,Z1911⟩,⟨(R u113 Z2632 113),(R Z7009 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩⟩,⟨⟨⟨Z88,(R Z4020 u72 72),Z88,Z88⟩,⟨Z1082,(R (R Z5327 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2107,Z6547,Z2107,Z2107⟩,⟨Z2997,Z7282,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z426 1),(R Z4572 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1364 u31 31),(R (R Z5525 u26 26) u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2318,(R Z6746 u118 118),Z2318,Z2318⟩,⟨Z3200,(R Z7676 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z688,(R Z4811 u72 72),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6000,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2479 u44 44),(R Z6907 u70 70),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3359⟩,⟨⟨(R Z914 u90 90),(R (R Z5111 u26 26) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1932 38),Z6188,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z7043,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3686⟩⟩,⟨⟨⟨Z148,Z4224,Z148,Z148⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5381 u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2144,Z6599,Z2144,Z2144⟩,⟨(R u63 Z3037 63),Z7413,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4680,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u32 Z1401 32),(R (R Z5568 u26 26) u90 90),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2347,(R Z6777 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3232 63),Z7737,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4835 u72 72),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u38 Z1723 38),(R Z6040 u70 70),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2525 113),(R Z6939 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3495⟩,⟨⟨Z960,Z5186,Z960,Z960⟩,⟨Z1977,Z6232,Z1977,Z1977⟩,⟨(R u38 Z2770 38),Z7131,(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1000 116),Z5219,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u38 Z2032 38),(R Z6342 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u24 Z2874 24),(R Z7200 u118 118),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u38 Z256 38),Z4352,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u24 Z1192 24),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2179,(R Z6696 u118 118),Z2179,Z2179⟩,⟨(R u116 Z3108 116),Z7601,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4769 u72 72),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1483,(R Z5784 u100 100),Z1483,Z1483⟩,⟨(R u38 Z2368 38),(R Z6846 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3263 127),(R Z7780 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z758,(R Z4891 u72 72),Z758,Z758⟩,⟨(R Z1815 u100 100),(R Z6075 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6990 u70 70) u118 118),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1058,Z5295,Z1058,Z1058⟩,⟨Z2064,Z6492,Z2064,Z2064⟩,⟨(R u113 Z2955 113),(R Z7255 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4415 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1274,Z5501,Z1274,Z1274⟩,⟨(R u108 Z2269 108),(R (R Z6729 u70 70) u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3163 127),Z7643,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4794 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1515 32),(R Z5955 u70 70),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6890 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3316 u96 96),(R Z7828 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5068,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),Z6131,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2636 113),(R Z7015 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩⟩,⟨⟨⟨Z113,(R Z4036 u72 72),Z113,Z113⟩,⟨(R u24 Z1087 24),(R (R Z5334 u26 26) u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2115,(R Z6562 u118 118),Z2115,Z2115⟩,⟨Z3008,Z7322,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z441 65),Z4624,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R (R (R Z5543 u26 26) u90 90) u100 100),Z1375,Z1375⟩,⟨Z2328,Z6754,Z2328,Z2328⟩,⟨Z3210,(R Z7687 u118 118),Z3210,Z3210⟩⟩,⟨⟨Z695,(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),Z695,Z695⟩,⟨(R u32 (R u24 Z1624 24) 32),(R Z6023 u118 118),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨Z2494,(R Z6911 u70 70),Z2494,Z2494⟩,Z3395⟩,⟨⟨Z934,(R Z5117 u100 100),Z934,Z934⟩,⟨(R u38 Z1936 38),Z6196,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2706 49),(R Z7066 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3704⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4240,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z5394,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2154,Z6616,Z2154,Z2154⟩,⟨(R u127 Z3056 127),Z7449,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4700,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1428 76),(R (R Z5573 u26 26) u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2351,(R Z6791 u118 118),Z2351,Z2351⟩,⟨(R u63 Z3241 63),Z7742,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4861 u72 72) u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6050 u70 70),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2530 113),(R Z6965 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3501⟩,⟨⟨Z967,Z5195,Z967,Z967⟩,⟨Z2002,Z6250,Z2002,Z2002⟩,⟨(R u63 Z2814 63),(R Z7143 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1011 116),(R (R Z5227 u26 26) u90 90),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2036,Z6412,Z2036,Z2036⟩,⟨(R u116 Z2902 116),Z7228,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u38 Z263 38),Z4368,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R (R Z5427 u26 26) u90 90),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2187,(R Z6711 u118 118),Z2187,Z2187⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7614,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4776 u72 72),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1493,Z5839,Z1493,Z1493⟩,⟨Z2381,Z6865,Z2381,Z2381⟩,⟨(R u63 Z3267 63),(R Z7796 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4896 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1825,(R Z6086 u70 70),Z1825,Z1825⟩,⟨(R u113 Z2577 113),(R Z6997 u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3985 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1072,Z5309,Z1072,Z1072⟩,⟨(R (R Z2080 u72 72) u102 102),Z6534,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2965,(R Z7263 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z365 24),Z4452,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1283 u90 90),Z5507,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6733,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3175,Z7648,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R Z4798 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,Z5964,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6894 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z7839,Z3320,Z3320⟩⟩,⟨⟨(R Z886 u26 26),(R Z5078 u100 100),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1923,Z6155,Z1923,Z1923⟩,⟨(R u116 Z2684 116),(R Z7021 u70 70),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4144,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1091 24),(R (R Z5338 u26 26) u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2131,Z6567,Z2131,Z2131⟩,⟨(R Z3015 u90 90),(R Z7351 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4640,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1387,(R (R (R Z5548 u26 26) u90 90) u100 100),Z1387,Z1387⟩,⟨Z2338,Z6760,Z2338,Z2338⟩,⟨Z3219,(R Z7703 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z710,(R (R (R Z4821 u26 26) u72 72) u90 90),Z710,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6028,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2504,(R Z6920 u70 70),Z2504,Z2504⟩,Z3420⟩,⟨⟨Z939,(R Z5156 u100 100),Z939,Z939⟩,⟨(R u38 Z1940 38),Z6212,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2743 113),Z7108,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4254,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1167,Z5401,Z1167,Z1167⟩,⟨(R u108 Z2164 108),Z6627,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3063 127),(R Z7484 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,Z4716,Z512,Z512⟩,⟨Z1447,(R (R Z5581 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2355,(R Z6816 u118 118),Z2355,Z2355⟩,⟨(R u127 Z3250 127),Z7748,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4866 u72 72) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,(R Z6055 u70 70),Z1765,Z1765⟩,⟨(R u113 Z2534 113),(R Z6973 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3519⟩,⟨⟨Z972,Z5201,Z972,Z972⟩,⟨Z2009,Z6270,Z2009,Z2009⟩,⟨Z2829,(R Z7156 u118 118),Z2829,Z2829⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3821,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z981 24),Z5206,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2024,(R Z6288 u118 118),Z2024,Z2024⟩,⟨(R u127 Z2846 127),(R Z7172 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4304,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),Z5412,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2172,Z6659,Z2172,Z2172⟩,⟨(R (R Z3095 u44 44) u52 52),Z7588,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1470 u31 31),(R (R Z5586 u26 26) u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2360,(R Z6827 u118 118),Z2360,Z2360⟩,⟨(R u127 Z3255 127),(R Z7757 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4884 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1785,(R Z6064 u70 70),Z1785,Z1785⟩,⟨(R u49 Z2546 49),(R (R Z6980 u70 70) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1037,(R (R Z5232 u26 26) u90 90),Z1037,Z1037⟩,⟨(R u38 Z2042 38),Z6456,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2932 49),Z7238,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4396 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z5441,Z1235,Z1235⟩,⟨(R u108 Z2217 108),(R Z6718 u70 70),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3128 63),Z7629,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4783 u72 72),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1499,Z5852,Z1499,Z1499⟩,⟨Z2393,Z6873,Z2393,Z2393⟩,⟨(R u63 Z3272 63),Z7804,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4901 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1871,(R (R Z6096 u70 70) u118 118),Z1871,Z1871⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7005 u70 70),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4000 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1078 24),Z5324,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2086,Z6540,Z2086,Z2086⟩,⟨(R Z2990 u26 26),(R Z7276 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4476 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R (R Z5517 u26 26) u90 90),Z1343,Z1343⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6741,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3196,(R Z7665 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z669,(R Z4806 u72 72),Z669,Z669⟩,⟨(R Z1550 u96 96),Z5990,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z2476 u44 44),(R Z6902 u70 70),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3351⟩,⟨⟨Z903,Z5100,Z903,Z903⟩,⟨(R u38 Z1929 38),Z6170,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u116 Z2695 116),(R Z7033 u70 70),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4204,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,(R Z5374 u100 100),Z1096,Z1096⟩,⟨Z2141,(R Z6594 u118 118),Z2141,Z2141⟩,⟨(R u63 Z3024 63),(R Z7381 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4664,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1393,(R (R Z5563 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2343,Z6769,Z2343,Z2343⟩,⟨(R Z3227 u118 118),(R Z7732 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z720,(R (R Z4828 u72 72) u100 100),Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6035 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),(R (R Z6930 u70 70) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3489⟩,⟨⟨Z950,Z5180,Z950,Z950⟩,⟨(R u38 Z1945 38),(R Z6227 u118 118),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u38 Z2761 38),Z7128,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z994 u52 52),(R Z5212 u100 100),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2029,Z6310,Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z7181,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4332 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5417,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 Z2176 108),Z6671,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3100 108),Z7593,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4766 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,(R Z5770 u100 100),Z1480,Z1480⟩,⟨Z2364,Z6841,Z2364,Z2364⟩,⟨(R u127 Z3259 127),(R Z7768 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4888 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1812 u100 100),(R Z6070 u70 70),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2550 49),(R Z6984 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1052,(R Z5275 u100 100),Z1052,Z1052⟩,⟨(R u38 Z2046 38),Z6472,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2947 113),Z7250,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4409 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1259 u26 26),Z5486,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2224 108),(R Z6724 u70 70),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3153 127),Z7639,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4789 u72 72) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1504 32),Z5863,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2398 u102 102),(R Z6884 u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3293 127),(R Z7817 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5059 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,Z6104,Z1912,Z1912⟩,⟨(R u113 Z2633 113),(R Z7010 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4024 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1083,(R (R Z5328 u26 26) u90 90),Z1083,Z1083⟩,⟨Z2108,Z6548,Z2108,Z2108⟩,⟨Z3002,(R Z7288 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z434 65),(R Z4576 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1366 u31 31),(R (R Z5529 u26 26) u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2319,Z6747,Z2319,Z2319⟩,⟨Z3201,Z7677,Z3201,Z3201⟩⟩,⟨⟨Z689,(R Z4812 u72 72),Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6014,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u108 Z2491 108),(R Z6908 u70 70),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3372⟩,⟨⟨(R Z915 u90 90),(R (R Z5112 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1933 38),Z6190,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z7044,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3697⟩⟩,⟨⟨⟨Z151,Z4228,Z151,Z151⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z5391,(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2145,Z6600,Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z7424,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4684,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1403,(R (R Z5569 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2348,Z6778,Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R Z7739 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4836 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1724 38),(R Z6042 u70 70),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2526 113),(R (R Z6944 u70 70) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3496⟩,⟨⟨Z964,Z5189,Z964,Z964⟩,⟨Z1998,Z6234,Z1998,Z1998⟩,⟨(R u38 Z2773 38),Z7133,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1005 116),(R (R Z5222 u26 26) u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z2033 38),(R Z6344 u118 118),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u24 Z2875 24),Z7217,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u38 Z257 38),Z4356,(R u38 Z257 38),(R u38 Z257 38)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R (R Z5423 u26 26) u90 90),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2180,Z6699,Z2180,Z2180⟩,⟨(R u116 (R u108 Z3111 108) 116),(R Z7603 u118 118),(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1490,(R Z5785 u100 100),Z1490,Z1490⟩,⟨Z2377,Z6847,Z2377,Z2377⟩,⟨Z3264,(R Z7785 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z760 15),(R Z4892 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,(R Z6078 u70 70),Z1817,Z1817⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6993 u70 70),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1069,Z5297,Z1069,Z1069⟩,⟨(R (R Z2077 u100 100) u102 102),Z6495,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2956 113),Z7256,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4416 u26 26) u90 90),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1277,Z5503,Z1277,Z1277⟩,⟨(R u108 Z2271 108),(R Z6730 u70 70),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3164 127),Z7644,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4795 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1516 32),(R Z5956 u70 70),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6891 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,Z7829,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5069,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),Z6132,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z2678 116),(R Z7016 u70 70),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4040 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1088 24),(R (R Z5335 u26 26) u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2121,(R Z6563 u118 118),Z2121,Z2121⟩,⟨Z3012,Z7333,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z446 65),Z4628,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R (R (R Z5544 u26 26) u90 90) u100 100),Z1376,Z1376⟩,⟨Z2329,Z6756,Z2329,Z2329⟩,⟨Z3213,Z7689,Z3213,Z3213⟩⟩,⟨⟨Z703,(R (R (R Z4818 u26 26) u72 72) u90 90),Z703,Z703⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6024 u118 118),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2495,(R Z6913 u70 70),Z2495,Z2495⟩,Z3412⟩,⟨⟨Z935,(R Z5150 u100 100),Z935,Z935⟩,⟨(R u38 Z1937 38),Z6198,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2707 49),Z7097,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3706⟩⟩,⟨⟨⟨Z164,Z4244,Z164,Z164⟩,⟨Z1129,Z5396,Z1129,Z1129⟩,⟨Z2155,(R Z6622 u118 118),Z2155,Z2155⟩,⟨(R u127 Z3057 127),(R Z7451 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4704,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1430 76),(R (R Z5574 u26 26) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2352,Z6808,Z2352,Z2352⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7744,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4862 u72 72) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6051 u70 70),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2531 113),(R Z6970 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3505⟩,⟨⟨Z969,Z5196,Z969,Z969⟩,⟨Z2004,Z6254,Z2004,Z2004⟩,⟨(R u63 Z2821 63),Z7148,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 Z1012 116),(R (R Z5228 u26 26) u90 90),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2037,Z6428,Z2037,Z2037⟩,⟨(R (R Z2909 u88 88) u118 118),Z7229,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4372 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R (R Z5428 u26 26) u90 90),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2189,(R Z6712 u118 118),Z2189,Z2189⟩,⟨(R u116 Z3115 116),(R Z7616 u118 118),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4777 u72 72),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1494,Z5843,Z1494,Z1494⟩,⟨Z2384,(R Z6867 u118 118),Z2384,Z2384⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7797,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4897 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1831,(R Z6087 u70 70),Z1831,Z1831⟩,⟨Z2594,(R (R Z6999 u70 70) u118 118),Z2594,Z2594⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3986 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1074,(R (R Z5313 u26 26) u90 90),Z1074,Z1074⟩,⟨(R (R Z2081 u72 72) u100 100),Z6535,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2971,Z7264,Z2971,Z2971⟩⟩,⟨⟨(R u24 Z369 24),Z4456,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1285 u90 90),Z5508,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2280 108),Z6735,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3177,(R Z7650 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1546,Z5966,Z1546,Z1546⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6895 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,(R Z7851 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z887,Z5083,Z887,Z887⟩,⟨(R u38 Z1925 38),Z6156,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u116 Z2686 116),(R Z7023 u70 70),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4184,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1092 24),(R (R Z5339 u26 26) u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2133,Z6568,Z2133,Z2133⟩,⟨(R Z3016 u90 90),Z7355,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4644,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R (R (R Z5549 u26 26) u90 90) u100 100),Z1388,Z1388⟩,⟨Z2339,(R Z6762 u118 118),Z2339,Z2339⟩,⟨Z3222,Z7708,Z3222,Z3222⟩⟩,⟨⟨Z713,(R (R (R Z4822 u26 26) u72 72) u90 90),Z713,Z713⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6030 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),(R Z6921 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3451⟩,⟨⟨Z940,Z5174,Z940,Z940⟩,⟨(R u38 Z1941 38),Z6218,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2744 113),Z7112,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4258 u26 26) u90 90),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1168,Z5403,Z1168,Z1168⟩,⟨(R u108 Z2165 108),Z6639,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3068,(R Z7488 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z530 15),Z4724,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1452,(R (R Z5582 u26 26) u90 90),Z1452,Z1452⟩,⟨(R u38 Z2356 38),Z6818,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3251 127),Z7750,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4867 u72 72) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1770,(R Z6058 u70 70),Z1770,Z1770⟩,⟨(R u113 Z2535 113),(R Z6974 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3524⟩,⟨⟨Z973,Z5202,Z973,Z973⟩,⟨Z2010,Z6272,Z2010,Z2010⟩,⟨(R u127 Z2834 127),Z7159,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z982 24),Z5207,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2025,Z6290,Z2025,Z2025⟩,⟨(R u127 Z2847 127),Z7175,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4316 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),Z5414,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2173 108),Z6660,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3096 u44 44) u52 52),Z7589,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4758 u72 72) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1471 u31 31),(R Z5613 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2361,Z6832,Z2361,Z2361⟩,⟨(R u127 Z3256 127),Z7758,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4885 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1787,(R Z6066 u70 70),Z1787,Z1787⟩,⟨(R u49 Z2547 49),(R Z6981 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3560⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1046,(R (R Z5233 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u38 Z2043 38),Z6458,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2940 113),(R Z7246 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4400 u26 26) u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1248,Z5452,Z1248,Z1248⟩,⟨(R u108 Z2218 108),(R Z6719 u70 70),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3140 63),(R Z7632 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4784 u72 72),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1500,Z5853,Z1500,Z1500⟩,⟨(R Z2395 u102 102),(R Z6879 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7806 u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4902 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1873 38),(R Z6098 u70 70),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z7007 u70 70) u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4004 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1079 24),Z5325,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2104,Z6542,Z2104,Z2104⟩,⟨Z2992,Z7277,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z4500,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1344,(R (R Z5518 u26 26) u90 90),Z1344,Z1344⟩,⟨Z2295,Z6742,Z2295,Z2295⟩,⟨Z3197,(R Z7671 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z671,(R Z4809 u72 72),Z671,Z671⟩,⟨(R (R Z1552 u90 90) u96 96),Z5991,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2477 u44 44),(R Z6905 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3352⟩,⟨⟨(R Z912 u90 90),(R (R Z5103 u26 26) u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1930 38),Z6184,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R (R Z7036 u70 70) u118 118),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3683⟩⟩,⟨⟨⟨Z139,Z4208,Z139,Z139⟩,⟨Z1107,(R Z5378 u100 100),Z1107,Z1107⟩,⟨Z2142,(R Z6595 u118 118),Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R Z7393 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4668,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1394,(R (R Z5564 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2344,Z6770,Z2344,Z2344⟩,⟨(R Z3228 u118 118),Z7734,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4832 u72 72),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6038 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6935 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3491⟩,⟨⟨Z951,Z5182,Z951,Z951⟩,⟨(R u38 Z1946 38),Z6230,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u38 Z2767 38),Z7129,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,Z5215,Z998,Z998⟩,⟨Z2030,Z6311,Z2030,Z2030⟩,⟨Z2855,Z7187,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z4344,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R Z5418 u26 26) u90 90),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u108 Z2177 108),(R Z6694 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7595 u118 118),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4767 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,(R Z5779 u100 100),Z1481,Z1481⟩,⟨(R u38 Z2365 38),Z6842,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3260 127),Z7769,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4889 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1813 u100 100),(R Z6071 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2551 49),(R Z6985 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,Z5288,Z1053,Z1053⟩,⟨Z2048,(R Z6486 u118 118),Z2048,Z2048⟩,⟨(R u113 Z2952 113),Z7251,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4411 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1260 u26 26),Z5491,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2235,(R Z6725 u70 70),Z2235,Z2235⟩,⟨(R u127 Z3154 127),(R Z7641 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4791 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1510,Z5865,Z1510,Z1510⟩,⟨(R Z2400 u102 102),(R Z6888 u70 70),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3295 127),Z7819,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5063 u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1913,Z6106,Z1913,Z1913⟩,⟨(R u113 Z2634 113),(R Z7012 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4028 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1085,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1085,Z1085⟩,⟨Z2109,Z6555,Z2109,Z2109⟩,⟨Z3003,Z7289,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z437 65),(R Z4580 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R (R Z5530 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2326,Z6748,Z2326,Z2326⟩,⟨Z3203,(R Z7683 u118 118),Z3203,Z3203⟩⟩,⟨⟨Z690,(R (R (R Z4813 u26 26) u72 72) u90 90),Z690,Z690⟩,⟨(R u32 (R u24 Z1617 24) 32),Z6016,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u108 Z2492 108),(R Z6909 u70 70),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3376⟩,⟨⟨Z917,(R (R Z5113 u26 26) u90 90),Z917,Z917⟩,⟨(R u38 Z1934 38),Z6194,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2700,Z7046,Z2700,Z2700⟩,Z3699⟩⟩,⟨⟨⟨Z154,Z4232,Z154,Z154⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5392,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2146,Z6607,Z2146,Z2146⟩,⟨(R u127 Z3049 127),(R Z7442 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4693,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u32 Z1412 32),(R (R Z5570 u26 26) u90 90),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2349,Z6786,Z2349,Z2349⟩,⟨(R u63 Z3234 63),Z7740,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4847 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1725 38),(R Z6043 u70 70),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2527 113),(R Z6962 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3498⟩,⟨⟨Z965,Z5193,Z965,Z965⟩,⟨Z1999,Z6242,Z1999,Z1999⟩,⟨Z2775,(R Z7135 u118 118),Z2775,Z2775⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1006 116),(R (R Z5223 u26 26) u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u38 Z2034 38),Z6410,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2880 u52 52),Z7223,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u38 Z260 38),Z4360,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u24 Z1194 24),(R (R Z5424 u26 26) u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2181,Z6700,Z2181,Z2181⟩,⟨(R u116 Z3112 116),Z7608,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4771 u72 72),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1491,Z5823,Z1491,Z1491⟩,⟨Z2378,(R Z6854 u118 118),Z2378,Z2378⟩,⟨(R u63 Z3265 63),(R Z7792 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4893 u72 72),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1819,(R Z6079 u70 70),Z1819,Z1819⟩,⟨(R u113 Z2575 113),(R Z6994 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3906,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,Z5303,Z1070,Z1070⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z6518,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2958 113),Z7258,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4420 u26 26) u90 90),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1280,Z5504,Z1280,Z1280⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6731,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u127 Z3165 127),Z7645,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4796 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1534,Z5959,Z1534,Z1534⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6892 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z7832 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z864,Z5072,Z864,Z864⟩,⟨(R Z1920 u102 102),Z6136,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2680 116),(R Z7018 u70 70),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4044 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1089 24),(R (R Z5336 u26 26) u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2125,(R Z6564 u118 118),Z2125,Z2125⟩,⟨(R Z3013 u90 90),Z7334,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4632,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1381,Z1381⟩,⟨Z2330,Z6757,Z2330,Z2330⟩,⟨Z3215,Z7693,Z3215,Z3215⟩⟩,⟨⟨Z704,(R (R (R Z4819 u26 26) u72 72) u90 90),Z704,Z704⟩,⟨Z1659,Z6026,Z1659,Z1659⟩,⟨(R u108 Z2497 108),(R (R Z6915 u70 70) u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3417⟩,⟨⟨Z936,(R Z5153 u100 100),Z936,Z936⟩,⟨(R u38 Z1938 38),Z6200,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2738 113),Z7103,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3716⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4248,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1130 24),Z5399,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2156,(R Z6623 u118 118),Z2156,Z2156⟩,⟨(R u127 Z3061 127),Z7454,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4708,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1440 76),(R (R Z5575 u26 26) u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u38 Z2353 38),Z6811,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3248 127),(R Z7746 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4864 u72 72) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6052 u70 70),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2532 113),(R Z6971 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3514⟩,⟨⟨Z970,(R Z5198 u100 100),Z970,Z970⟩,⟨Z2006,Z6255,Z2006,Z2006⟩,⟨(R u63 Z2824 63),(R Z7150 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1016 116),(R (R Z5229 u26 26) u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2039,Z6436,Z2039,Z2039⟩,⟨Z2912,Z7231,Z2912,Z2912⟩⟩,⟨⟨Z268,(R (R Z4376 u26 26) u90 90),Z268,Z268⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z5429 u26 26) u90 90),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R Z2210 u44 44),(R Z6713 u70 70),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7619,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4780 u72 72),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1495,Z5844,Z1495,Z1495⟩,⟨Z2386,Z6868,Z2386,Z2386⟩,⟨(R u63 Z3269 63),Z7799,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4898 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6088 u70 70),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u49 Z2606 49),(R Z7000 u70 70),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3992 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1075,Z5314,Z1075,Z1075⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z6536,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2977,Z7268,Z2977,Z2977⟩⟩,⟨⟨(R u24 Z372 24),Z4460,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1286 u90 90),(R (R (R Z5511 u26 26) u90 90) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6738,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3192,Z7651,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z658 79),(R Z4800 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5982,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6897 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R Z888 u26 26),Z5084,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1926 38),(R Z6162 u118 118),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u116 Z2688 116),(R (R Z7025 u70 70) u118 118),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4188,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,Z5345,Z1093,Z1093⟩,⟨Z2134,Z6580,Z2134,Z2134⟩,⟨(R Z3017 u90 90),(R Z7360 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z455,Z4656,Z455,Z455⟩,⟨Z1389,(R (R (R Z5550 u26 26) u90 90) u100 100),Z1389,Z1389⟩,⟨Z2340,Z6763,Z2340,Z2340⟩,⟨(R Z3224 u118 118),(R Z7710 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z716,(R (R (R Z4823 u26 26) u72 72) u90 90),Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6031 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),(R Z6922 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3452⟩,⟨⟨Z941,Z5176,Z941,Z941⟩,⟨(R u38 Z1942 38),Z6219,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2745 113),Z7114,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4260 u26 26) u90 90),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1171,Z5405,Z1171,Z1171⟩,⟨(R u108 Z2166 108),Z6640,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3071,Z7567,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),Z4732,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1453,(R (R Z5583 u26 26) u90 90),Z1453,Z1453⟩,⟨(R u38 Z2357 38),Z6819,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3252 127),(R Z7752 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4879 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1771,(R Z6059 u70 70),Z1771,Z1771⟩,⟨(R u113 Z2537 113),(R Z6975 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3525⟩,⟨⟨(R u24 Z975 24),Z5203,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2013,Z6278,Z2013,Z2013⟩,⟨(R u127 Z2837 127),Z7162,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26867 ok26867)

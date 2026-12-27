import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s34486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 7748542319452104507412) (lf 57349)) (node (lf 4362346513) (lf 138549404860480) (lf 4362346513) (lf 4362346513)) (node (lf 7315496973) (lf 119852807864364) (lf 7315496973) (lf 7315496973)) (node (lf 9224444023324234301610) (lf 122609103093798) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79791760533807327459983364) (lf 3309923) (lf 8707773020082839044132) (lf 79791760533807327459983364)) (node (lf 1425552) (lf 1117024662070427760) (lf 1425552) (lf 1425552)) (node (lf 64327403610195) (lf 102259816398906) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306045013) (lf 1099000919121363032) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1140957193) (lf 107214061027352) (lf 9003001993354556440618) (lf 1140957193)) (node (lf 11585104751532957843482) (lf 98959536521240) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 50033349713947) (lf 981896874993287244) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 882780300735184904) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054144109948558278664) (lf 819750800632234030) (lf 1098993765584797778) (lf 84628054144109948558278664)) (node (lf 8486466154191170060422) (lf 8855247889082935050268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 1004396184787566604) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 8117450174931155845132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3260741) (lf 9003001981259928535060) (lf 1335431)) (node (lf 6778363941) (lf 112163272900684) (lf 6778363941) (lf 6778363941)) (node (lf 990904631520952460) (lf 819750795330633774) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823949) (lf 990896932791222314) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9597722763) (lf 3277173) (lf 9003074047650059616292) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 79169132527632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045589) (lf 112155823800384) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513076) (lf 7453115184498247565320) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10403094675) (lf 117660831105048) (lf 7748542345840383574084) (lf 10403094675)) (node (lf 16912908444) (lf 102259816349720) (lf 16912908444) (lf 16912908444)) (node (lf 9224371956933029609626) (lf 1080983764853276750) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599005) (lf 8707836055084459556872) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111115) (lf 963877534721294388) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745221) (lf 918820091528314908) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 860277698713649172) (lf 7315726437) (lf 7315726437)) (node (lf 3260685) (lf 945832894541742092) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 7453250307880231714852) (lf 2483200005)) (node (lf 162730271342600) (lf 119857706909774) (lf 162730271342600) (lf 162730271342600)) (node (lf 7583948873) (lf 918833285130879028) (lf 7583948873) (lf 7583948873)) (node (lf 16040943791) (lf 1004411581708681284) (lf 16040943791) (lf 16040943791))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 1098986069003108390) (lf 80999653353768227677749252)) (node (lf 12148170917) (lf 7527172381168909221904) (lf 12148170917) (lf 12148170917)) (node (lf 135804116066455) (lf 1135026961187029056) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 9002677715489687502856) (lf 16712130743) (lf 16712130743))) (node (node (lf 46730922074117) (lf 89620667170844) (lf 8707854102468317904964) (lf 46730922074117)) (node (lf 1614019) (lf 112155421147160) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 9298239996915272777818) (lf 8389369933) (lf 8389369933)) (node (lf 14093889000144529899582) (lf 738667307253137420) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14832378013) (lf 1135014320695902262) (lf 14832378013) (lf 14832378013)) (node (lf 118760746287240) (lf 9298140883638609985564) (lf 118760746287240) (lf 118760746287240)) (node (lf 1099008066820014244) (lf 105014366617636) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490077) (lf 7453223277486374420500) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3440987) (lf 7748515306650433257508) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 131948912214083) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63227623530515) (lf 837769591886659638) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577896691) (lf 1099000917913403462) (lf 16577896691) (lf 16577896691))) (node (node (lf 918820095555379338) (lf 107212048023568) (lf 8707664936990316838954) (lf 918820095555379338)) (node (lf 65424633258023) (lf 1134986279256702992) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901705) (lf 963880277192114248) (lf 8120901705) (lf 8120901705)) (node (lf 17249018101) (lf 909801896485896200) (lf 17249018101) (lf 17249018101))) (node (node (lf 1237015) (lf 100066497314860) (lf 1098987168515031110) (lf 1237015)) (node (lf 8412634141899923931268) (lf 136347495596056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1135028616763637916) (lf 1004410478170505224) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9445859000902036996286) (lf 972854491231862796) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 1135014320964337722) (lf 1269911) (lf 1269911)) (node (lf 1679437) (lf 131948912050220) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820872) (lf 1004423674189283364) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326251) (lf 765693307493105684) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 90119) (lf 3522875) (lf 9002920916466635718676) (lf 90119)) (node (lf 10805805200) (lf 109964249645128) (lf 10805805200) (lf 10805805200)) (node (lf 59929625468941) (lf 119852807913516) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722662957) (lf 122610042732582) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 900799099506311300) (lf 3228009) (lf 945846088681275428) (lf 900799099506311300)) (node (lf 1466419) (lf 79169132363792) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 7896107285733515526202) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389300) (lf 1099000919389798492) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88520417976457) (lf 102265520603160) (lf 7748515314347014651954) (lf 88520417976457)) (node (lf 12550758555) (lf 5234851864) (lf 12550758555) (lf 12550758555)) (node (lf 138003542139091) (lf 8855401037858544992332) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084829) (lf 7969885227341442498568) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10330573015638421438472) (lf 918841538044854318) (lf 9003002018643323879512) (lf 10330573015638421438472)) (node (lf 48933166964805) (lf 85767141982236) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876131) (lf 909832137485139980) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 7969885229540465754124) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3211591) (lf 801730896981180452) (lf 1597579)) (node (lf 125355399856260) (lf 981896882039767116) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472097415308) (lf 918829986595995694) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080994218402152652) (lf 1062972119015325738) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11476787339) (lf 3424633) (lf 972870983906312230) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 79170474704912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 1135019264605519936) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982748852) (lf 9002641686692668473352) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14161207443) (lf 131954482479128) (lf 8707773037675025088580) (lf 14161207443)) (node (lf 516151) (lf 5235015704) (lf 516151) (lf 516151)) (node (lf 6241869901) (lf 981902372551442516) (lf 6241869901) (lf 6241869901)) (node (lf 17249050861) (lf 1098953083654569992) (lf 17249050861) (lf 17249050861))) (node (node (lf 15944730714125) (lf 100066497396790) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286921) (lf 85767544750108) (lf 5973286921) (lf 5973286921)) (node (lf 7852630117) (lf 1004396185324437524) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 8707836057283482812428) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 765702103586127908) (lf 10000343173)) (node (lf 58827026571307) (lf 131954482479182) (lf 58827026571307) (lf 58827026571307)) (node (lf 630857) (lf 8855337974269622157364) (lf 630857) (lf 630857)) (node (lf 7584194665) (lf 1004423676336767044) (lf 7584194665) (lf 7584194665))) (node (node (lf 81000834017453136196747268) (lf 10939383875) (lf 1062960569982205990) (lf 81000834017453136196747268)) (node (lf 134702322573477) (lf 8855337954478412857360) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 918844280784126024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 7231862342004387381256) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371656237074) (lf 89620667285532) (lf 9003074065242245660740) (lf 83418980840616371656237074)) (node (lf 1613893) (lf 1080976068271767576) (lf 1613893) (lf 1613893)) (node (lf 51132995575837) (lf 122608700391487) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105567) (lf 7305649320498383061004) (lf 2105567) (lf 2105567))) (node (node (lf 14832345229) (lf 900827140340645946) (lf 14832345229) (lf 14832345229)) (node (lf 58829979639883) (lf 98960341893164) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274567) (lf 860285396368900132) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 738671709728833556) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 8707745998485074772004) (lf 4765048839)) (node (lf 59926403915789) (lf 138549404860500) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 981884780365217846) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 122609103339594) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 981891930814890000) (lf 882798992432857130) (lf 5301739535)) (node (lf 16577388723) (lf 1116971880478834704) (lf 16577388723) (lf 16577388723)) (node (lf 136903762043081) (lf 1135017065582329928) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056315) (lf 1062924286098194440) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 109964249595948) (lf 8117540281008563880010) (lf 5838921751)) (node (lf 47833655336967) (lf 1117010363385823256) (lf 47833655336967) (lf 47833655336967)) (node (lf 761945) (lf 1004423672310235144) (lf 761945) (lf 761945)) (node (lf 1056893) (lf 1098955282677284876) (lf 1056893) (lf 1056893))) (node (node (lf 1237135) (lf 112163272884288) (lf 1237135) (lf 1237135)) (node (lf 5167996941) (lf 109956397858860) (lf 5167996941) (lf 5167996941)) (node (lf 7449960523) (lf 1062954526426628132) (lf 7449960523) (lf 7449960523)) (node (lf 3359023) (lf 7969795161945964691476) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 8707809040083765051412) (lf 77978150488493595035746308)) (node (lf 352291) (lf 963880284506996808) (lf 352291) (lf 352291)) (node (lf 130306960629963) (lf 981902372551442476) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 14966128678) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 109960827576452) (lf 3244397) (lf 972867686445547556) (lf 109960827576452)) (node (lf 92487031319406406267060242) (lf 981863889643962384) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51133264076869) (lf 1080966172667183162) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028083) (lf 1099008066416705644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 720655664502898824) (lf 109962102112280) (lf 9002983983354093436978) (lf 720655664502898824)) (node (lf 12550840477) (lf 136347495268376) (lf 12550840477) (lf 12550840477)) (node (lf 138003542139035) (lf 9150666036628746534988) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419804) (lf 909801898499457032) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 963865988708352046) (lf 1098999263142936668) (lf 6107389979)) (node (lf 7047028807) (lf 1134992876326354972) (lf 7047028807) (lf 7047028807)) (node (lf 1892515) (lf 1004421473555382284) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 9002902897670079692812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3342663) (lf 972867685371396132) (lf 1089541)) (node (lf 6912598055) (lf 1135019264605519907) (lf 6912598055) (lf 6912598055)) (node (lf 5302181903) (lf 981880382318706734) (lf 5302181903) (lf 5302181903)) (node (lf 1957999) (lf 1004411580500721714) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3187075) (lf 1098971775351734310) (lf 13624500363)) (node (lf 64324987412501) (lf 819734302656217104) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104419557713788950) (lf 131948912164928) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147479) (lf 6567707497755597504520) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 138551552344088) (lf 945863680867319876) (lf 7748434236364146507923)) (node (lf 1564847) (lf 918844280247222296) (lf 1564847) (lf 1564847)) (node (lf 68725718605909) (lf 1080983764853276756) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549853) (lf 7231790286609372577804) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164982626875818004) (lf 107214598160438) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 110514274869385) (lf 1134992876326469660) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 1004413777510744084) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 1062926485121990668) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074117765) (lf 3293523) (lf 7305712384087305895972) (lf 11074117765)) (node (lf 90068884532266470469812234) (lf 138551552344142) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 925769) (lf 8855355988668131672116) (lf 925769) (lf 925769)) (node (lf 140753663541484) (lf 1098986074036666436) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 112710479093899) (lf 837759150552727568) (lf 118754235842598) (lf 112710479093899)) (node (lf 2007221) (lf 7896125277042280857616) (lf 2007221) (lf 2007221)) (node (lf 48934106603545) (lf 9150503904843137646664) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926621122665) (lf 7969732104954111623176) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 945864780378947654) (lf 99516339626131)) (node (lf 97926681115941660810297348) (lf 117653516173336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139103053766861) (lf 1004379691844468744) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056415) (lf 8117306059743079727116) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 107214866595898) (lf 221207) (lf 221207)) (node (lf 99740291233316286277107722) (lf 102258876825644) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781959) (lf 1004411579561197604) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 882786895388786708) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 7969885242734605287460) (lf 13355835527)) (node (lf 1351139264859242508) (lf 1117010366271782998) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 133605092909203) (lf 8855355989767643299894) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 1004421478253002834) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 1116999919636250640) (lf 909820590197129258) (lf 9731956875)) (node (lf 1491124) (lf 8855419019271705673744) (lf 1491124) (lf 1491124)) (node (lf 136354006221000) (lf 9298239987019668127816) (lf 136354006221000) (lf 136354006221000)) (node (lf 8255135803) (lf 7453250292487068925960) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 13086867500) (lf 9003002010946742485066) (lf 14429642887)) (node (lf 98531217821732469624815622) (lf 1117024657037197336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 729121) (lf 1099000913752653832) (lf 729121) (lf 729121)) (node (lf 8658034753) (lf 765688909446594572) (lf 8658034753) (lf 8658034753))) (node (node (lf 8191210140627507527822) (lf 13086916672) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59929625469003) (lf 112155421147180) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846266603) (lf 105014769303590) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 7969876226739257507860) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 8707836061681529323540) (lf 1335429)) (node (lf 1466531) (lf 1117002669690388552) (lf 1466531) (lf 1466531)) (node (lf 121509793800333) (lf 1117012562409111596) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091627) (lf 134155384815654) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033271307) (lf 3457393) (lf 8707854084876131860516) (lf 5033271307)) (node (lf 133603213615283) (lf 7526974222785304559632) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972254741) (lf 109956800512064) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028021) (lf 6272523563778688778248) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570207763) (lf 10939383832) (lf 8117459212916736180292) (lf 5570207763)) (node (lf 12483723420) (lf 918833285130780696) (lf 12483723420) (lf 12483723420)) (node (lf 138003407790235) (lf 136347495596110) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245805) (lf 8707809033486695284744) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698127515) (lf 878304193998700596) (lf 14698127515) (lf 14698127515)) (node (lf 57729259986953) (lf 8043681221830785957916) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 1062954524816015372) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 909804097522712588) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 1098968476816818212) (lf 4630585349)) (node (lf 2617548809) (lf 5637783619) (lf 2617548809) (lf 2617548809)) (node (lf 647245) (lf 1080959575597416494) (lf 647245) (lf 647245)) (node (lf 7449731119) (lf 1004423675128807474) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957921293) (lf 3416479) (lf 972885277557686310) (lf 24740957921293)) (node (lf 1482931) (lf 918813493921579024) (lf 1482931) (lf 1482931)) (node (lf 135804250415303) (lf 131948912214080) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 7748299118475156291592) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465171) (lf 819744752848519196) (lf 972885278631592004) (lf 29139004465171)) (node (lf 565315) (lf 981894675969933336) (lf 565315) (lf 565315)) (node (lf 68725718605853) (lf 1135039055815114836) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 7969660049559096819724) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230797) (lf 963877534855512118) (lf 121506572230797) (lf 121506572230797)) (node (lf 972888033719779464) (lf 1116978477548601372) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676901) (lf 122605479460884) (lf 15906676901) (lf 15906676901)) (node (lf 3522841) (lf 6272631656766815633428) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 801730900605157412) (lf 13221798021)) (node (lf 837765199679471754) (lf 119857706909780) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 963869282075836468) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 1004421477447696454) (lf 7986896979) (lf 7986896979))) (node (node (lf 112710479093893) (lf 918813493921341456) (lf 129749620686886) (lf 112710479093893)) (node (lf 16443154597) (lf 963849490866487312) (lf 16443154597) (lf 16443154597)) (node (lf 66526426882073) (lf 981894675969982536) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872528070710259417176) (lf 9002749773083725561864) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 98966516703378) (lf 1080971123422527516) (lf 8707836089169320017990) (lf 98966516703378)) (node (lf 125907571875973) (lf 138546787237912) (lf 125907571875973) (lf 125907571875973)) (node (lf 138553297944780) (lf 122604673613832) (lf 138553297944780) (lf 138553297944780)) (node (lf 2023615) (lf 765688905285812236) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 963877535123947578) (lf 1319063) (lf 1319063)) (node (lf 981896882577490058) (lf 5235015724) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7047274569) (lf 1004418176631062564) (lf 7047274569) (lf 7047274569)) (node (lf 3211559) (lf 1062930883167961108) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1677795335) (lf 3162467) (lf 9002902910864219226148) (lf 1677795335)) (node (lf 11745452175) (lf 1080983770423492698) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970752647314) (lf 981884780365381686) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306159701) (lf 1099000918718709842) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745222791) (lf 107212852920344) (lf 8117540263416377835562) (lf 11745222791)) (node (lf 2031796) (lf 85767544340504) (lf 2031796) (lf 2031796)) (node (lf 67626206978131) (lf 1080976068271784012) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980598971) (lf 7305793433487435923464) (lf 16980598971) (lf 16980598971))) (node (node (lf 48929945346069) (lf 131952334995500) (lf 8707836095766389784658) (lf 48929945346069)) (node (lf 127008023044231) (lf 900805692213264412) (lf 127008023044231) (lf 127008023044231)) (node (lf 942183) (lf 1004392886252634124) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 8707664920497642422284) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346525) (lf 119859854393408) (lf 4362346525) (lf 4362346525)) (node (lf 7315497029) (lf 1080976068271767596) (lf 7315497029) (lf 7315497029)) (node (lf 16040943787) (lf 107764957872166) (lf 16040943787) (lf 16040943787)) (node (lf 3424565) (lf 9002893894868871446548) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 8117477200926966628372) (lf 90117)) (node (lf 270353) (lf 138551552344128) (lf 270353) (lf 270353)) (node (lf 59929625468997) (lf 131948912164908) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 115461539381286) (lf 1941613) (lf 1941613))) (node (node (lf 110510650499207) (lf 3342691) (lf 9002920925262728740900) (lf 110510650499207)) (node (lf 1966254) (lf 1135039058432458864) (lf 1966254) (lf 1966254)) (node (lf 48933972369429) (lf 102260219052090) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528305913909) (lf 120959097700444) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035172900632860393480) (lf 107214463729688) (lf 1062942977796407338) (lf 10035172900632860393480)) (node (lf 12550824107) (lf 4295327768) (lf 12550824107) (lf 12550824107)) (node (lf 12765696388745191374874) (lf 1080976068271833164) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846119099) (lf 8707745983091911983112) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330573015638421454868) (lf 95668450885678) (lf 9003074072938827055186) (lf 10330573015638421454868)) (node (lf 1035945575395639430) (lf 7379517370382741323804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925349) (lf 860285394758287372) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 882782499758440460) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3293509) (lf 1062930883168501780) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 112155823800355) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1062962225558880396) (lf 837765192497971246) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091597) (lf 1004423674591936554) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10403029131) (lf 3309941) (lf 801734195516096550) (lf 10403029131)) (node (lf 8929061901273753084066) (lf 900799095143497744) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135043605) (lf 963882476215304256) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863540) (lf 8117197971152999383048) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12013707411) (lf 119857706909720) (lf 7969903274725300846660) (lf 12013707411)) (node (lf 1564735) (lf 1080966172666970136) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 1135026961187029070) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 990866691792273416) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698373275) (lf 1080962877555081268) (lf 14698373275) (lf 14698373275)) (node (lf 48933166948361) (lf 8043699236229295472668) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 1004392886789505044) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 9002956940865608237068) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 7748398213060121411620) (lf 4630683653)) (node (lf 162734700544036) (lf 119859854393422) (lf 162734700544036) (lf 162734700544036)) (node (lf 925775) (lf 98961684168756) (lf 925775) (lf 925775)) (node (lf 16040911023) (lf 1004413780731969604) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 108858631045158) (lf 81000833945388945089052676)) (node (lf 12148170901) (lf 900799095546380304) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061571270) (lf 1117024657037197376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 738665108229881864) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801155093) (lf 107212853215260) (lf 9003002007648207601732) (lf 46732801155093)) (node (lf 1630403) (lf 112155823800344) (lf 1630403) (lf 1630403)) (node (lf 6241755165) (lf 9298276025712291807322) (lf 6241755165) (lf 6241755165)) (node (lf 2105595) (lf 6272631652368769122316) (lf 2105595) (lf 2105595))) (node (node (lf 10537312397) (lf 102265520652346) (lf 10537312397) (lf 10537312397)) (node (lf 1663051) (lf 9298239962830412316700) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 122606552662052) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 7748371182666264117268) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 7969876235535350530084) (lf 2617368583)) (node (lf 24741897609229) (lf 131954482479188) (lf 24741897609229) (lf 24741897609229)) (node (lf 63228026216531) (lf 918834384642506806) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846332147) (lf 1004418179181199434) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095354028164) (lf 89619862028304) (lf 7305793452179133595690) (lf 918820095354028164)) (node (lf 11437512784544503578646) (lf 963849490866536464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973286937) (lf 981894675970031688) (lf 5973286937) (lf 5973286937)) (node (lf 16712114393) (lf 945830694041731080) (lf 16712114393) (lf 16712114393))) (node (node (lf 3691192343) (lf 10939269164) (lf 7969939306820854759498) (lf 3691192343)) (node (lf 1026930679425286276) (lf 138546787287064) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 138553297830044) (lf 1004413776705437704) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105473) (lf 990868890009780236) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 109962102112320) (lf 1269903) (lf 1269903)) (node (lf 5167996997) (lf 136347495432236) (lf 5167996997) (lf 5167996997)) (node (lf 1925227) (lf 105014367158308) (lf 1925227) (lf 1925227)) (node (lf 3375405) (lf 8707628896098669903892) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 7969939277134040809492) (lf 155655)) (node (lf 1335331) (lf 109962102210632) (lf 1335331) (lf 1335331)) (node (lf 121509793849541) (lf 131948912214060) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 120959097602086) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 900799099506311300) (lf 3309929) (lf 8707809048879858073636) (lf 900799099506311300)) (node (lf 63225878454323) (lf 918813493921251344) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327135158341) (lf 102260219166778) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434528969722038816768052) (lf 129757338239080) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731940489) (lf 107214866432024) (lf 9002893911361545863218) (lf 9731940489)) (node (lf 16845856939) (lf 5637505048) (lf 16845856939) (lf 16845856939)) (node (lf 121510733439131) (lf 9150548943038434689100) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558125) (lf 891787499989942280) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269787) (lf 107214061289518) (lf 1062968266563846232) (lf 1269787)) (node (lf 57729259987013) (lf 85767544635420) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 1004413776973873164) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 8117459182130410602508) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3227975) (lf 882795691481808932) (lf 1335443)) (node (lf 1026919682161262724) (lf 1080976071694614604) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302214727) (lf 95662746632238) (lf 5302214727) (lf 5302214727)) (node (lf 1135039063399416012) (lf 1099000916034355242) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 13624270987) (lf 3449251) (lf 990885382684229670) (lf 13624270987)) (node (lf 1482805) (lf 1116971880478507024) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 5637783616) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 6051198663690790535176) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 136350381572120) (lf 9002920942854914785348) (lf 12013756563)) (node (lf 516143) (lf 5637668888) (lf 516143) (lf 516143)) (node (lf 8389369947) (lf 1080981565829988436) (lf 8389369947) (lf 8389369947)) (node (lf 17249050845) (lf 9003074032256896827400) (lf 17249050845) (lf 17249050845))) (node (node (lf 51129237069845) (lf 107214598045750) (lf 51129237069845) (lf 51129237069845)) (node (lf 7047028745) (lf 963856087936253980) (lf 7047028745) (lf 7047028745)) (node (lf 7315693637) (lf 1004400583371014164) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 990868890815528972) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3162451) (lf 8707628904894762926116) (lf 11074084997)) (node (lf 32438613270539) (lf 136350381572174) (lf 32438613270539) (lf 32438613270539)) (node (lf 7583932489) (lf 918833285265195060) (lf 7583932489) (lf 7583932489)) (node (lf 13577380161132323242088) (lf 107764958167108) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000834017453136398098436) (lf 117658683621443) (lf 115455700910118) (lf 81000834017453136398098436)) (node (lf 134702322573461) (lf 9298059812248247402512) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 7896125307828606435400) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 7305649318299359805448) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840614172431630340) (lf 107212853329948) (lf 7748542346939895201862) (lf 83418980840614172431630340)) (node (lf 97926681115943860034904130) (lf 1117004865827602456) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68725718556701) (lf 122609103093823) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 7453223273088327909388) (lf 2105535) (lf 2105535))) (node (node (lf 8117288054694580748428) (lf 918836589504331834) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979607051) (lf 981883680853491756) (lf 58829979607051) (lf 58829979607051)) (node (lf 7047274535) (lf 1004400584444756004) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 8707601874500905631764) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9002893903664964468772) (lf 9597689991)) (node (lf 1351104630041640972) (lf 138551552344148) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 102158438020455122562727954) (lf 7527172402059630149686) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 1062972121162809418) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 1080953530431176720) (lf 8707746001783609655338) (lf 5301723147)) (node (lf 16577388695) (lf 1134986279256752144) (lf 16577388695) (lf 16577388695)) (node (lf 14564376776) (lf 9150548940839411433544) (lf 14564376776) (lf 14564376776)) (node (lf 8389615707) (lf 1098953083654029320) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 112161125400620) (lf 8707836091368343273546) (lf 12282159251)) (node (lf 47834057990151) (lf 1135024762163740696) (lf 47834057990151) (lf 47834057990151)) (node (lf 8657805401) (lf 105012488110088) (lf 8657805401) (lf 8657805401)) (node (lf 8658067521) (lf 7231889365801174908940) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826967) (lf 10939383872) (lf 1826967) (lf 1826967)) (node (lf 51132458688581) (lf 109956800512044) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255266891) (lf 1062972118612672548) (lf 8255266891) (lf 8255266891)) (node (lf 3408175) (lf 801722104512135188) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 9002956945263654748180) (lf 1106053)) (node (lf 417827) (lf 981894683016511560) (lf 417827) (lf 417827)) (node (lf 121509793849485) (lf 1080981565829988396) (lf 121509793849485) (lf 121509793849485)) (node (lf 110016824881924623630630988) (lf 129755190755366) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1138699) (lf 3309933) (lf 8707836070477622345764) (lf 1138699)) (node (lf 102816619602099) (lf 1080943082922508304) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672078421) (lf 1135009369000935482) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641320629) (lf 5460866824533992112136) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1204243) (lf 109964249595928) (lf 1098976173398753330) (lf 1204243)) (node (lf 16980074677) (lf 138546786959384) (lf 16980074677) (lf 16980074677)) (node (lf 138003407855819) (lf 117653516222542) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619420) (lf 8707773004689676255240) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361555) (lf 1080971124630487086) (lf 9003074078436385194076) (lf 10537361555)) (node (lf 4899528713) (lf 7527172387765978988572) (lf 4899528713) (lf 4899528713)) (node (lf 1990891) (lf 990896930777956364) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 7748542315054057996300) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3162443) (lf 990882084149313572) (lf 872488965)) (node (lf 3691307015) (lf 1135019269370642508) (lf 3691307015) (lf 3691307015)) (node (lf 43435743043599) (lf 7527172397661583638574) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 1004413779524010034) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 97863514603558) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 9297978747454954586128) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713690646) (lf 138546787237952) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121147447) (lf 7231790284410349322248) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 89620667007004) (lf 8707809066472044118084) (lf 1220629)) (node (lf 175926223028256) (lf 109956397858840) (lf 175926223028256) (lf 175926223028256)) (node (lf 51133398294557) (lf 1117012562409111636) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980484317) (lf 7305577262904345001996) (lf 16980484317) (lf 16980484317))) (node (node (lf 10478164982626875817996) (lf 100066497560630) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 119310502125705) (lf 963856087936303132) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 1004418175557320724) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 1098955282677825548) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 7453286336677250744356) (lf 13221601413)) (node (lf 102816082649227) (lf 117653516222499) (lf 102816082649227) (lf 102816082649227)) (node (lf 598033) (lf 98961684283444) (lf 598033) (lf 598033)) (node (lf 1990771) (lf 1099000917779185732) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720901) (lf 89619861864464) (lf 1062968266563715110) (lf 86321394720901)) (node (lf 12148056213) (lf 9150503874056812068880) (lf 12148056213) (lf 12148056213)) (node (lf 5973401673) (lf 9298077857433082495048) (lf 5973401673) (lf 5973401673)) (node (lf 66528306077785) (lf 8117306057544056471560) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99516339626117) (lf 981874339434151964) (lf 9002956972751445442630) (lf 99516339626117)) (node (lf 97926681115943859833552900) (lf 119852807864344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 121510733389981) (lf 1004384089891045384) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056383) (lf 738667311682322444) (lf 2056383) (lf 2056383))) (node (node (lf 188431) (lf 102265520816186) (lf 188431) (lf 188431)) (node (lf 129207314784459) (lf 102260219002924) (lf 129207314784459) (lf 129207314784459)) (node (lf 135255904018630) (lf 909832139095752740) (lf 135255904018630) (lf 135255904018630)) (node (lf 3260709) (lf 945837291111497748) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 8117459195324550135844) (lf 13355901063)) (node (lf 1433647) (lf 1135024764781297750) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 100061195911222) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9224480056519836713138) (lf 1004423677276291154) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 1134996725959720976) (lf 8707773023381373927466) (lf 9731956871)) (node (lf 16644489396) (lf 9298140877041540218896) (lf 16644489396) (lf 16644489396)) (node (lf 16644776136) (lf 112155823816780) (lf 16644776136) (lf 16644776136)) (node (lf 16980599027) (lf 8117333079141820743688) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 10939433004) (lf 1062960569982451786) (lf 14429905047)) (node (lf 127008023060679) (lf 1135039055815114776) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585337443753328672) (lf 860268902083624972) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1056881) (lf 7305712370893166362636) (lf 1056881) (lf 1056881))) (node (node (lf 1318945) (lf 117658683621440) (lf 1318945) (lf 1318945)) (node (lf 51132458688525) (lf 112155823800364) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726091) (lf 122606955348006) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 8117450179329202356244) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 9002983966861419020308) (lf 1597573)) (node (lf 1351717) (lf 1117002671837872200) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 1135026961187029036) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 1004410480452206634) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2885804043) (lf 3482023) (lf 9003001990056021557284) (lf 2885804043)) (node (lf 102816619585683) (lf 702640712344371216) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610133) (lf 963880277192015936) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641205941) (lf 6567671468958578475016) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5570256915) (lf 13086867480) (lf 891820485338775620) (lf 5570256915)) (node (lf 16912957620) (lf 98961684070424) (lf 16912957620) (lf 16912957620)) (node (lf 9224371956933029675210) (lf 138546787287118) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599029) (lf 9002956938666584981512) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550627475) (lf 98966985769012) (lf 12550627475) (lf 12550627475)) (node (lf 5973286981) (lf 8855337961075482624028) (lf 5973286981) (lf 5973286981)) (node (lf 1990819) (lf 1062972117002059788) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 8707773006888699510796) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 6567806592340562624548) (lf 1409392645)) (node (lf 7046750245) (lf 13086916686) (lf 7046750245) (lf 7046750245)) (node (lf 7583948877) (lf 1135002771931168814) (lf 7583948877) (lf 7583948877)) (node (lf 16175194347) (lf 122607492726834) (lf 16175194347) (lf 16175194347))) (node (node (lf 42333143965709) (lf 3506557) (lf 990899676335603750) (lf 42333143965709)) (node (lf 12148170917) (lf 79170072215568) (lf 12148170917) (lf 12148170917)) (node (lf 119311441649815) (lf 138546787287104) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130803) (lf 8117233999950018412552) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944596496389) (lf 878301993364799516) (lf 8707836088069808390212) (lf 15944596496389)) (node (lf 581699) (lf 1080973869248479256) (lf 581699) (lf 581699)) (node (lf 6241820749) (lf 1135043453861691476) (lf 6241820749) (lf 6241820749)) (node (lf 1056879) (lf 8117234002149041668108) (lf 1056879) (lf 1056879))) (node (node (lf 14832345243) (lf 981891933365026870) (lf 14832345243) (lf 14832345243)) (node (lf 110514207752328) (lf 1134992876326518812) (lf 110514207752328) (lf 110514207752328)) (node (lf 16443547845) (lf 1062972117538930708) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 6567779561946705330196) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 8707664933691781955620) (lf 7231862348606289805445)) (node (lf 1053944579064422562) (lf 119859854393428) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618231379) (lf 981883680853753908) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896947) (lf 1004423676470984774) (lf 7986896947) (lf 7986896947))) (node (node (lf 702640716170477700) (lf 918823943845543952) (lf 134148204068902) (lf 702640716170477700)) (node (lf 16443154581) (lf 981863889644404752) (lf 16443154581) (lf 16443154581)) (node (lf 5973385289) (lf 1080973869248528456) (lf 5973385289) (lf 5973385289)) (node (lf 13872528070710125199448) (lf 765686706262556680) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 98966046916740) (lf 1116999920441557020) (lf 8707854103567829532742) (lf 98966046916740)) (node (lf 125907840311429) (lf 117653516222488) (lf 125907840311429) (lf 125907840311429)) (node (lf 121510666272924) (lf 1004396184519131144) (lf 121510666272924) (lf 121510666272924)) (node (lf 1958111) (lf 882782497342275596) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 981891933633462330) (lf 1319055) (lf 1319055)) (node (lf 1053954476615417994) (lf 5637668908) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584161893) (lf 972882533879054372) (lf 7584161893) (lf 7584161893)) (node (lf 3424553) (lf 1098959680723795988) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1677860873) (lf 3195235) (lf 7969903257133114802212) (lf 1677860873)) (node (lf 16040452267) (lf 1117012567442522202) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 1080963973643927606) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867109) (lf 1004423677678944344) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1187857) (lf 10939105304) (lf 972870984980430890) (lf 1187857)) (node (lf 1531963) (lf 981870486713761816) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 1117004865827618892) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 7453367386077380771848) (lf 16846315739) (lf 16846315739))) (node (node (lf 48929945346057) (lf 136350381572140) (lf 9002984000946279481426) (lf 48929945346057)) (node (lf 1035945575462789314) (lf 85767141818396) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 942187) (lf 105012756004876) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 7305793435686459179020) (lf 17249050865) (lf 17249050865))) (node (node (lf 270365) (lf 131952334995520) (lf 270365) (lf 270365)) (node (lf 5167947789) (lf 1117004865827602476) (lf 5167947789) (lf 5167947789)) (node (lf 16846250187) (lf 122608700391462) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 7748524305053594992660) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 909808495569223700) (lf 155653)) (node (lf 532513) (lf 918844286085726280) (lf 532513) (lf 532513)) (node (lf 51132458639373) (lf 138546787237932) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722712109) (lf 122609640030246) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 110510650499205) (lf 3178857) (lf 7969939285930133831716) (lf 110510650499205)) (node (lf 16107552912) (lf 1135043458626453624) (lf 16107552912) (lf 16107552912)) (node (lf 51132995625029) (lf 1080966172667019322) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329169461) (lf 122610311299164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956877) (lf 100066497314840) (lf 1098971775352242218) (lf 9731956877)) (node (lf 12550824091) (lf 109955994976280) (lf 12550824091) (lf 12550824091)) (node (lf 12765696388745191309338) (lf 1117004865827668044) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9298289549712696230074) (lf 9002893888271801679880) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330573011789929414664) (lf 107214061174830) (lf 990910672257384536) (lf 10330573011789929414664)) (node (lf 1646665) (lf 819740899725983772) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 1004410478438940684) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 8707745985290935238668) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3342661) (lf 1098959680724336660) (lf 1204363)) (node (lf 98967120789636) (lf 112163272949836) (lf 98967120789636) (lf 98967120789636)) (node (lf 1062970472097464460) (lf 837765193840148526) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590605) (lf 105014769811498) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 3342709) (lf 882798990016725030) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 918813493921415184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 981896874993221696) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498612) (lf 630578721601978376) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161191059) (lf 119859854393368) (lf 8117477227315245695044) (lf 14161191059)) (node (lf 532543) (lf 109955995140120) (lf 532543) (lf 532543)) (node (lf 1810525) (lf 1117024657037197390) (lf 1810525) (lf 1810525)) (node (lf 17249050869) (lf 9003001974662858768392) (lf 17249050869) (lf 17249050869))) (node (node (lf 8043618171440365453450) (lf 837769597188259894) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259970569) (lf 8855355975473992138780) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 105013292875796) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 8117540246923703418892) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 7969759141945038684196) (lf 4630814725)) (node (lf 1400875) (lf 131948912164899) (lf 1400875) (lf 1400875)) (node (lf 647185) (lf 7527172400960118521908) (lf 647185) (lf 647185)) (node (lf 1974385) (lf 1004418178778546244) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 1062958370958917670) (lf 81000834017446539126980612)) (node (lf 16443154611) (lf 900799095949033488) (lf 16443154611) (lf 16443154611)) (node (lf 9076798002144061571222) (lf 1135039055815114816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 6272631650169745866760) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 900809546141335580) (lf 1062957271447568452) (lf 46732801187861)) (node (lf 1663171) (lf 963882476215304216) (lf 1663171) (lf 1663171)) (node (lf 8389369885) (lf 122605479125012) (lf 8389369885) (lf 8389369885)) (node (lf 2105591) (lf 6567779557548658819084) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 107214866481210) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033081294923) (lf 9298275991627431346204) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449944167) (lf 860280998322323492) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 7969732111551181389844) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3539291) (lf 8117450188125295378468) (lf 4764852231)) (node (lf 59926403964965) (lf 136350381572180) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033618214931) (lf 100060793143350) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662547) (lf 1004421477716131914) (lf 16443662547) (lf 16443662547))) (node (node (lf 918820095555379332) (lf 107212048072720) (lf 7969876238833885413418) (lf 918820095555379332)) (node (lf 11437512784544503480342) (lf 981863889644453904) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901657) (lf 1080973869248577608) (lf 8120901657) (lf 8120901657)) (node (lf 17249018073) (lf 972852292208607240) (lf 17249018073) (lf 17249018073))) (node (node (lf 5838675991) (lf 13086752812) (lf 8117513259410799607882) (lf 5838675991)) (node (lf 1026932878448541828) (lf 981902372551442456) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1827035) (lf 1004418174752014344) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 76972793577484) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 109964249595968) (lf 1564827) (lf 1564827)) (node (lf 6241755211) (lf 138546787123244) (lf 6241755211) (lf 6241755211)) (node (lf 7315742795) (lf 122606553202724) (lf 7315742795) (lf 7315742795)) (node (lf 3391789) (lf 7231925398996240449556) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 8117513229723985657876) (lf 155659)) (node (lf 303139) (lf 109964249694280) (lf 303139) (lf 303139)) (node (lf 130305886871749) (lf 136347495596076) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 122610311200806) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 109960357789828) (lf 3342697) (lf 9002956954059747770404) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 79170071887888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 981886979388588090) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676543674628493180980) (lf 134153237332072) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10805715085) (lf 10939269144) (lf 9002902918560800620594) (lf 10805715085)) (node (lf 16845856923) (lf 117653515894808) (lf 16845856923) (lf 16845856923)) (node (lf 138003542139083) (lf 8855419052257054507084) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558109) (lf 8707754990291166740488) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3959660571) (lf 95668451049518) (lf 1098997064119681112) (lf 3959660571)) (node (lf 40136939708425) (lf 981870486714056732) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 1004418175020449804) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 891789699013197836) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3260743) (lf 891802890870767652) (lf 1597587)) (node (lf 1026919682161262724) (lf 1080976073842098252) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7449731147) (lf 95663149285422) (lf 7449731147) (lf 7449731147)) (node (lf 1135037413930598604) (lf 882810542271004722) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476885643) (lf 3506553) (lf 93465468026918) (lf 11476885643)) (node (lf 29140480991253) (lf 810727103401459728) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713788998) (lf 117653516173376) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147507) (lf 666607514191822856) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 136352529055768) (lf 7969939303522319876164) (lf 14161240211)) (node (lf 1564859) (lf 117653516058648) (lf 1564859) (lf 1564859)) (node (lf 6241869853) (lf 1117010363385823316) (lf 6241869853) (lf 6241869853)) (node (lf 139104664527069) (lf 6051198665889813790732) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129237020685) (lf 900827140072210486) (lf 51129237020685) (lf 51129237020685)) (node (lf 57730333745161) (lf 981870486714171420) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 1004410478975811604) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 8707854071681992327180) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 9002776810074652622884) (lf 13221568645)) (node (lf 58827831877675) (lf 136352529055822) (lf 58827831877675) (lf 58827831877675)) (node (lf 925773) (lf 918833285667848244) (lf 925773) (lf 925773)) (node (lf 16175194349) (lf 122608700686404) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321394720907) (lf 107212047581200) (lf 1098993765584617510) (lf 86321394720907)) (node (lf 1482917) (lf 918813494055895056) (lf 1482917) (lf 1482917)) (node (lf 5973401685) (lf 8043699260418551283784) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 7453223270889304653832) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840616371454885892) (lf 89620667334684) (lf 8707773038774536716358) (lf 83418980840616371454885892)) (node (lf 97926090784102505085681668) (lf 1135019264605519896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68725718491165) (lf 122609640030271) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056439) (lf 7748371178268217606156) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 918841538850160698) (lf 270363) (lf 270363)) (node (lf 99739700883462732043010058) (lf 100059853537324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6912794663) (lf 882810541331480612) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 9002749779680795328532) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 7453376408669798318116) (lf 10134560903)) (node (lf 1351139264859291684) (lf 981902377450422358) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 133605361377491) (lf 7896107283534492270646) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 1098989367538040895) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 1080971122617221136) (lf 891806191687614506) (lf 5301723143)) (node (lf 1107989974220161174) (lf 8855401004873196158992) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16644776150) (lf 8855419050058031251528) (lf 16644776150) (lf 16644776150)) (node (lf 8389615675) (lf 7231889363602151653384) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 112163272884268) (lf 9002983996548232970314) (lf 14429642899)) (node (lf 98531217821735768226848834) (lf 1080983764853276696) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1056861) (lf 122604674154504) (lf 1056861) (lf 1056861)) (node (lf 8658034801) (lf 7305676342096147333132) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564815) (lf 13086867520) (lf 1564815) (lf 1564815)) (node (lf 59928551710789) (lf 1080973869248479276) (lf 59928551710789) (lf 59928551710789)) (node (lf 7181262891) (lf 1098983323445657636) (lf 7181262891) (lf 7181262891)) (node (lf 3440943) (lf 7305793440084505690132) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 8117540251321749930004) (lf 1138821)) (node (lf 1351843) (lf 1080973872671359048) (lf 1351843) (lf 1351843)) (node (lf 130305886871693) (lf 1117010363385823276) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 129757338239014) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1812045835) (lf 3342701) (lf 9002983975657512042532) (lf 1812045835)) (node (lf 100617462112403) (lf 1134986279256260624) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076821) (lf 918844280247222336) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104664576181) (lf 6051162634893771505672) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1812111379) (lf 112161125400600) (lf 7748524331441874059332) (lf 1812111379)) (node (lf 16980074653) (lf 837768490630152216) (lf 16980074653) (lf 16980074653)) (node (lf 120410684874907) (lf 119852807913550) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227553884) (lf 8117513223126915891208) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537361547) (lf 1135002774548742190) (lf 1099008059235991656) (lf 10537361547)) (node (lf 57730333745223) (lf 900805692616146972) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 105012756545548) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 7969903243938975268876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 90166933110820) (lf 1409359877)) (node (lf 6912663591) (lf 5637783587) (lf 6912663591) (lf 6912663591)) (node (lf 12322920480632667160590) (lf 95663149400110) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584210991) (lf 1004418177570586674) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3375485) (lf 909834881834975270) (lf 1155085)) (node (lf 1387137825643986964) (lf 837748701165731856) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441748167) (lf 117653516222528) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896951) (lf 7305577260705321746440) (lf 7986896951) (lf 7986896951))) (node (node (lf 15944596496403) (lf 783715955829489692) (lf 9002956971651933814852) (lf 15944596496403)) (node (lf 1441222253865320480) (lf 109956800512024) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 68725718605901) (lf 1135026961187029076) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345131228) (lf 7453151215494289850380) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86322065875085) (lf 107214598209590) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502109321) (lf 981870486714220572) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 1004421474092253204) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 9003074034455920082956) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 7748434241857140441124) (lf 11074183301)) (node (lf 129205167055019) (lf 117658683621460) (lf 129205167055019) (lf 129205167055019)) (node (lf 925713) (lf 981883680853704756) (lf 925713) (lf 925713)) (node (lf 7852679251) (lf 1004413780866187334) (lf 7852679251) (lf 7852679251))) (node (node (lf 112709673787525) (lf 107212047908880) (lf 120953259130918) (lf 112709673787525)) (node (lf 16443154597) (lf 9298077826646756917264) (lf 16443154597) (lf 16443154597)) (node (lf 8120901719) (lf 109956800561224) (lf 8120901719) (lf 8120901719)) (node (lf 13872528070710259515480) (lf 738665112659066888) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 810733704834072708) (lf 981891931620196380) (lf 8117540278809540624454) (lf 810733704834072708)) (node (lf 125907840344261) (lf 131948912164888) (lf 125907840344261) (lf 125907840344261)) (node (lf 139103053766813) (lf 1004392885984198664) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 8707601870102859120652) (lf 2023663) (lf 2023663))) (node (node (lf 10551816850932691550222) (lf 107214866645050) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 120410282221707) (lf 109955995140140) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584161895) (lf 1004413778584485924) (lf 7584161895) (lf 7584161895)) (node (lf 3309861) (lf 990873288056291348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 891795199122014343) (lf 3514795) (lf 891802893152731172) (lf 891795199122014343)) (node (lf 11142328850567594852366) (lf 1135024766928781398) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 1135007169977630774) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 122609640210514) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 1135014318145765392) (lf 9002920928561263624234) (lf 11745239183)) (node (lf 16644489396) (lf 85766202163224) (lf 16644489396) (lf 16644489396)) (node (lf 1794139) (lf 963882476215320652) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 765686710423339016) (lf 16980599019) (lf 16980599019))) (node (node (lf 963870385950048390) (lf 13086916652) (lf 9003074068540780544074) (lf 963870385950048390)) (node (lf 118210990497927) (lf 1135043453861691416) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 1004384090159480844) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 7453286323483111211020) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830105) (lf 117660831105088) (lf 2214830105) (lf 2214830105)) (node (lf 59928551710733) (lf 963882476215304236) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 105015306240038) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 882786897804951572) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 990873288862040084) (lf 1138823)) (node (lf 3557138469) (lf 1135017068199903304) (lf 3557138469) (lf 3557138469)) (node (lf 130306960629901) (lf 810743596075876398) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 1004418177033715754) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5033287691) (lf 3539313) (lf 1062939679261524004) (lf 5033287691)) (node (lf 133603213631667) (lf 8043483056850111528976) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 1080973869248479296) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461493) (lf 7231754255613330292744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570453523) (lf 13086916632) (lf 8707755023276515573828) (lf 5570453523)) (node (lf 138550948823196) (lf 981883680853491736) (lf 138550948823196) (lf 138550948823196)) (node (lf 8191345281055680184474) (lf 1080981565829988430) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 8117540244724680163336) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698111123) (lf 900827139937992756) (lf 14698111123) (lf 14698111123)) (node (lf 7047028805) (lf 9298059818845317169180) (lf 7047028805) (lf 7047028805)) (node (lf 8929278100447367282850) (lf 1098983321835044876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 9002920912068589207564) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 7231889378995314442276) (lf 2483134469)) (node (lf 7046750217) (lf 117658683621454) (lf 7046750217) (lf 7046750217)) (node (lf 5302231057) (lf 819754093865517108) (lf 5302231057) (lf 5302231057)) (node (lf 16175194343) (lf 1062972119552196658) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217707533) (lf 3359103) (lf 107759119400998) (lf 42334217707533)) (node (lf 12148170901) (lf 79170474868752) (lf 12148170901) (lf 12148170901)) (node (lf 135804250415255) (lf 1080981565829988416) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 666607518621007880) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004497941) (lf 837759151358033948) (lf 9002983993249698086980) (lf 29139004497941)) (node (lf 614467) (lf 1117002666804314136) (lf 614467) (lf 614467)) (node (lf 8389369941) (lf 9150566962934502342742) (lf 8389369941) (lf 8389369941)) (node (lf 1007735) (lf 666609717644263436) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 1080971125167358006) (lf 88521223348365) (lf 88521223348365)) (node (lf 972888033719779464) (lf 8855419025868775440412) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443547813) (lf 1098983322371915796) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 7231862348601457147924) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3359067) (lf 7305793448880598712356) (lf 1105927)) (node (lf 1053937981793255562) (lf 131948912214051) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63227757764691) (lf 1080962874132299828) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255332403) (lf 122608834904134) (lf 8255332403) (lf 8255332403))) (node (node (lf 7526974222789667537028) (lf 918813493921603600) (lf 1099008059235991590) (lf 7526974222789667537028)) (node (lf 134702322458773) (lf 1080943082922950672) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901717) (lf 1117002666804363336) (lf 8120901717) (lf 8120901717)) (node (lf 16712130805) (lf 882780298319020040) (lf 16712130805) (lf 16712130805))) (node (node (lf 810733704834072708) (lf 1134996726765027356) (lf 9003002008747719229510) (lf 810733704834072708)) (node (lf 1026932878649893058) (lf 119852807913496) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 138553297944732) (lf 1004400582565707784) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958079) (lf 891789696731234316) (lf 1958079) (lf 1958079))) (node (node (lf 1564833) (lf 1116999922454822970) (lf 1564833) (lf 1564833)) (node (lf 8634058123378647646346) (lf 117653516058668) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121098345) (lf 1004421475165995044) (lf 8121098345) (lf 8121098345)) (node (lf 3162411) (lf 7453250299084138692628) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4899086345) (lf 3228003) (lf 8117477209723059650596) (lf 4899086345)) (node (lf 1071961176664260750) (lf 1135026963804553306) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076883) (lf 1135007169977679926) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867093) (lf 122610042863704) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9346855575561) (lf 13086588952) (lf 8707836073776157229098) (lf 9346855575561)) (node (lf 32439015923739) (lf 1080949679992307736) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626206978123) (lf 1135019264605536332) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 7748515291257270468616) (lf 16846315707) (lf 16846315707))) (node (node (lf 48929945329673) (lf 138549404860460) (lf 9003002015344788996178) (lf 48929945329673)) (node (lf 963880284776317062) (lf 1080949679992438812) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 876579) (lf 122604942049292) (lf 876579) (lf 876579)) (node (lf 17249018097) (lf 7453367388276404027404) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346521) (lf 131954482479168) (lf 4362346521) (lf 4362346521)) (node (lf 7315628109) (lf 1135019264605519916) (lf 7315628109) (lf 7315628109)) (node (lf 16846250155) (lf 122608834625574) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 8117459186528457113620) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 8707773011286746021908) (lf 548869)) (node (lf 10805813393) (lf 109962102161480) (lf 10805813393) (lf 10805813393)) (node (lf 59928551661581) (lf 117653516222508) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478765) (lf 118760074313766) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79174032212100) (lf 3211625) (lf 8117513238520078680100) (lf 79174032212100)) (node (lf 1966224) (lf 702640708586242064) (lf 1966224) (lf 1966224)) (node (lf 64327672045651) (lf 7527172404258653405242) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 1062972122370768988) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956873) (lf 107214597963800) (lf 9003074050948594499626) (lf 9731956873)) (node (lf 16845856947) (lf 112155286667288) (lf 16845856947) (lf 16845856947)) (node (lf 121510733439179) (lf 1135019264605585484) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 7748524298456525225992) (lf 2072701) (lf 2072701))) (node (node (lf 10330573015638421454856) (lf 900827139535339566) (lf 8707854113463434182744) (lf 10330573015638421454856)) (node (lf 4899528773) (lf 918820090991345692) (lf 4899528773) (lf 4899528773)) (node (lf 1876163) (lf 1004411577950584844) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 9002893890470824935436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3162439) (lf 765702099425345572) (lf 1335435)) (node (lf 125356406513826) (lf 981896879892283468) (lf 125356406513826) (lf 125356406513826)) (node (lf 8707854107422429315212) (lf 900815587818078254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399416036) (lf 122606955855914) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 3252619) (lf 891806189405683750) (lf 13624254603)) (node (lf 8929061900174174208146) (lf 79170072051728) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106587207) (lf 1080976068271767616) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513980596) (lf 8707493781512778776584) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013723795) (lf 131952334995480) (lf 909834883848290372) (lf 12013723795)) (node (lf 516155) (lf 112155286831128) (lf 516155) (lf 516155)) (node (lf 6241869909) (lf 1135039055815114830) (lf 6241869909) (lf 6241869909)) (node (lf 141304224653533) (lf 1062924286098735112) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1286173) (lf 878304194132918326) (lf 1286173) (lf 1286173)) (node (lf 7047159881) (lf 9298077833243826683932) (lf 7047159881) (lf 7047159881)) (node (lf 7047258149) (lf 122605478920212) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 972854492306014220) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 8117333094534983532580) (lf 9463472261)) (node (lf 32438747504683) (lf 131952334995534) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583948817) (lf 900818886755680308) (lf 7583948817) (lf 7583948817)) (node (lf 7584211049) (lf 1004421477313478724) (lf 7584211049) (lf 7584211049))) (node (node (lf 81000834017453136398098442) (lf 3539327) (lf 111057654333478) (lf 81000834017453136398098442)) (node (lf 99517816152213) (lf 8043681215233716191248) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 918844280381472840) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 6567779555349635563528) (lf 16577781975) (lf 16577781975))) (node (node (lf 83417800140907063963435012) (lf 900827138327379996) (lf 1098986069003403332) (lf 83417800140907063963435012)) (node (lf 1728707) (lf 981896874993221656) (lf 1728707) (lf 1728707)) (node (lf 68725718556749) (lf 122606552866852) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105583) (lf 7231862344203410636812) (lf 2105583) (lf 2105583))) (node (node (lf 14832345237) (lf 900822190994817082) (lf 14832345237) (lf 14832345237)) (node (lf 50032947060747) (lf 95661806960684) (lf 50032947060747) (lf 50032947060747)) (node (lf 7986815079) (lf 1004396186398179364) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 8117306064141126238228) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3244381) (lf 882795693897973796) (lf 4764917767)) (node (lf 59926403964941) (lf 136352529055828) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222141603906) (lf 100061195796534) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 1004423676739420234) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 981874338628845584) (lf 8117450191423830261802) (lf 1171471)) (node (lf 12282388631) (lf 1080943082922999824) (lf 12282388631) (lf 12282388631)) (node (lf 66526426767385) (lf 1117002666804412488) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153058410315284696) (lf 990866690986524680) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5838659603) (lf 109962102112300) (lf 9002956974950468698186) (lf 5838659603)) (node (lf 1630279) (lf 1080981565829988376) (lf 1630279) (lf 1630279)) (node (lf 1827031) (lf 1004421473286946824) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 1062926485121449996) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 112161125400640) (lf 1826971) (lf 1826971)) (node (lf 7315497035) (lf 918844280247222316) (lf 7315497035) (lf 7315497035)) (node (lf 7315742763) (lf 1062939679261188132) (lf 7315742763) (lf 7315742763)) (node (lf 3457325) (lf 7305712375291212873748) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 945837292588253204) (lf 286739)) (node (lf 319523) (lf 963880282359513160) (lf 319523) (lf 319523)) (node (lf 112713566560397) (lf 138546787287084) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 12818645030) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 109960827576454) (lf 3178861) (lf 8117540260117842952228) (lf 109960827576454)) (node (lf 92487031319405306755432466) (lf 79170474541072) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158293) (lf 981886979388637242) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187076642734132) (lf 134155384815720) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10805715081) (lf 13086752792) (lf 8707809056576439468082) (lf 10805715081)) (node (lf 9224227823600260169882) (lf 119852807585816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 9298140910026889052236) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366109) (lf 9002902895471056437256) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 107214061338670) (lf 9003074076237361938520) (lf 6107144219)) (node (lf 5973286983) (lf 1080949679992602652) (lf 5973286983) (lf 5973286983)) (node (lf 1892547) (lf 972882532268441612) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 8707754992490189996044) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 909817289648685092) (lf 7158066364012550996100)) (node (lf 3691372583) (lf 1117004870861127756) (lf 3691372583) (lf 3691372583)) (node (lf 7449731143) (lf 963865983540789294) (lf 7449731143) (lf 7449731143)) (node (lf 1135039063399366860) (lf 1004410480989077554) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13624369291) (lf 3539321) (lf 1062942977795899430) (lf 13624369291)) (node (lf 64324987412517) (lf 8043591143241168617488) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617969311018801217558) (lf 119852807864384) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8121147495) (lf 6272559592575707807752) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161436819) (lf 138549404860440) (lf 8117513256112264724548) (lf 14161436819)) (node (lf 1564855) (lf 131948912050200) (lf 1564855) (lf 1564855)) (node (lf 51133398294605) (lf 1135024762163740756) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980549869) (lf 6272559594774731063308) (lf 16980549869) (lf 16980549869))) (node (node (lf 85837127537679366701088780) (lf 100066497511478) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 119310502125765) (lf 1080949679992717340) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564549) (lf 1004411578487455764) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 9003001976861882023948) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 7231925407792333471780) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 138549404860494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 630801) (lf 8043699249423435006004) (lf 630801) (lf 630801)) (node (lf 17248952557) (lf 1062972120760156228) (lf 17248952557) (lf 17248952557))) (node (node (lf 112709673787531) (lf 878287698908119056) (lf 990910671452045350) (lf 112709673787531)) (node (lf 1482901) (lf 918813494458548240) (lf 1482901) (lf 1482901)) (node (lf 66526426882133) (lf 8855355999663247949896) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440393833) (lf 7748371176069194350600) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 83418980840616371656237060) (lf 107212853379100) (lf 9002920943954426413126) (lf 83418980840616371656237060)) (node (lf 97926681079912863791333380) (lf 5637783576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 105181121517887267174711324) (lf 14966128703) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056431) (lf 7969732107153134878732) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 102265520767034) (lf 270359) (lf 270359)) (node (lf 99740291179273090748661770) (lf 100061195714604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 1004410480049553444) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 765693303332323348) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 7748524313849688014884) (lf 13355786375)) (node (lf 1351139264859291660) (lf 1080981571400237142) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 120410953375891) (lf 918834385179476022) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 1099000918181838922) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 1116982327450206224) (lf 8707755008982864412714) (lf 5301985295)) (node (lf 16711606453) (lf 9298122862643030704144) (lf 16711606453) (lf 16711606453)) (node (lf 136354006221000) (lf 9150666034429723279432) (lf 136354006221000) (lf 136354006221000)) (node (lf 8255266907) (lf 7305676339897124077576) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159239) (lf 10939383852) (lf 8707854105766852788298) (lf 12282159239)) (node (lf 98531217785703672605851654) (lf 1135026961187029016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 761889) (lf 1062972116733624328) (lf 761889) (lf 761889)) (node (lf 1056889) (lf 7969759128750899150860) (lf 1056889) (lf 1056889))) (node (node (lf 1826959) (lf 10939433024) (lf 1826959) (lf 1826959)) (node (lf 42336231399437) (lf 1135017065582231596) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 1099000915631702052) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 7748515297854340235284) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 972858890352525332) (lf 1204357)) (node (lf 1400995) (lf 1080973874818842696) (lf 1400995) (lf 1400995)) (node (lf 130306960629957) (lf 1080983764853276716) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824868412175078228012) (lf 134153237332006) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2885787659) (lf 3285391) (lf 990882084955062308) (lf 2885787659)) (node (lf 133602945179827) (lf 702640709660016656) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610181) (lf 109956397858880) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028069) (lf 630578717172793352) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 112163272884248) (lf 7969885260326791331908) (lf 3422724115)) (node (lf 16980025501) (lf 98960341893144) (lf 16980025501) (lf 16980025501)) (node (lf 138003407855771) (lf 131948912214094) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025498824900700) (lf 945830695518486536) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12550643867) (lf 1135014320159031342) (lf 12550643867) (lf 12550643867)) (node (lf 48933166964745) (lf 900805693018800156) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925283) (lf 122604942589964) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 8117477196528920117260) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 1062939679260983332) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 10939433038) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302231113) (lf 981880382318870574) (lf 5302231113) (lf 5302231113)) (node (lf 7449960527) (lf 1004421476105519154) (lf 7449960527) (lf 7449960527))) (node (node (lf 24740957888523) (lf 3391869) (lf 945863679390810150) (lf 24740957888523)) (node (lf 1387172460461588500) (lf 900799095143661584) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 119311441748119) (lf 119852807913536) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 7453151213295266594824) (lf 7986798647) (lf 7986798647))) (node (node (lf 46730922074131) (lf 878297595318222876) (lf 8117540277710028996676) (lf 46730922074131)) (node (lf 1441222253865320480) (lf 963880277192015896) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 51133398229021) (lf 1117024657037197396) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056891) (lf 7748299120674179547148) (lf 1056891) (lf 1056891))) (node (node (lf 10537361549) (lf 963870386754863158) (lf 10537361549) (lf 10537361549)) (node (lf 118760746303684) (lf 1080949679992766492) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906676933) (lf 1004423673115541524) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 738671705299648532) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 7969795170742057713700) (lf 13221666949)) (node (lf 129204361715851) (lf 117660831105108) (lf 129204361715851) (lf 129204361715851)) (node (lf 12396716463577138528272) (lf 1080962874132250676) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7852679219) (lf 1004418178912763974) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479126669) (lf 900827137522073616) (lf 1098999263142838310) (lf 112710479126669)) (node (lf 16443154581) (lf 79170474983440) (lf 16443154581) (lf 16443154581)) (node (lf 5973401625) (lf 963880277192065096) (lf 5973401625) (lf 5973401625)) (node (lf 13872496543863466164312) (lf 8707601867903835865096) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85771907383428) (lf 1080953531236483100) (lf 972886378143219782) (lf 85771907383428)) (node (lf 112713432342661) (lf 136347495546904) (lf 112713432342661) (lf 112713432342661)) (node (lf 139103053652125) (lf 105012487569416) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023647) (lf 9002749775282748817420) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 963872585778118714) (lf 1319067) (lf 1319067)) (node (lf 1053962173263995074) (lf 112155286831148) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8121032807) (lf 945860936114782244) (lf 8121032807) (lf 8121032807)) (node (lf 3326245) (lf 81370840088596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3539297) (lf 8707755005684329529380) (lf 1122313)) (node (lf 11142328850567594819598) (lf 1080983768276009050) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 963870381587464246) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867123) (lf 1062972121699680338) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222795) (lf 89620666875928) (lf 945849387216158762) (lf 11745222795)) (node (lf 2031798) (lf 900805692213133336) (lf 2031798) (lf 2031798)) (node (lf 51133398278219) (lf 981896874993238092) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 8707628889501600137224) (lf 16980599003) (lf 16980599003))) (node (node (lf 13745439023113) (lf 117658683621420) (lf 8117540285406610391122) (lf 13745439023113)) (node (lf 127007083520135) (lf 85766202294300) (lf 127007083520135) (lf 127007083520135)) (node (lf 876647) (lf 860277698176778252) (lf 876647) (lf 876647)) (node (lf 1056833) (lf 801717706465624076) (lf 1056833) (lf 1056833))) (node (node (lf 2214830097) (lf 119857706909760) (lf 2214830097) (lf 2214830097)) (node (lf 6241755205) (lf 981896874993221676) (lf 6241755205) (lf 6241755205)) (node (lf 16040943819) (lf 122607492284454) (lf 16040943819) (lf 16040943819)) (node (lf 3326259) (lf 8707745989688981749780) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 8707854076080038838292) (lf 1204359)) (node (lf 3020201989) (lf 112161125417036) (lf 3020201989) (lf 3020201989)) (node (lf 1062970472097464516) (lf 819750793988456494) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091621) (lf 1004421475568648234) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033517067) (lf 3178869) (lf 1098968476817358884) (lf 5033517067)) (node (lf 133603213598867) (lf 9150287701274697891856) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 112155421147200) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 7305541231908302716936) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659219) (lf 117658683621400) (lf 9002902928456405270596) (lf 10134659219)) (node (lf 16912957596) (lf 100059853537304) (lf 16912957596) (lf 16912957596)) (node (lf 9224371956933029675162) (lf 1117010363385823310) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599021) (lf 972852293282758664) (lf 16980599021) (lf 16980599021))) (node (node (lf 12550627467) (lf 98966985883700) (lf 12550627467) (lf 12550627467)) (node (lf 4899512329) (lf 918820091125661724) (lf 4899512329) (lf 4899512329)) (node (lf 1876069) (lf 1099000914021089292) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 8117513225325939146764) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 7305676355290286866468) (lf 4630618117)) (node (lf 7046733833) (lf 117660831105102) (lf 7046733833) (lf 7046733833)) (node (lf 647241) (lf 900818886352961588) (lf 647241) (lf 647241)) (node (lf 16175194287) (lf 1099000916571226162) (lf 16175194287) (lf 16175194287))) (node (node (lf 42334217805837) (lf 3383707) (lf 1062957271447273510) (lf 42334217805837)) (node (lf 16443154611) (lf 1134986279256588304) (lf 16443154611) (lf 16443154611)) (node (lf 118211661586583) (lf 1080983764853276736) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 8707529810309797806088) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190542357) (lf 878304192388087836) (lf 990899677141106756) (lf 46731190542357)) (node (lf 680003) (lf 1135017065582231576) (lf 680003) (lf 680003)) (node (lf 6241820701) (lf 9150666042126304673878) (lf 6241820701) (lf 6241820701)) (node (lf 974959) (lf 8707529812508821061644) (lf 974959) (lf 974959))) (node (node (lf 10805813389) (lf 1135007172595253302) (lf 10805813389) (lf 10805813389)) (node (lf 118760746303624) (lf 9150566931048665137180) (lf 118760746303624) (lf 118760746303624)) (node (lf 15369543845) (lf 1099000914557960212) (lf 15369543845) (lf 15369543845)) (node (lf 3440925) (lf 7305649324896429572116) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 7453367401470543560740) (lf 2617319431)) (node (lf 1053944578863022218) (lf 131952334995540) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026200147) (lf 837769590544482358) (lf 63228026200147) (lf 63228026200147)) (node (lf 7718199347) (lf 1062972120894373958) (lf 7718199347) (lf 7718199347))) (node (node (lf 918813498284261508) (lf 89619861979152) (lf 801734199140040746) (lf 918813498284261508)) (node (lf 1499191) (lf 1116971880478785552) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 1135017065582280776) (lf 5973385241) (lf 5973385241)) (node (lf 16712130777) (lf 891787497707978760) (lf 16712130777) (lf 16712130777))) (node (node (lf 98966516703364) (lf 1135014318951071772) (lf 1062958370959196230) (lf 98966516703364)) (node (lf 918844288368394372) (lf 131948912214040) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1135028616763637916) (lf 882810539452432392) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1827007) (lf 909804095509151756) (lf 1827007) (lf 1827007))) (node (node (lf 1826977) (lf 1135009371618508858) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 119852807749676) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121032777) (lf 990896932388569124) (lf 8121032777) (lf 8121032777)) (node (lf 3309867) (lf 8117333085738890510356) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899151881) (lf 3260771) (lf 909817291662245924) (lf 4899151881)) (node (lf 16174669969) (lf 1135026965952036954) (lf 16174669969) (lf 16174669969)) (node (lf 48933972369477) (lf 918836583665762362) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867061) (lf 1062972122102333528) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140973577) (lf 95668450738200) (lf 990885383489945642) (lf 1140973577)) (node (lf 11585104751532957909018) (lf 1134992876326060056) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51133398212635) (lf 963882476215369804) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 7969876220142187741192) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330320810210796666888) (lf 810743601377476654) (lf 1062964968028962898) (lf 10330320810210796666888)) (node (lf 1035937878814244998) (lf 783712102706954268) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 106994141370981130044981282) (lf 860280996711710732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304157634800) (lf 7969876222341210996748) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 270361) (lf 136352529055808) (lf 270361) (lf 270361)) (node (lf 6241755149) (lf 5637783596) (lf 6241755149) (lf 6241755149)) (node (lf 15772246187) (lf 111063492804646) (lf 15772246187) (lf 15772246187)) (node (lf 3473719) (lf 9002902902068126203924) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p34486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148e2b285228a3f159428f451d8aca1472290c5650a414aee2dc920ca4db0d1c936525d842e497216ec5bd05b908ae10a822aa397159c8e552b980ae46aa95bc1c702b14ad60c192b390e21ed645587b48f8f1f1c0ea52b180860d42957d24106a11f6e45587daa55b200442dc87510b51ff645587fca37f46fc14652ab8d164aa61a888231145430608b927c9fa73f4c86052a78f5a228a443c5b7110d4a9630c861f0b39057e0d0815e81f303e407b802e86a30ce41a852a38036161c11452a18eee15ca94fc77709be14fc09f9287242a4a6a896d28b0ca142de85b84810936125c7f750b7a16e123c2458ff0a16f402c251912c88ef0d1c23b4fd3a53e3f4c25190b6a53f123c2458fd0a53b14fc907529b83f206340d8512f891e44ba94cc4a3091e44c294bc1a101e207c2949c76f2522116c42e885f117e22e44368857252648e294ac18d2522116c42e885f117e22e43dd885703624a4e0e784b08f871dbc26e853f250e07ec43b81b110321f0a907c205241d4a460c886f1251f116c2815269a4d241847de848920c90d8e0268362a51b44e480b849f23094a2e31e863b0b394a2643888a9915622a2943c1fb0a7e15ca65eccb9197a116c65f52858092021a792c5bf1e494a0e7fc913d090644d2940d021228612348be527f8e8a1d3439a527d8672010c0a5924106a111de3388476a19b159c3638373098d43067ed90cd091a430223bc12f08ed2ba65b0807b15d1483e3bb8573241e0cda8e8c05323a149ee2f380970afe093c44187e190161f821b2c40b06c949e602c8364a4ef049423c52758036008c0435273803e021a938c483091a37741da8dcea4df159c276526d8aca159c239428d84260a32935c347024a11da934d2691f8612147e35269893e12348435267868e11da932c5b904511e5e4358796a4c7012404652619f2210ac7ce525fa23e10ac895525d8bfe02c412f4237841e017c11b525b8c8619042ce434d86720d32128c211012e09427cbcf9722720e6488b47dd84ce1f727cbc3a5071a455a1f8cf9707e23e041f68fac87e33e5c1f883eb1f0949661d285a506a10fc61f88f979f363e5c2018f7ca4af0ffc1fd83e9224949568dc879aa4a701540aa5251865a198c333830ea49f0fcc1f79140a49b00fc925422d842a08b2925c5ab06a51f7620385ab0bce0ce41088097007e09443ee8352904721ac411422b8b7e016411552498b7a1a82923c11900820acc24791cd238f471c0a547ad90d61eb2112c051044908b6028822ca48b1cc43515243867210140d691d5240e490641287af90161eba792c05904513c5678a84a109123c6a78acf15091e3c9291fc58b0b1a1c1291ec5830b0a1c120a2c145036148ee3a9874f0e9a0bb40f4827ca47313742b952298ed2465a19ac76b06690b7610a82dd245148de19c83f90b560d3a8f7c09723dd48d62d685e70422025c8f1824f246746e43e7523181ca1de43b0522f8686159c1c1522d813e093a3f8c8b10fe148ae10a82d3245301541155227825e11ea171c32905c51e5601c834f01021e5440e5225899a135c5a15197864a465a911c039069d48861a180710705487e26684d716c5487605383d8a437159c317802f032607c290cc80d0fd322fc3f4521783ba07b4088521590de1ef645c87bc81cb1bd4379859c81c3038400a80e4a427029c1ed5211814e0f72907c81510e721d4439520d80a208a2905c329232d0bfe378819105fd1c0619687010c761d82904c565065a1c0c3b051e78afe479c30b52078562128c08b814ca40b173403483708f2b22cc3ca52038216021a8ffc12323fd48063838560a3ff013c8fec1c302a947ee37c8760a3f3072407151f78ef61cd28fac8910fa147ce42a88bf0f6147c638784090c2d47be0198401020203128f6c783103547ae2f3826723ad47a62bf91e7911e22c443c51e58e1e128434651e3841a00f41348222a3c3179c1338614a3bf0c240f851dd869e185c8edc81f1123229c4484109837e042406d51d98b12160c12e47dda3b21f72419c83323b322c440d51d78c9218528eac5af0086128c1a951d38b3216148e8c41906c9473e2478119029947362d882b30445472e3658173098947260fd81d50ae61f1445f886ca38f1f4c3d5c8970f554716329859c915b1edc43a88ac82bf1bdc28f415982be005c0ac4091814a036a047c0910026023a003c3e7000d47061a291c0a38717941f88616a38317fc05883da8243048408f81f0a37f1fc4458889e86bf0d041af51b380e600ba003c007000646ca417c86b105d46f64588832904f0d041b247838f06209a8d5c341235546ee2f385e5208146e645887dca36f0b3c17c484f905220d23c6c78d109d00060038001236b17241b74887882e0d923c3c787110d1fce3c687f290531e1c41451b38bca0f3a8d8c21505a608928d7c837114e21328d6c34106c51f6645987d8a35716ec1b2483b842a08923c8c791107546a61678fbc8453085411451a3a3463d4a8d3c21504594696092815ca34716fc7c1462f82da05c4017462b8c5e160c31551a182de05ac017519f8dee066428f48b5900622fc45a4337864a0cda354c0b902051a8e35485850d45467626f84dd099a2da28cdcb4b09ae342a8ccd199233600cc01b8f2ca3374664755803d1d25466601a803b00823a528cbc2050669) (ReplayFast.packedGroup 6 0x4a40f84b7596ea13545b5538b8a82150c2948bc0a713138c26f8ce6a70f138426e8b34a70b15042a1853b17754e0e3b992b2a70317749464adf889e10e456f537f8ed61bac29a930aa6fb0cb40cb81f0a6f706641e98520a6f314f426f920ea6ef33bc21f8d24a6eb1dcc30686eb0a561c52982c1690d724c144085373848e4bc2163c2c726354dc60ba81f0a6df015c0ad536d840a091c378819106664dae1808805101d4da605293678bea097213ad21904e91f8e37892ee8e77091c13787e30fce1fa440982750e760cda9b2c439089e11245614145831e14cc0a25363808e036a9b0c58504594d7e2fe825ea6bb1bac38a47b3900a1eca9abc53d03fe4d5a9adc12305414d660b984c6a6af137c9aac573252a1c4a9a9c347068a14729a8c3d5034214823e2c7b50f894d3e02780daa69b1e1c43d534ba62e0f423cec8290f394d263d288248fbf1e3c3ef53478f0e20729a2c4df25414d0e0298886a68304840ad533f809201ac017533d80d6021a99dd2950ae54ce6026835ea66f1ed44088336a56707ec26f813f25664a1a99ac6230ca14cce024815aa66316f411351d99076089c00a91d8a65f04fc0d7532d90be21ba995c80b0a094ca619b81b30f822052993d2ff06a10656069921a8327064c0ca802ea64b058c0c353238cca49aa959d2b303114c8630b87a511294c7e36187608cd719ac3b0531d8c7209d298dc055234d4c6632b8878a62f1e443e553158eaa09f2989c18d0dda0c02988c5f504b54c3e2dd91aca61b1dac985c3370e2a4c26450880ea60f091c180488191024c1642c84b2a6071e1c3ce530180a60d7a97fc7d710494bf619b87b7030d4bee3818522a5f31ae497bc16909650a7e37e819b053e0c3a97ac13f0d7247c2979c7bd0f8d4bc60c886f106013dbe7b7826921f94bbe0c88504a5db16dc1ae52d5a5aa0cda975c165030d4ba63998650a5cf16e411352e583321482971c1e302214b860c785390dd614128fac5ad04d2478c8fa8616a5bf068c3818520a5bb04fc0d847b98f72219296dc1f925b31dd419b52d78c7e194296ac7a710294b4e1028777066e203c3f2826b080209b2968d21503654b3e0c681b2a59b029c07152cb8dee148244ec81711394b263c0881a8f6f1edc40a528f831e1bac94752c78c7209da962c78d10414b0e3758502917b228445e52978ae61c5494ac8a110dd482e0b2920aa527035c0e5528390461f2a93dc7e10f99496643f886c80d701ac03681f0a49f1e3c3e5524d83aa220a925c01d010d491e2d792aaa487012c41d52398ed215142b952359d56123c76c522d825e488e33882a6a4171ed40c352078e2616a438a51f18a664a528f7c21124f5477619c91dca3cb1ac4949479586721e528e6d0b7250546d63b79238918f16a48f248c58b5247c2354c1f70d51230e2b2929691830fd492748bf880e493245cc03924b10d961a28364866b0c9419a48b7841a491a459c339249522c6134923491570ce491148a78086490a44dc5ed245921d613391ee90d70cec8da48638082473240cc77724150426023810886e3010c9034275865609d2127c211049d0db619d836c86530cec1b842e586520b9213bc32b04ed0f3e19e83ce84470834111429184260a42147c213051d0cce1928332869f0ce41a7434b86720d2a1a9c33906a511a619f846886df0cec1b74467867e119a3e4c8190f91205e40c88169013206440447b990321ee20eac87503a91f0643a87c0907f21d441f480b90ea218a3d3c8750f4d1ede43a87b68023202c00847d790161f5a3d2c80b0f491e6640587988fef202c3fb478f90d61e3a423c86b108d1e8e43587a290a321ac4284899913622623f7c89b0fdd1f9e44d87e68ff322ac3fc485991562162450c8b9116d217e45c885e900b22e440247e591721f9243fc8bf10fd1e4e45f879290bb22fc42e4855917e2152401c8bf10051fee45f87fa912f225c4504869912e21a2433c8a710cd21164538844906f229c41b479f914e1e7a421c8b3108521e645888788f0322c43c0484b9162212a3a0c8c70e8122f64608740910723143a0488191861d0243fc8bd0e8115fe43f857e90fb21f42bf487b90f615fa43cc8790afd1f36441857e8f9722042bf41d58f9607523e4c7cd03a91f163e481d48f271f140ea40118f2600423c7c78f00211e2e3c580108f131e2400847858f0a00423c0c78100214b0602b882686030c9c18043cd867a0f321e8c33d07a111ae19f846a910f0d04443415f8aca057a950c20525410d8e1a08362a3a30d048e85279868249e293bc34724ed089610a8224a57f1ddc8cb521d868a4872913c671244d48461a29210a3ab0ce48ea51e38b5a478a17fc32705fd484e1a29212a40b0cec90251d380a6474a8cfc555233d4af602a91b084fb0cc413e4227842a089a12cc21704b1097610b825c84b7085c12d436186820d8228dc5650a350d761a0835c87bf0d141ef43d9868a0f621ebc34507ad0bb619782ec88e70d1c239430f865a0c3a12fc21704bd0a8610c82a0854b0864152447b868e11ea23ac34708e90e061a183808993159c26444c78ace131a262c56709890aa610c82a88547086415142a784320a9a130c21704c10e0e1a1838286ff0d0c1bf437b86860dea1bec34306f90f6e1a283da87bb0d141ee4479868e11e2261c5670985)) (q (ReplayFast.packedGroup 6 0x195c08b87cf0faa1f4c3f887ad1046225c146828f06e2052c1a883530d1a1a2c17082fd03ea139c2a6876503661b6445487be9ad70cb4197833118c230841238bce991f047432f846a981337e444148af8b6a1a9a452c5f30c591fde6ab8331047635ac14047cd902e22ba3ddc28f0fee1f32191c771066d026e3af8dcd1b924ee46bb8c09065a0aac16782d11b4237b408b80430cae0c8c45187ad029a069c04d831e864716bc021832d0d1a1c1c18f81a7039205346ef87ab10420fdc1a9409b9bda195c2d78043022e0aac19c8d771aae0c8c383868d27c2227c45188a51b8a1fc43d68823051a0a3c0a6814b06a6058c17e81f500c61e4c3dd83f70365018e107809b00c60042604cc8f1bae302416782d11b42128c6f64c8f891a11fc2458da11bb637b416793d098130cb46048ddf03920c62604c49f1b42013c0e191a48ebf35ec7288d770ebe30241628dec986f208c8ea4c099af64fbc7288d951aee1d7c1558dcd18124f7c6d0832d065e0aa400b8113004a375c2458655186e4f543454c378086122c45187ad104605348ea81a707c2038a604d3ef1bae122c32a82ab0672164c8cd8dc5181237a461b8e8d1b4a1a3444f884b08d613d49088dd30bda323a6d2d3ef1bae19542458593233637147468da4a35f1e043d44e8d87c2107420a8ddf1ba6027c2f684f708d646bc1e84da58e0e5052647cd57041e21e42e58de29813302461bd407186d30266048c3785863682604c59327de375c2458655055630dc451868d0e0e302261bc6551d193026196870f27e2377a3afd3ef065a0cbc19882a126b60a8c01285930cce09846e2831b1bae37346d0848d0ea60cb43af874b06620c640e4919f1bbe1cd46d28dd309ee323c61b824718113a364118e8d07c24752746c48d10a2208c23591d509ea0fb49088dd29ca30b049df4e2da54e05326cacd950b4616bc7254d959af636542d28e8d0b4a0cb4197866705460b246f14d958512373471682c91ca135ee6ca8d7aa827005c01280de81bb005c01280dc8c2b0d4c8ed86149b2b504c6ca8d6b9aae08e40858d6aa82b16142c9862ca3370cb4198919a8f731ee40c354138476355a6d2c4151b4923162f388c4a82313dc1e851c3819214e48e1484f813e17b4003c42b079d00062158007109e00026c4cd7f1c263622a07c84f079d4f5636693d4a81b1994933540b8232052aa04c6650b39501e08b81191b924fbc6eb5405905e1f2aa01c58b0c5950060098228a7ff4ffc2d385a51b994ffe72585b31bc54f7e196832f02460aa2456c8ad03054f6e2f99212a7ab0cbc17b50c1894643029e0c5930d4138b6196832f1ca24f6c716519b814a098270bc0970189384e19683310bfe02c41304e0f87ce1852705c5e710f137fe6ff938f1689381e2f683ce9c07005c4134dff894a13548cd4df58b460ac46fa482d8f1a20b26fcc0ef03a937d632b93fc9be321443ea4da58be648426abcd571b4937062db88269af70cc414044478f9e1f543e891bd0f4622441e780c5088e18526abcdf527fe385c2518df91aae16dc70993d50b0612847058df12782383c3e88891091e380c9ef8dc10b62192430a83e108020f9c6bd8dff0a0e48426abcdf527fe385c2518df91c1e126c70393df1b824f0c6ab53f580de0e029f9c09f0bda0f429e0cdf127be370402093b9055650041114df1a7be370419693c11be209941318e131af61ccc9f8c1c9063d37d69ef8dc1041a0cc49ff8e171bea218c9e08df104c60a046bd810b27e937d69ff8e171bea4f7c6e085b127e201049dc82ab0faa1f4c3d6889727e550062d38e0ea7ff0b449dc53f3829a1a3438393f2a7fb1b4c24d868aa7f716ec8e84da59b4a0b3c9dc53f98ca20a0a9fbc41b104d4fd67078d57847e355a9e0d3df1b824f849ee93c0a7e7069c196831ea7d30c5c5bb4df58cae4fa46fa53f18232045c7018df527df0cb4197812f0ce20aa29f6c04d06c14fae0298826a7d30cb419786530caa0aa40978e02a7ab179c9ea8df0a7cf4f4c06253e588360d829f1c5bd04514f86196833127994f7e16693b8a7bb0cb41989310a7b7199c15153d98b7208b29ebc09701914f5619683310bc6179413080b11bfd4f4e3cf87d0a7a30cbc37182f4a55b4ab49d153cf865a0c6a9e6c0a504b14f2e1cc85c900c20ca29e4c65f023a11a29e3c12502b54f162dd93c3876a0d8a9e0ce1304d235ea9dfc32d065e0a8c1508585002e469a9dec6570d154eee397831aa7730cbc17853b7809616f48d3539f89b24e7a9dac3270dda21fa564c8170e812b0e564845508862b0a564cac9088a336a9d9c58d06fe4ec623884c88cd719bc33553af8dda1c529d6c4071fe102ae05580a1084546ce0f8938d23654eae358816503fe060c3d88855275312cc1b383baa74f068c381851ea6ab1da49aa52d581e203cc01746a9a5aa1aa29d2c6c905d94e8e35c816905c94e862a281b2a73f059435884b0a73b4e340175377a6ee11442218cdca737114421f8baea733110c5cd539783f6063c29692d1a5a215ca9c3c1630d660b9259ed38716c2136c59e4b6996d233aa646c6ed0dd632325b4c4e316d14e560b984c895ff14ac57f539383fe061a675d39319d6139459b539389aa135c59e4b6989c2134c5b453918d621b528b7c3f111824494203916ea71f13948cd538d825a) (ReplayFast.packedGroup 6 0x48d693d856716a215945b28b45248a48d41e28d971d1639a413391c11c4d49ee2b3856516ca1d6c3a486510c06188c5b5852b165a08146ed52358ace2d442b28b651ca248d2922c56716a215945b2921d246b2d141e28e68a3f708143bb86eb0a560cd4389d3090e2547a6092847aa3af17843228626a38f0b4417c4f1d9e3a365a8d1c5670aca468a8d2c66524d9468e0928474a337159c95590058d9a13b2790c347244d3c7675e8f139af208ec6be4eeb838e157275ec5b91d6f0b341134eb180964992756c6cd24dd3a8e2dc931a9d1b16e49154e518aca384e2f983d69c1f159439985589be301bc1be47178ed21c5a6f6cbbb1bd314ac5da4ddb8ed61bac98546158bca16ac30a465d8cba1bb41474dd78a7a19f48da92890da9374e9cd939917292bfe57f8afa9b931dec8fd4dc5a71a499a6d2c1d725c536862d193fc9b3b02641f994109b3309a44314d9584c63bda223c0990bca111a6c9c42b15ad36263be8d7f8dce35ee3aa8650801711a400583289aef47a442948b788b2149445b4d6b8e661f4a61ec6f70a3522de28d84f707e634023efc4f71a011f4e2fa862c8f5b17d431443698be60f6a1adc4e516850d66029804d00b2015c1a485bb0b6e0d6c1ac83690f5a123c3ef87d31ae648d2429c40123ad1f4e3d6848f0fbe1f4c3f0c23d20711f4e3d6848f047e1f7a3e7c09907ea03123d6c7ad116d158627985610efa1d823d6c7ad1d5608ec75647ad847e08f47db46078ab206642b1457f8332148a2b0c4f30d7e13aa1cbc5e50c92383a1b4c031002e00541cb83690ac215fc11f8f2c8aff30f411f8fca878f02642f283c68ac316142c1859f067e3afc7558ec11d2609a432a857f23c61f3c3ea87d32372212c3d188970d1a1c1c3878ebb0c0e3ac464784f507ba158475b81a701320fd4064460785720a9c17d830304a23aba2bfc20d0b0a167c15582af1d620a9c17d83031d5a3abc2e585e724f609421b4c5850b06167c2c08031002e005400981191af619546bf857f1dae3a541b4885310961ebc3f0889f0c0e0aac1588ec7054e0bec18182511d89181e76b8655239e1a3446381a70e0e158c7694369867e11a423584a509ea0e041ee8ecb1d9a172404c85e507ea33245118369249d15fe32a8119067e083415987ad1d4e181c234846b094a13d41c083dd1d3e3a842e485e509ee15fc75188970f561a348e78707034e1582303c2b3041a214c3c6884b0fae227c431868d0d16175c303857e8f5b0acc10686550f5a214c42587af0fae227c8e788630d16177c05f8cc88f5b1eb432a811908d211ac25284f507020f747868f13094e02647908d6b06d20fa466447ad8566195408c8d7723c61f3c3ea87d310961eb444b846b239e1a349fe88c709ea069c38385611e3935fe6c48d7e9b1f17241cc806106dd362611f823d187a40da128c5e704ce09426c1c23d1e8135fe11e823f1e8135ee6bd8ea9047e3d5a6bdcd7b214208fc7954d7b987a3b646b9c23b1dd530f620083ab19910f1e1fa83ce872f16142c185810062005c00a8013116e0e5c1e387dfa13e3ca411c90da878f04642cf80310caa0f1c8c590911f4e3c7c1068269056635fc431846b0faa1f4c27a87ad112e473c34688c7034e1c1c2b09184878f04642c1859f0b0200c400b801500260f1c84e8f271f62083415987df10a61ebc3eb814b239e218c05f8d7a8fbf195408c8031002a004c234846b094a13d41c083dd22be45cc03080991ad50f1e32a81190b0a160c2cf85810fbe468c75282b31ae635ac6bf846908d6129427a838107ba3e347cc83c7187935fe159820d10a6212c3d787d7113e052c431868d0c2235ee03f8cc89ae704640308f8d0702129423488530f5e01e40a54d6b8566083432a8119067e1e04008889f10a635ca3efc119067e35dc76a8d6b05560ac482c82a705f60c0c81a9049041e017c2f38267012e1f7c1284d6b9aee3b5432a81191ad611a4429884b0f5e227c8e7868d118e069c3838563212d35ae6bb84a5070235ac83a4d778caa046410682690566218c3e787d31096225c6b9c4690d16129436684ee916f3f2445b8ebc9ad7100461ec393199122de11c8fd6872f132c22c8397070212948e58d6b187a3c9c45b91949ad73ecc75288b782fa22da61ec119187a05f47948d6b1da930f608c88b7213e30f48e391e2987b0aac15682a5222522de08c865508d2214c3d7814b05560ac415982a520b10e5e1cb8f8d20ea457c8b08f0b04d205f445b43978232129c61e83971e4e3ca476a8ea51ad71954106826908d237c44314c3d99922cd40be8f271d4a0fd41ed8b35200a05f47884c1d8d964e523fbc37b070601bc1e047bf808a088a3afc02501c51a8e9628352846b0cb416893ba8137026c11a84e79aae08ec725423581361fdc6b984e70469092e16886a2846b1d7c6c182ad1aae0cbc19882351b3a0b443df42358ebe360c1258d7f1c26362408b85b3008a0ce46ab832d065e0cc432b825904b64f7404985e31b3208d41f6842318dd08d61078233046a493a125c2ad1aae139c60e82d11b3a08ec1254c258f26203260ecd57065e0cc43dfcc3d045e3072273c49f0932128c6c98d8f1b3a0bf616886e324890b860fc93288497045c2d980450672355c107832d0662195c17088631ad608cc11a822f184a092c126924e85c3))) (q (q (ReplayFast.packedGroup 6 0x20943d28d4f0aca14942ac855d01fa072404e8d968a0b2c6443040fd8a0206447348b190822104c7138e8b0fba365a04ec1ff0ae621c443687b510ba1e4c0c38505013a03f40614865828e3a3c03186550b5e0d4c40d884b101204649ea846890c310442098e271d16365c13393d69013051c40486cd24de139473e48099b723a3c031865501d216bc1a98821112e20943d286870d160aac40492b71d0920262b284f70a721c3c7348e8b1632394420a85f307be389c6cb8093152a0322031c0e91d1e16bc1a98821112e206c3f88825028e353c2b385651cea0d1c9138e3b1776195c3d785af06720ac41b881170d1a1a2c0fa818f0cba0a3c14685390a06058c43088650ffa20243e4938700c64c4a074ce8f0b5e0d4c4108897104a1ebc2b3856501d239d41a392271c76195c93d8e85234636e415883710a8a1a3269ec1470e92159c3ab85651cfa1b9c27284d71a7949ee7478821112e20943d785af24f61c1c2b38565068e489c71d91a30aba36e40d38370a4f73a3c2b38565068e489c71d86570d0e1b3469484ed24f503a674785af06a6208444b881b1096051c32a846708d6046407494170d0e4f5636684d927a9505e0a3941182ca07fc26b876902374ad42b940e99d1e16bc1a9881b1096195423581191b72046c089800d028e119c0b28c8f1c76208444b88250f4a353c2b28d011a2a49ec0ff84d724de1b3434382bd0a8a060c0ac815b0f6203643c98d9701d2030aa03c06f245d2d36251848b169a36e2a01c56508324fc60e4855aa7bf4dbc08853d189ee1c3c69a53bf84724e629b7c56726dd0e8e1d183891cb94e6e2c09402a6870aac159939aa54f0ac42b2841d268648d42ac855b1c9a1c1c0d385af0d1a4a9c1b853bb888634c29b7c06f07620df29b5c10108562b6a97fc0b503be079c2b28133035a072c27b848917694b062db92c0a4f715943a487571cfa1b9c26a8d32a46b159c2b284a3091e393473a88872447005c23a51fb80b2469a751c35325fe1efa5ddd1a31b71231613388c496df159c2b283d907ae00942c9847a96a715945dd852d1a692c662b28afb816217fc1ef4a9584c63a346f24a9188162c723d4c101153519d6398855c845b1c1c2ae414b803a036a0a3c6751cfa48d40f7856703be159427581471cea08b46cb814b1cd22a5472e83b3022235b40808a9108b62a3a0a5d235028e39d43d48afb02961d6c3a4856508221944076845b16312a5691a81471cea10ac3d4c56516a6116c5a7422d828e39d42b2814b045a1c1c2ae8afb083207147518e4d091a36e20a3cafb0296468c6dc81471b2e106475192891c99051e2b2926d0b26159c23a802507be39a419e858d003e48bc72e91a31b72199474784771c760ac410981130b0a052c11687070aba069c33a8e7d15f60f8401d8099028e1ea43d58781104201848ea8d6d2786393233aca9524f608b491a8b6f152a19d422d91fb16553a8e57d814b0eb61d2420e865101d92dbe2b284cd16b92a5626587490eae1b9c54a4b4da34639d21d1c567070a0e8c1be806f1ad92c662218b6c95f708b4383814b0aca1562116cafb045a052c91a85670aca156c2ac8b4d168e2d0c22d8e7524da11dc8d186651c7636e474782b1062e2c625a6c5650ab63a2c1f68e4d163a39a41fa81c91b2d2c762b283d907ae00542c1882687db4b8c1f68e68962f10e42218b48962b2d042268b5495f708b40a58525246a1d6c3a48afb1b72194407692891c9a102c7348b15099a483c5944b158856397491a84cd088610fc73e83af167503b65a7844316bd03ae07580ed0f012c0644b868695f748d42b291a31cea2bec5b7845b16c52bee0a5855715f30b3c0ac4a95a46a159c2768e7d233a2a52116c565045a39447348af916de2d641e28b4c95f31ccc0a54a9589aa2d82116c14b0e66052c2088e69083a48d40f781df16b210ac222843f1cba2a5459f81110766487c73e414b82963a142b2852b27a1052e742856502964efc5b7414b8ea21d2458a8de502963af439a414b962a37945808db902963a140ef81e70aca16f41168d97039606b457d852715f12c567428b011b72052c9dd82ad1c762c3c73a848927e12be62b28af8961f159c2b28f209603052c0ac814b0ea21d245808de51d460b7439a4b01a44638ec0e18d97062a052c742856516020abc747872f26de3a2c1348527161d2c062b28b1d162a2c5c58081910de21ddc102826326d60cda9b7c1c31b2e1cbc74582691615488e0e18d97062a052c3838e8502460a9c91186530b0a199c73a931b1d1e121c6f285b1007a4f7c36686871146208c9fe936f1c994ff62028352a7e3087458553df9d0a3a3c73a8487246a159c2768b6109aa39f20a5ce8527be0aac38382b90e5e0b3c1668e3b1d1e36e46f281170cae12842d8804102964fbe953868ca7bf1d443a493d985a21cd29ead26f1cf92bfe57f852d0a8a2dba57ccb5d0a5a2be29e8c53d16b94efe2938b62a7773a142b28b1d0a4e2c6a589cb0f0a562c4a9cdd3d91bc94c76077931ca7330b746f25395876637c29adc0450086379495e8db8976706b45d9530b8472379213ac0ef0c7209d2971c565243a39446cb84071d154b162b392c515a210e456c52c58ace11142278cf4a513128c2468e8f24f7469473a52458eea465a91ac56716a22c3491a844316cd) (ReplayFast.packedGroup 6 0x206a3a0d1a31ce601543ad87490ace159474383f50ca219246868d0908b6340a031ce8900aa02d421291a31ce6399c05a81ef03be1d0472480570b6e46b42828e7b27860ebc08880628a0b12042824741816a0d242104659841a084c6f08e39058f16e4163456d8b96383216ec0b500aa2b642b687410cb2392421082dc8f9346f419e87c9079d0b761f7803f00aa16948d28e7301320cf42b3856505ba33fc6808cf314460d4c23184650792206c3e4c78110f201741b587c885bb0fbc8d28e7305ba159c2b28bf708b62fd216ec2dd1bc209a41318e871c4616d45a646598e8202648d2875107e6379471385a5007e38ec432839d069e209440f87a50cb239dc2da853f01920b746ec82631c3a2d3639787d290cb0fcc8d28865169a39da71dc485116d389e1f991a50ea2159472284f7116e14f4687872f1c9e2fdc16e82691b9d379605a84209b7317d43134741a34a02d47318e671c86101424287411cd610845a6c5651a0214ac3978d068e8346947318e671c86121420280b50c061d042138bf28cb320dc3cf86588adb4ae48d280b500aa10942b68d4f169a39ec73985051cf6015426f84cd1bca36e472d4de58ace10ac5a845058ace36e42828e5a9b734dbc706823d1ad12d368d28b4d0ad239c25a6d2b9016a159427b8d6d08fa2d340808d6726de3964215853d08aa348c3118d20969b026495c83e1016a07bc0ef8b4d02224dbc16e8e591bba10ac01e83cd0a7e20f46cbc7a5018535b627b81ef03be159468a85690856111472c93df15c9353e7328bbb8ad2399a2b6c0b5257210942dd8057235a46940f7856703be4f141d781111a9e352c7318e671ac639545dd810109f613e42938ad715c615b42b7842f086212a4255924c9a9f02d40f781df278a04442dd8057235a0ebc8d28d4f1ce6018e6b480631cb5353e05a81ef03be4f1408885bb00ae46b41d791a5177613dc6b28e57020210ac2938ad6977702d40f781df278a04442b28bbb1a7b3454612c44515c92eee05a81ef03be4f140888b4d0e5e159429e84451a452d362b2853d0e5e2bca56cd1a5016a07bc0ef81e70aca36dc6d881cb1b6613dc56c8bb5090a11f46d68db5278a354c088810115392b666d88db7234a36cc27b80b50ea2159429f88b70a8a34d439784249537169c01e8222952b13dc6474a538f0e1782432c409007e0d4c40d8825103e46f43d28659912219623e4c5c3245e396a3dfc66702460b2c153474184d20b746ea4659813217946ce83d10cb209a416e8dd88cb302648e1456b8b661efa216c4111ca104de0ff813682f313942b384d71a59051e26f8d1280c70404215809d15ad0156031856700aa05e473e405590ca01547268063234a39d40a385670aca1cc42ae8559038e102c6dc8e69085a39f4241817d1ada4dbc72e8505894e10ac689442d80c60fb62b3817880ab018c8d28e750aca015494484851b723a143988eea80ab018c1f68055008601149cc8db887db167c2d98de500c60e8e16a822680ab018c2b3805502f31b8c27641378f9210bc2b6874081fb104c90e40e980d217341b7405581d20d4473e88250f4a206c4258063234a39d40a38d4f0ace159426b8d1314a634a41d18d2f0a563a142ac855d07c203f40d385051cd205e46dc82d7026e015471d865f08d105e6375876909ae07fc425833f023205e423480eb0cb21f2421687408747051c26b856709ca34b42b28d2914a6344c0ff884b00c6469473a833f1a9e1a6402a846901d6197c71d81371b7205e43988e85196a13ec2b58c25066d04de031812302b6384402493bf1ad9015603191a51cea044c08c8db902b6012402a8e11261635b2074c567070a0e8c2758e7c80c7159c2b28e8f00c60f840748e4d25c616bc1f68e691d160fac1f78e851b2e2d342ad8559034e07143838db900864d0c09b8e75068e489c9368e3b0ca64a9a09bc65527de473a074c06307c203a46cb83e9080239a47288e8a80c7018c726813701d3500c74280e91d1e1d6c3a8874910c23a2c39a86510e1e346c2218d3890c3014c2db93f690bb49b42c28826826f018c72680e9026e1e2473e87570e921b9c42e8e69028e218420588658ad23a12430c567271d21769b78e5d028e159c2158d1909b2344a3c4c56702830ed427541379b2e018c72680e91d1e1d440f7874903be35b409b8e69163a0444205840d02023a1474587350e1e2baa09bc1371ada365c0318e4d01d207bc0ef8111020210ac72e878902823a143ad8749159e110c20b865115cd20262b3856508ea49b400f858d245d050629284f7028239d23c4c5651a7a0ebc21f8ac682833a146cb81df03ce468c6dc81cb035a2a6a09bcd6d1b2e018c72680e903de077c088810115ad03a61a08e8f028e159c2b280e91b720504247849b094204dc73a8e7d1d0a489c936847509d648d471d858523a6005c1d783b51d16084c1b28d971cba35b4734833b00c2026421587890e1720dc1e340e99d1e07bc2b381df234639d424384811d0a39f42759403075e0ed46cb81111cba35b4080809d08562a44734409d8ace159456c845b15b5018e7478b4d26b63a3c2d7814706a6206c410884b112e03a403186551012046423488650d0e1a2c159813d1bca217438584d701391c2e3858ebd1d1521762958e84813b1bac383814706a6206c425846902ca)) (q (ReplayFast.packedGroup 6 0x354c6d78033085601843c288291b1d001e16e80b503de077c2b28063000e468c00780eb02ce11941d783b502220b1c72b8d650856040456b852715b50b1e16e8063000e003c075816708ca0b1c243836c88cb159c275436d816a07bc0ef83af076a39840888d71013b10ac080809c858f0b740318007001e13dc0758167016a1d440f781df0aca22dc68a84250b6e4f0c0888c2482cf468c3a487570dce15a40b341819aca4dbc72b41678aca3a0473884870cb103ae03182dd000e003c8d18ead01d504960808ac681d7159c2b280eb1d0239e423e886481d702d402a86d31ce2121c6b6400f801e049407541378da649bc73241259cde468c73184871a9602d40f787490ace077c3ab85650dce13ac1d783b51caa358c088810115ae2a3c5728ae30862059437784fb095204da075c567177613b4732400f9a9e468c7318e6f0caa01542d18487067e059c02b80b50ea21d241ff800f0f9620bc3cb80eb0b6e1cd473584250e1e341a075cd4b016a07bc2b381df0aca46b49e18385075e358c0888e550066040457180611b1e12ac254843101022b9427d84f9026d003e10682131446375471982c70849001e03182dd016a01543a88749024a468c00783390b4a00fc20280eb000e398c73784850caa0d4c40d816710f208341098dd51c660b1c39a84271cd61c3c51841678b963802003c405007e01542d291a30132059c0c0800682cf101401f84851b3a20cc1a9400780aa16948d18e791aca12743c683531cae206c8de800681d7018c16e8125001e101401f80550b4a0ce48d184cb016a15940758d4d1cc639e42f2849d1cee0d4c40d882510421e9444b836d1aca1e3472b838b02ce01940338421085633dc5a084ff0ade1e4c3d8818682cf468c3c68e570f06398c04c8e790afa15ec2bb8781065221ac0898167079217aa1b6d1a31d1a08fc6ec4181847e4af46ec40eb80aa119c0758d63047e4af46ea40eb85ba119c7378d4b00c604940078405007e01542d2848506a6208444b881b10961e0c2be857b0aee0ce405a85c50dde13ec3c68e550716060431b800b08ca12a425580eb0a561a1c36888830ade0752005c57b0aee002a0c0c78d1caa01dc6a584cb06da0dbc255806508422d042b787c503011e362b393948b8b101401f85a5090a0d4c41287a51036212c05a8565191e11ac719800d022617142108cf68b8b012415e878c88cf018c16e8125001e101401f80550b4a12141a9881b1096179454a84671d2238fc1638def04763862233c57b05ba018c092800f090a101401f80550b4a0d4c40d884b09ee11ac2338167022646f404c83cd152a17b44108897104a1e942f180b50b8a17ac41c823f1aba356c3e48303002a097a41cc6cd0996159c27884210aca4eac5a345eb8132132c05a856500ee01243e486cf08422d1c0c2842b0f62215425945c58af60b740318125001e1214202803f00aa16941a9881b109613dc2358113237a02641e6882110d2225c41287a5016a17ac02485c50f931a2c155878d82aa1c360d38445018517162b386cd09e217141d9842b1ba117ae16e8063024a003c2428405007e01542d283531036212c54a84f70bca15942f5870d074a338a386cd5d1ade0b1c6aa45eb85ba018c092800f090a101401f80550b4a0d4c40d884b09ee46f404c83cd103a1e1c41088690aee0e142f58709888617822f5c4cb00aa1b44367857b09ee11ac08980b50b8a351c2f545c58aca0b4c92981a70a9e3a3433f8427189d003e8d180b500aa159c7218e531c8a0fcc2d1865509ee121c2e286cd09e21c3441b800f0bca1c243e4400f89ee0cf46ce88390f221e343e5800f08d520de2e58dfa8e1b390c2b283b31c8210842158cf68e13015411f8d608bd717a42f5888310b613dc233846b02ce4ea22e2ce532346391402a84cb0b8a171e6e7823b1bf5171604c83f30b462b64717848709ee195419e8d49106e119c235800f02ce21346ce88390f22225c3e586870b8a171c2e487090e1a2202426c5e5058e393a41bc84d106e0f442f28e8d1c9d2b6624384f70caa2a54426884b106e227c1e8868b0bca0abc3e4ce4f0e833a346e7412580c60b7402a87490eae1b9c0928e431ca6391c36984930a0a13dc8d18e448a0b159469941258eae0b743a486e700c6015428281250da638243a0823d1acd1d063a0823b1bb91d0602491b0824b00fc2d287c927fa20743c387410249141602a85050b963862282c0551d020e8401f85a50f924ff440d8e6f103a1e1c3c187570e921b9c0928ad90a0a16345808b4d1c3134a611f8d70969b13549024b018ace1fdc7304ad99d02159c2b28e7910cb13dc26a8d288f9312742488e808e8300fc2d285650af2172c70c849d27fa34cc410852b160104960928e6f1d0212448d185651cf2196627b8d328a0b159c2b291e8824b00fc2d28565093a4ff44108897024a34cc295852d0d0e1a3c69d8bb90ca6195c32a82ab062a38d409182a6824b12742d285670aca0d1c913812508f6194c2c985850d0e1a2c383870f05564c6c32c82af1c7a141471b46598b4a37ac6ee85058742475a031c2dd1d12399c02a91a31ce6018c01f8033007a39246b48de10b7e4f0c2828e7a80c73a248d18e730caa01542d18e670132018c3a086592582392424583ef0ace159467f8d0119e60d4c23283c90f92) (q (ReplayFast.packedGroup 6 0x24c1f081258186069c0ae40c9a4ca368a031c00700aa09440648125163236a42d08a911b5a00fc203806308ce0d3a092c0c905b236d40aa8da3000e2c646d482511b6e04946df828b118a36b444985bf27861e8c43a8d52824b015412880c9000e2c646d481551b460b646da8db7016a1d6c0f7874903be46946d981251b5a4f143288d53022219240808464824b46946d9833f0b7a10242f38267024a168401f806309fa121416342d98192094400380550ea21d243ab84cb05b236fc37386d309fe36dc39a870f092634ea27fcdbf163236a42d08a911b5a00fc0318467092e0d4216cc007163203246d4805504a2168416c91a51b662a446d6803f00c611fc233835085b303242b48db6858f22fc8ee865310361c1c16386a6819309440aa800700aa4af416c8de1019213ee2b48ddc8193015458c8dc705b237840648dcf0bce099c2d0885311261e8c43a84fa819310242f38267012e168419c803f051637bc8d18dd9090a22fc3ee881b104a207c17d884b0f4a22443df80c90c2e372c29c8c8e85b32c646e38a911b9e101c01f85a105b2119e2f38267012e101c01f846689fb101c01f83390bce099c108887d10f2479c3cf881b27ae152c45f428b8672127446291db117d09460aa8dbb257a37aa0aac05509fe055411d8e1482ab15dc0038b1909fe15bc02a85a7041a179c0aa812504a236cc02a875b0e9219442be425182aa15dc0038b1909fe15bc02a8345016a1d6c3a4856703be079c2b2922716de36ac1f082511b5a102c6db81cb0c92194427e8b7c84a3049401e85a7067209441a7806380c60e2c6d742518bce083440d8825237221e43eb82510516478a2bec33f0ace15943248d771826118c60b41558aee001c27f857d0aca0f640128015163215bc02a84010bce169c0aa85c50fa105562f3803d0b4e478c155885311261e8c9eb81a702a915f62bb85e7000e2c6427f856f007a01542d383e10afa069c9eb87a5112a214a2bec00709fe15f42bb45e98a5a35022e2c89110a515f602a85e7163215bc2d38853111e22548dc87d704a2478c17d82ab063115de0038055163208ec6f9456f84d2098c71444ff807a01542d380071632159472885f307c210341ef80150126007427f82631b52386c16c88250f4a05740d380c301f604040438d5a82bb15942f983df004a0054167815c89ff001c72883e1007a01542d3856f104a0b6427f456f8aca001c2f983df012639441f0803d00aa1e943eb80c9018a2a6c0d380fb055614161438623064113fe2b280070be60f7c0128093002a3944206842d00aa36b472484ff0f461f5454d82ab02b513fe1f0803d019203140d3845509fa188c1b644fd8aca14b460b44fb8f123552232c5670aca1192074c42b01d1119e2b2846689f3294c40e44ad911e46f41e344ab874a22aa233c825103e1e9444880c90c2e08b60d3822c88cb2b9c578845b15d9117e2d08d63072e223c44991bd0f460f1c22287ce801f169416c4007800e003c1fac1c715f10fce0e385650ce90fbe11e8d54879b3c946ec4001872200021e4c0871aa90db61678320806300c401f92651b9d0b762fa825e85b30e741a740678b96370a007c00700aa36c400780671b5a169401f83ef07160d3c40d8783085603a46d342c785820b646d58dbf04264c62075c5650e621562033c33d00aa04943ad87490ace15941f4842b0722019c20b8dbb0ca216842f28649078e336c5228d211a3a20d48de879106aa1e1c44787cb1a2e1784309865308c619e4366870724da1a7c80940678ace33d466380671aa60ed46da84cd19e5019e05a81ef03be01dc08081111599003e02a8daf001e36b46d3936f01d5003e0038db1001e36bc6d3820f067a015409285a5007e0fbc031834f10460b1c6dd85e505ba1f2c383865324da36cc22f8066858f0b1c6d342dd903e22441f785a50bca192430942c7847608f46d18eb11aa5019e0038db100aa0fbc01f85a506a6206c8de8099079e20943d28349016a159430184230e1a157a031c567070a0e941be806f1aa5003e6d780631b5a01540338d530f1a01bc007922f1b7e16042c6873102cf0b443534067847a369a031cda7041e026419e8055024a15949b7880900c636cc2ac8e0f0e6236ec6df85a10bca0fd432a934a80c7354c05a80550eb607bc3a481df0aca105c0888dbb0ca204043248af0801f02641f7803f00aa16946da83a1069e206c8de83cd103a1e1c09286d30e11001e05a805503be079c16e80071b6e36c40e5800f00c6019c6d7878d1b4e03ae11e8d5280cf36fc6db8dad093a168c01f93fd103646f41f98099016a077c0f381cb0996019c21583cc80cf049424e85a3007e4ff4410889710361e0c19e8d450ace159427b84fd1b660d1c9138dab0426195c07586cf0da221e42f483c91106216c0b384ad09620e2c033836e82cf159c2968baa824b172c6d340eb8cae1a1c345870f055e36ec75e8da280c736fc6db8dad093a01543a487570aca36d437386d300c634ca007cdbf00aa1d243ab800f1b6a1b9c36984930a0a018e2968bb8801f003c6d984f7016a07bc0ef856500c603ac6d7936f1aa604441d5812481d715941c8842b19b1018e05a81ef03be15941d783b51b5e354c088936a801f0d0404c833d0ace15949138dab24da11d4109858d0b0a044c00f93c3245e) (ReplayFast.packedGroup 6 0x381436784a70c9234aa115c04b09961d243ab86e7045610ac68c45d78096132c1b3857d15220eda2bec5691c1912b6026809d00960e5426587490eae4c3c373822b19cd117e08b8657237e37d21d1c20d10c648cc44d422b9c321b4c704409d8456469404e8499091a0fb4738409d8456469404e8e4509060fb4723422b813a37ec2518e18845316f41d1409d813a16142dd85bf24da08a46f7848f1bb108a6025809d0b0a49b42dd85d90b6e500c54884ad091e386204ec04b013a4f0c1b1804d0456221c8e88a911e4a08a422f849b090612b48d28e1888bf169c7328d9108be39fa256c5a71b1a398c73b845f885612b42f44229a4e237746ec849b234a37ba04ec04b03de159c0ef85651e4a15f48e88a91013a469423a8017104e221c36783e10222117c11f8d791baa08a46f5445f826646646aa8d511ac635c46b7820d0b4e09a42238d98813b04cc8cc8a91013a35546b28d51091e35c407584171ade09a422f409d952207bc0ef823f1af237546ec8111013915f62eb857d0912376411f8d648c2b103458e45d98bb23a242478e728bb312842448e788baf46942be84a11a5237ba2becde1047e35a2115c22b234a15d4744849b1cf515d625084951d0108ae1158251892a1224738422b9ce6120c73d4229820210ac3248adc809715d46e181250452167c025822b1bf9012e2ba8dc3045216946fd80590b4638642d08e150b3e04940258861104e09444438d7d081a396c72a91a525fe38121dec17d166908a66fe85751b8604940258567045238642de822b0afa004c02c837d070a0ef22bec5751b8604941148e190b7a08ac0258d5904a237ec1d283bd87da3564704817d07822cd2128cd590eb61d248d68827075e38240be856901da383420b86508457202470283bd091a38241288dfa8453202470285751b86049424783430456202470285751b8608a491785811d6d08a619f804b1ab215d46e1805d0aca004c00e92651c2a08a42c185bf07be37ec70088b90bca206c43c82131bee0aec41d425180b209422bac04b0c6d15c6756868a877b126c24186ee8097012c6fe40818e5e189a025c0810096370a040c3bd234a01749b78dfb0f1a38242ba8467093215f41c285a500860d4440e8787103e224440d884b077a02042c585811c0a04642eb810b1afa15c470a82690c92214c2f0857b09aa11a22b8c05d0ace1594301872f0c4e19142f086cd0ae21354272856916ea2d946ed8b2c8baf15d42338e0500ba4dbc6fd878d1c1212642be83850b4a010c1a8881d0f0e207c448881b00de0ef404085910b1e16342c585810bae35f42ec8b191c0217a470a872f0c4e19142f086cd05a21a822f4c269072d17663ad81ef04fa0a022ebc20d237a169419c805d080e38041f185d71be617b404f887907a2118c27b92c51c1a107470a8265072d175e02381eb03ce0294017825f060604c22bad36f1bf61e3470483bd0102162c09991a3000e04942f48e051afa370c70a847f080e01141fc86491c0218541328df3014a042c2b6c1c3269d0ef63a487571c3237f43c6936f1c121b9c6fd86d3092e05e60bc8b608457159c2b286550cae38149138df6809702042c0804b0451019e16a93b680bb170c2e5805d1ab2501c0334081a80e37f2033c5cb0b9237f202ec5d9055615d42e180770e1a132c2b683ad047e175c0338125045600d40be883706a220943cc805d245e0ef459a405d824a00d43a48757002601748d380810b7a03ec3738ae88e1b176415585cb0e1a38643c28007024a119c6be8067009e15de15785771bed1e162e485cb0e1a38642ec82ab0b860acc0338785002620ea3c2d22f1bf91c362e5867987da38222ecc5c90b96170c33c8e090bb220dc3868dfc8e830bbc276470d8ace0ebc1bd470985aa08aa2ecc5cb0e121764251848d0ddf1bbc70c45d98b9619e470485d91c321b8c9378e088bb31c2402185750af21762384c5cb0cf238242ba8579024a119c03391a307da01147028e19091617662ec85d7255519e638485cb0cf2386436984cb0eae1d24373856d16c11c263ab84cb0e9219e4373856d02f119e62e586790ddf4694702467985a219e42dd86ef0e1247ec03347098b9618da377c5c90b964dbc6fe46cf8eb61d243284679906e0e842b686cf0cf11b4640f88910c251b3e2ba85790232010c93e83511036212c26b84688adb172c3678e19234a15b4702847f106d1b3e2e5848109361b3c702456d8b964694702848308fa001c2b693fb1af91b3e8d184668cf3049402a85c30b9617240338dfd245e01bc32c4675a346381232cc23b0c6f08fc6ac4617814a0972165c2cb23fd17a623385e90bd7001c78e45e98e5e17160e1836c8afb159c6f84577824647f22b7cd150a7a348a27fc48507d61f7a233c12500aa368c11d8da688cb16dc02993e4880f159405383de87931594207921c85b3180c20f42c78bc217949a6428b872a0e2c7234251875e46b20aec2110b42382a092d2bd0249055699b8182824b001c6ba805180a20476166883a819317a45e1406380a24f8a018c11d0cbe1eea003c565000e05540318e510be610341ef8015019200c40ae85650be60f7c00e8093002a394420683e100aa1d0400788250f4a049407d926507910576728840d07c201540ae87a5104a003c3a0415d820239442b285f307be))))) (q (q (q (ReplayFast.packedGroup 6 0x37e62a2920e9b9337245b884df1a6d32c66538439196137de0d1830e9beb10fc6584df383fa379619b87cd0db1375e9078cb89b93139426e8b5e9b773c3c794838b1e0936de03984bb0701309618282a6967b309459e4db59fea20dc8124db189d611e42644dad84ba36a600a801d0119369e37185c09b3b01b4176414b8026052a6ccc4d5161935f684e9077071641a260acb1109ae30526bbc1b701b535be26c92ea9adb028c0db80e29ac71ff49d14d5d896e07c26adc30904bd35660e480e09aa31bc492c40cba71a11ea063c6b30db1000e0658003018d353e94191d49a9b104c9094d4b88862f626a4c3f908023d1a6a2c0a501bd350632b92469a7701bc1bf428d822e0a32377c76b0ddd00c619f8030888f0f9c22346a984021aa2699c26723dd2b763618adc94a7138c5294a8f8eca2a3a429c5a110a534a60fd93a09a471da49ab4d2189aa47923eec1fb0fb91e662d98798836714b40d94cf782164d8a040c5b5010115f62d2857c88bf0ac422f4cd7865a37221cbc5a1072d323e1958df8984b13949c44c138a664a3a5bac5b316e9093e133824e97871b0c9d84bbb8aa64dea19ac1f90669226e108889a977304cc0924bab8aca467a5c4c00b1c212dd6022834e96df25bc21c896a96cb0e441ce905c969b086410b8b4786362c061908af1832e0c3a576c21520723edc251902a895716942554ae980a6103c9664ae78b66127c3cc424f812e179c1274add8b361664317802f06ea131a56dc52726892b6603783b324c52b1e36593589587199c15f86a4951f13746eb48b991722b0a543c1990a3d294e03f9392946b1d543a786732515247e37d891e946301cc1be4a239f2e3c241c38efe924307840ec81ca923f066423685530a3d231600f816d276522fe2fb83de9173114c228843f15b922de2a98478912b173c1bf48938eba1d542b38171098e220603881f090fb1124229843f159921ae26d84e3169d21a64348ce909be2cfa434c4db09c62d8a21ac0ef0c7210d2432c15b0395218e10380f303e120de24e84a3203920c641b886310620e44780486390c620de1cf883690c720c477c485d872641d242ac387073a4582426c84d055e0ab47ff484d9fce0acc88648399072444c1598fea90730abc1569024906f0eac1c9911a90630e741c38f0a905f19ac15347df83fa060a3eec52d0ae51f4648f89210b391f3e0fc820103fa2a1a3e4c4d714e11f1626f853f20291efe22d853320191ea63d4852d171e110c5c447a9995e110c65f479f83f61ddc9944799808a3a8a3cbc0a504bd1e163a3874f0e691c363bc86e68ddf14d4375935d26fe22ec0e6932a87db120c24d849907da394a0d9c18f03651a860fd81b0836707ec0d9467987ce10ac67c467588ea161470146378b7e49e22f4ce6f163238aa2ecc3b504550a3632b828c8baf0acc1588dca8afb0e2c95845778ace1594911885c8ae3192421584a71a3913f615f82a4895b110c5f44463888633521f6d1a51c890f2e33386a0877b1b8c8e342cb8ede4e5a005c00b1c120b2c00384671afa468c70283bd07da386424584870afa37ea1dec00b1c120b2c23380071afa04946e183cb234638142d3804b077a386432a84631bf60e2c2f4919a88c738648d18e050ea21d242b283c9280621847008e0d1c2a1cd49e843cb809e0aac1f685771c310b2e1658e19077b002c33c42cb813a012c1de8dfb071617a42d283511042225c1658e05001638242b386550ae20f2c38390050d0d0f2e02e82cb1c0a0ef46fd85a50caa0f2c1f0809d00960e2c2f483511036212c31b846b103a1e1c41287a5001638242b282ab0566370c2318e0109ee38342ae81a7039235f404c80c324de03ec36685e10c8a0a1a231c09d00960ef46fd838b0bd216941a8881b067601742b28b191be608440ae88791c2a178c2dc83df002a469a1e5c5650ab2383427f8e011632394490e8df31c2a13f46be43bd8596381431b809d001638240258565077a4f146ac803508c6380421583cb1a2a168427b8e150bae3832231cd59026607bc0ef81e715220f2470681cb1afa04440d687a88797018419d805d0ace15942158a351a2634546c78463106220a400883cb10f50ef61658e05013a002c704804b0676017470c85a30caa0e442568e01085628d466a83b51ab20ef46c785e3280912b6025833b00ba2c641e48b1d1be635f420682111c2a099c2f38d76877b00d402580610596381432a85a30c6e027419d805d0aca28d46c78d15106220a4008887b01260f2c1ef8e0085970274005804b03d6159c3ab8565068e116491382ed24da11d42c9802507be38042158d1318e61ae40b492ad096108ae2b3856524da11d42c280172359002e02583950456002c6fd82cb013a12b41de8d588597159c00384671afa468c1e48e051c02129c2158cd68017012c1ca805d0b4a17a42ec8007024a119c6be8dc3041a19d419d84a708fe0d4440d87831096002c43c86550cbe38641658df68bb317a42d2822b00960e542b3809d06a2208444b85d91c0a129c67045d98ace15942ec46378ace159408c81171c0a3c846fb45e9808601140928dc28bb30d1c91391a51bee37d470c422b8456012c1b384cb076d08ae1158d7d0ad215f6a018e0c845715f41158e150baf105c707422b800e02742eb8e010096159c301822b234a) (ReplayFast.packedGroup 6 0x31ac6648fbf1865508ea11823d047e409aa11d049047242b2a10d421284608ec76683e31d91508e77083e31db9508678083e31e214eae9d58eed073a3bd29d5c3ab275529568ce8a54a83f3a641328e94a83b09947ac541b84c6440a6cacea71b2a3b5a944c5f925113dbe1328f6ea83316b42d09090a82f110c532cd1309ae2d3a52aca6509aa29529b1c21926c54ff644a9161003e11e29fbd3df244d4fbe02184a3248d4d6e338935aa64318bc9c74eb59d3e3bbc75a803b018b179c1338097264203129f2c42b218d4f6681a8265215930ae2758c2b0ab5357634e85c099831d743ad875509d6156c6608d5d1e394ea63a7874727b111069d4844d08a2325221bc437089611045cf4437974a10dc5d74cc38a5a3402660c1e109d6156c28584c88f87330c66087c2a7c7340c29f8ba48daf1dc436b8336a7bf1d743ad93d7a71a11d29eac019004e038a8b0c7550b9e458498d53d1a01a122c7f94cc1965e33045c746a1831e14b435053bf9bea325e64b8c9c9beb11446fa53b7913a4ece90789570a5a29da913c74f0eaa489a9d8c443198d4eb63ae874f0eb64b5408881f1082a107406781a50a3612d498747c3971e32143e18cb8a7570e7c8744c978886325a3e2c13f0f894ea6653844919394e865cd929d19c934b620e811096c334b426b8b60913b1dd4325889d25b14e7620b83baa733033c06a91a0a72b14fc231c46319c94e3e0d281f0a71307640f48110a6ff0d0c1a083b89c4f1d3c0cd8e27061d4d169a28d24a6ab15fc2ac516f83e2007c0d248c18cfa137429e935487e30fc48b788c108121014894537b888a325a36bc7cd0dad4b762a592dca4db49b498950cda19a16729b5c52b17194d8e713802ea6b704bc23c5359a6ca21f45604ae1887e2b829abc51b03493c763a787551e3948be228922e984b1d743ad875505da07c47138c249d1715147454e278eba1d6c0938e2696e737e45b94b7196e2139426a8b66a69b12d41dd534b8b9e0e0a9a2c44d088633ea6f2c7711bc94d0e07980749be71dc46f94f09a6860eac1c88f08a6873c7c1c99156a677150c2948bbc95eb08140fd81ff15e94cae296853f19c54ca65638b68a637173c1bd531981e605bc03a4cc1827e32e25c8cb910a5a3302636c16502c631b279cd11f1e7132c66588443089a327a987c75d0eb61d5403a84c9068e4e72985c5f707b549263339248a5ff1d743ad92fd814602840f840db80a6036a8efc75d0eb649347cb91dea5c701c41bf52cf8bf20972962c0ad03e14ac68d68830985711b42644c27984e30aa956c4d516b54aae009801d01c50a7e016802b053e4a2a746ce8d193e10fc64a52a793d24a3e21c89eca22705cc88982eca5130c4c12d527b995610fc64c51d78eba1d6c3aa928b0c5e23148eb5279868a0d042105271842e08644fb8df71385074609f854b0ed2137c0e8526d916a4eba931c01d06fd35466a887dca4b314b40c791c8a4a70d1c9d38a7e9c0b15147028d28a49b17e412d523590b62052919c06d02e922f637588bca45f110c59952278d2a19ca911c7cd257d48563fb83b6a3ff137c26d8b04a3fb08bc9d1411b8ed2046a8fdc453154547c629e920e915b058c35988aca3df155c3118784a3d31d3c3aa928b042e086471a4ac98dda2b228f3c74f0eaa443614e8e35a3ce0bb2564c6b115912c468868e35162100c61098030823707fc26f81430a7a046a8f3c1e1061d2a3e0ff8a8ea3cb17bc31351dd8bf2185a0e8c1f50ae621c443787b50f7a07440c151d7a5aa07c28e1c5ef0c513fde808847f1fed46fe00d802901c546c63ae875b0242055a8cfc1a3063d466e0fe813d02a9013e0278156a2c31314261817106fd447e1a383430985444e10c83470ce21672886c4dd1c6a2c2a47ec8fb11fa16724b8c96f12e2167283cc013003a06e60dc80e2a0a30ac482b4feb89be07fc09f92b5250d3f9e1c1807305d90e3683a838d20cd3ce631784c68db740649d68f388daf1b6c39c86d6984f10fc6134fbf845e3f4a5fec53b0a7a2ff2551caa7087e2a8a72ec4c71cba130a7cbc0a904b93c7629181e10991294e0b18a529e1f47cc9c94ef982ca382a775c8bd26b93a8e40287c69d1f3a3c21c844916653a3e598843f16813a3621c8449192d3a2e99d93ae9d133a24224843f17e1215642a91470722447a744cbe908722f9a691c1ff151e19f439e8d22915b22b436a4e878606096a742c17305d939f699d87169cf705a42584b819cfa39ec5c04e7d827a04fc62e4e7b82862eda73ac13f23e1381690a8572907320e4702909f05620acc82c4e73870e419a734c7690a7a15ca733d1f3030d39760b684789cb707ec9674e558a42146c0ce92669a4b349421c8d1089671ac42594e0590723f22426c84d1c09393644a88309c931ff41724399874a0e6482e4e3b89ae34aa71ccc0f0a822fca71ac4df09ca3032715c76b1c1538a60fe813d266e0612713c12b03e1388e0d1819b08f13876022803d1f09386601b80451dd934fe5ba9128839f139460a418990be203a0c2c189039e06123e1c18d0f8507460e881b096e32dc426b8d3e9c2b1dc47054e118ee64e5a707c4a502e9382e0fe92fc9c130bf42e0841906bd381683c8fbf056241426bbc0a31aed380e91682ec9c030b349214dfd8dd62b22307c60d0c1e334a6fdc5510e69)) (q (ReplayFast.packedGroup 6 0x3b1476580970b46172c107833d0bda50be034924ea857436c1319078a1b73a5c11d8ea48747508c9ab8979047208fc86d8fd70746431a9abd0331b064d5ca17823d20fe3f24a159074a85f40bc8168fb7285710ac0d68ba8a6af4d5c11e909f09423f229abd03909423eda6c1cd831ea540ce84b823d206525c632185ef24b611cca168971285625e478a8e9304c63aba4bcd357284525c64b8844312f150b652f8443146d50ae8e287a98f524a742938952a38b421c7e3848f213500de1c283bb269600848e2803680bf0e14301859f0b0a18942db83bb2696007400f836924ce4e8402f8cc12843302c2218bfea7433acca10938f9a06110c679405fa332508c6588333101e1f94660920f26ae017c138903920523edc453902aa6af08e411f82631ec933067e9823919814c9e079938926431d5417b92ff85720bb293ec34306820eea2b5c56b0b6601149934d738b5e427a34ed04d09463ee234ac4d71a3903ce34a80f31ae60414086869d24fa4fec9d4527d8eba1d6c029874f0e8e1cd420c8d6d03e20c5c3a3874f0e6a10643af92ab0d2a1d5493e942d0e1949f63a78747062e1cd420c92ab0d2a1d5417b93ad26961d041df51d7a0fe08f48174f29a74240da561d1bb0c251a761dd83431e521a7434c942b00422b0c9a54f298e9e1d541dd83c10e8e0c5c39a831326424d2c27493ac9ae7193407946898232123493e40f385a203cc34491d70e9e1d1c8e8873481e703cc1e0869481e71a246b980f308324ea2079c6951ae6035c9ab831307764bfc2748f2901e6043499052ff9ae6035c9ab82830d2a0eec18980f5021a4c8497f53578d124ea26b9d1d727d635ca8d8c5ab0b4a4272802c5a70b5a16cc8a24d738d2a35cc18b84e925563ca69a583ba9ae70c5c955869525fe0eea344d1d70d2a470c20d83c123ae04348e1920d08361a54082841d082a035406780d70bde1cbc1dd85cf06860f841c2870705564d5c25a934b0042167432991b1200a00de01b86891da63b247558ed90942010c92346899ae6169c3444d739e523c0441b8045248d1a269c786891ae54e3e451882316ea08ec76e4037806e50bc9c785a50b4641aaa17d09f20ce20dc01c9246a71f4e3c34487e0a71f228c411823d115640aa01bc037047208fc86d90bd106e491a9abc31307761d3c28d9357271e4bfe97f934aa71f1d743ad801f00e64e3a9abc5cf068613a415c934b244e00842ce51d78d3a160c34a875d0e9e1d6c3a391d7062e1cd4082810d1a9a4d5c1aa8053255635b40f8942f077e156c9a584bf0a4550be029869506aa0c5c3ae875b1ada07c43af92ab0d2a4fdca16c4e905de05d29fbc2f725fe1d029d0c23d21394d5e16691d71ab94c863ae875b003a007c03992ab03e215440d24eb3a6423acc75c848b1d814c8699084a3091a3c6a990cf05091e3bf2987c48d21194bfe3aa93aca53f110c655475f802e1d7a8ebc10d020a1a5418b86250b6e0f041dd858324261d743a7875b25564d2c25d84b503e24bfc071801706261ccc9ab50799dea393611d8eda9c131954346405f842208f402f907f20ce3f24844833d013e0d4408c92c899833f4c11e909f25323f224a2c945128f41847de848f20d525161f18fc10946420a36bc5dd0dad224e9d08c9c8d2b0b34082810d1c9a330406b86950e9e1d54189863d0c760354067874720f21a6438687351c12132c2a8841909d6224c4188947261e25142ce50799c9a4ea4082810d1c9a330406b869506260354067855108321cc42e08893106213cc3988313128e2cf415c82f7158e4f7c4a28a3491270d0c98d88950042007c0d291d68d2b0b34449810d1982035406780d71c9a04143ae874f0eb61d1c3aa831305061a5434c870d0e6a3824265855109d6251c94f859b118a4c8234ad0790d3a1a5439891ad083e0d1459e929ea0f31d3c3a387350aa210642e082b906261d544a38b3d275a4fdc94f489385060c4c66080d5019e035c726810d020a41e434e91ad1062224c8b7c69909e541e6321875d0e9e1d6c3a387350aa210642e08831112622546db916e998341e418b93d5237e3304a15c69d2855330683c8e4d0eaa18ec909863d021a0414a168cc10e1950b63a78e4d0e8e1cd42928e8d167a483aa15c695251541e63aa907922c241e418b8b3d26024aac44a8a23284d41e614186410c86484c726810d020a33069d49079062e3302a14c2b9059a489c2e0925aa75b0bdc15c8e8495871d545618e8505ed4e0621c8cda9c9b1d549d68e4d22c31a643864e4d90c2193472686252856043406b80cf275a224c418841d082a035495d8105016a1d3c8d88b3d27020c4c4a391610a3650a46718ce705962e5a8b0c75d0eb64e34017931905ed224e321834306f622548b08021003e224c92d846d06260692a15c64d050550a69469269047e08ec7725381943228549c08a0aa75b19340868e4d0506132c06a80cf01ae18944308105062613ac9d68831128e4a7c987c59b0c5e4c3a94fc94524b5251e4e48913141a279494f8946928b282c4f1929d12894eb63218db701aa035c0868343112a008400f831327593936430864d0bde1d54314869d1c9a1c3418b92ab112a20c459e94269c9b132c3268861062e4aac7269427a84e3254664929d1725509e22693a1088141e63ae875b1b6e225483c81f0a84b) (q (ReplayFast.packedGroup 6 0x325c9bb85dd1139489e5b8919d2373110c68c84e5169d10de01b8eb1086d45be65c84df165d410e8e690b7093211fc80944378e6603143aa872f086e46e25c5cb8b0a5a32da3d4d25d084110de0628037062e2bd415c8085010617bc301874f0c621d5417782ed275a07840f4810b16f24d2c1db83410b6e18a420685210166468452a9043086e1ea4a164437a19e08ec84740c5818a45bc01b8eb1086d3e2e7e9894707f621d48e44437806e031421b8ec78b6e0d8a21bc4370505219e0c387b7066510de1898037018a36a418b87330faa190c69d8437084222fc2758867096e4952433c74f0eaa13240f0851e90ab219c40f44378bde18a42cf8437018a00dc16783170e661f5438382ab1d8e190c69d84cb09e6489c36688550d1e228c411926907ee3e2a934c43f19e53e2e1fd8f3b1f5615f47c55227912611346644437a44e031401b83170e660c4c3ea84cb09d612dc21b842124ab03d43ae875b021e4e340f88441815e14540d2443788824a7421b4ec79dce42ec7e881ad086f10dc7635227859e1ccc7ead2691fa63f544a3823b106e4a025bfcb85045e2dfa6e2c87502be08ec6e250d787c63d2a0afd181091a4092062c75502be1a64062415f806e3ac40878107010a020c1da87d500ee0a0c399815e90eb122c25188750476403a4a3cfd3128e3f4411d8eb5a532451a705c8751b8b4c3c7e648758916128c7e1415f870a132c155831705720b3c9fb86cd09d20bbc43a815f0c4a10841a28dc5244e3f54a16925a9b8b1d743a7875b27be37149c693510b3600ba0afc74f0e0e470c2cf85851b8a057c7ea925521ae208444b868f239210146378ca11d6a2d0c0b18e0aa4ab42ec7e881ad07fe2e827eacfd324d208ec6da9299093e451a43ac7071dce21d48324e0b8eea382a43ac8751faa407411d8fc6801b06b40a6800d01853f467de8fd104763fd28e4cf691eae08ec7d950d787ee0d2a85dcf5b1e8e08ec7c15065a322426c11d90d69dcf42ec832823b227d21d62d7804309464aa434747d5821600da1d1c0a7082a038a079c875074500de3aa87d51dce132c01b863f01e619349d482cd25123ca442e888d17aa43f621f8bd89e5314949074ee7806e03cc32684cb0c7e4ea416692890a4a0c4c77382f709d20c5c79490fd0aa2483c42e888d16062f445ed8bdf179a4bd45ee50fda41e3dbc5ec843917ad3dbe446885c9e532174446920f16ed3b9e07993890eaa4bfa0afce5506d20094933815e9d8f2e545cd843b1725385e70b8ee69c7738ec5af84cd16cd38ee26f8e3a9d6b4cec9f140c5857e03125c1c18d01de4722062c2f71d0a13b201bc037018a4c9c34c93a90a4a1d545c144ad895a2fb25c1c70d099622c6458920f1be922c69078c96911b213c44688b128452de613d8282911b09a44464ac39e3e3b9411d8ed09163099c6c140c58eaa03143ea484f909e507a446c239283921d67b7904504ce3d3a427c26704d23b1234ec26704d21a7481e47d787ce10041fc8f7c874743f47d482632125093e20083e71f29031626580f3006e4ea41c28707055603ec99386cd05060b34167827304f621741d183bb018a093c76a8ef511623a92127d423113621d492a824e818b466429285a10c9225e41f0840b018a3ad42e485e1110a223444491bd0fae224442791e3158503162d09423047e08f40628f40874700dc9938699059a0ae417784e909964ea42928343075e4d2c6ae8021003e0e8c2a88979a41e32c242ec85d21b2427411c8f2690bb217476b823b1dd1217611f8f28806f1d5401b87d5a2c24c9a01bc0370bde03cc15582cd05720b3c8cc93a10c4a0a0c139864304f62de44bc83e101f620c4206885d17061f5476583911da91f56a1587d521b52e0e7778ae787223bd242ec3930756430c11c885c92f317bc01b82b92742189415580f309961ccc18b872f059a0b3c141864316f209ec07a86030eaa325c9c4811115ce0bb40f9840d06664edc40887b512f23b9c0c38163272a2e0a4bccc970c624d5c11f8979113a2fb25bcc34327612b9e08881f3192e0ccc40887b5276e2b9c7738ec7030a50ac86d81ad16f14ede9178b3aa76322541bd8021096a489c2ce4ec79d8e3b4a277c755275a13ba9d0c03709960c5c8e185b70b020b3c166872f284e20c444a837b003a12d41b493a100fe3a3a93cd3b1199d00de39780f3006e4e243aa82b905da46e638682f6909f3a8474c884f1d3d381e04f8e06a1ab120c24a917ca0b3126c24984812019410e9db903393f6110c4f54f23a09a40f424590429e3712742428f1a9dcf3b9c769823b1e453b1e76c8ec91d2a3aac4538ec69b8b1d743ad8dc49f6f0bdc0b984ec95cf385c7db889b15ce427c8338fc9114e4162573c89b047225e485e8fd7080a2b9a7dbc23d047e40e47db8f412056229c8144e17a06608e411f90d4806f1cbc01b497188862dea44dcf5304723d9201bc2cd006d0e8e3a787550506496c339847509d20bda02fc5b7238500de0799327050603d408881f304f613a436684cb0bde1c1c155873305720b3c02f862924f217bc31483e123320a0c07a8111040e09ec32182731b4a4e2426580fb0e9e00dc1d78357081a4d0c059852112e2194c2cd802f02260e8ca1890db285641e43eace170f361e8c8dc87d511362a6c78854319d2a3b6476a8ec31d9a) (ReplayFast.packedGroup 6 0xffc1fe8f84a7c70fa41fd905ea7a70fec2009148a6930fec2009144a217165c2c4862ca1d74d240614fad8842444c2144f7f87f23eb2725c21b1f7a442c1568ff89ae716ac2d285af2329088e2d28d72818300f411193d301811bbe20083f91efd111e01e8269088d093e1278fa907d245aa1e2c3c50ddd373613e82829abf085c13e45bf9ed643ac83482631f09016602c85bf06c1139e6af84e71b99357e3ae874b0662392c6af8eb127f1392e6ab823d1c954ec6167809a9f5b0fec1fb8faca26704849994ff79fee406489d848d22f13fde7fb8499090644ca706c4e502ca476a6f0cba10a8a341a6b4ce7d1bc238347008d689c1b015411e8e0ca753084404b87809c07016470153a1841e50ba993c01d264d4e7e1ce80549cfb015442fc23b00151ce63b48e7c8e6f195423545038a624a42261c6bf098512c639c873708b612c4281885790be215a9cac3310c861d82968c1fb25a10b6e16d8158a6ef15449a8419d834206729afd35f076d4dc61dd84f2a6bf4d7c413419d833a00ba223c44723c54bee0d192fa8dff1bec37f859ca6cb00640158156a6bf01341df4845908a20aa9acc64d0ec1214642888a2906b210c41a53578efa194299dc77d0d7e1b9a97ac06f25e94c9e00a8086a647029c06f5321882218aa987c1c5269d4bfe0628156a5eb0ec404650cd86820d5486643d18bca0f42966d35926ca11146634fe5865e1b043b04fbd9f7a0acc1578fe487333dfc7c4838b1f4d0e36966839907194b3676a8ec907163b2a963c30b26bd3ef67de82b1209d19a633686690ec14ab636187610cda1322954c48720c107de0fa81f7151522d645a8300a533211440f52898cc619843b047118dd614c4388525581de4b1a0d8c1b10f7a203c19952498d7a1aec2ce52278bea1e5a8edc07b0f6f4e4c3db92be866f05943588771066e20443da885911521f7c9cf848f0da912ce0b284d909651bce37b86f30e9a13a438686971cba0dcc07251c98ef21cd28d9cf2d05623d128d8c2070e66072a8cec6910e1944a63bd865090ab1afc263454f8942475442a854ea22717cc1ef510986f64c6c7c5c5d10ec13c7621284210b6e46b2701c5bf235937d65d586f726461cd26d8c485093a46026ccd25d04f9357698a82ec80e301c41be4d218cca11ca4b3c96712d200ba67cc5810b16189a615c25f04f930562fd83d6978717c43134bbb8e9e2e363a1865084eb05cc70191ca829f09d495f4149829e00140a44461867e0f3c41e8791002211843e54b838232045c8844b6f8a7e149c5c6456b894615aa3cec79d00052d862938d20928f16cc8d842c985924922462c6c3118922c60b68bc28faf1bfc5dd47d5868646ca3ddc2130f75073e60a81cf1b311a763eb912889df184c8ed834a88db16148e140378eaa13bc3ea9161062e00da062c017003e023201bc0370d3a28546d488b12752031431e8d3b0eaa13ac2368551117e108c1a0804d011a18bc00f8c2a88db00dc34e8da9018a4c2c50a88b1059a4ea431e8d3b0eaa156c78e846f068e12dc2368c2b1aba4a2a277c7d509dd1cee83a826521d913be062863f11624a249d48525059a1a743aa84ef26424eb40b08b690e751a76062869d11624ea4292863f25120b343aa87d522c24c849d681610e7624ae8ce894716c11f265b787c912552dbe27284d50fa1251e27292ac8e770c4c079873b241e4fa45e88bc717b21dbc1938b828e77483c5f1469d85a200dc06288b1021e041c08582cd076a357426593a90a4a18fc94482cf01060e1418b831305724fdc36684e905de444c34e855108460d144a388be8d3b1a745b7920f254e28d234ec63f0c8a1a746fa8f8b19f21cec9858947804e28d234ec69d241e328234ecfd3128e1a7443a881d02be1e1c2e585a50bc11a767e9894710ea47245ba869d214133e689483f91ed522c632680c48e7725d451d89f1123a263c51289d5129e07f407780bf0e751f0e58584e317d5031616880370f8610dc45887c3006e013406293a90eaa023400f806d26421c34615c04d06be0d8c2a885851b6122c614180c5006e1f0c21b86430c824ea429282cd0eaa30ac6ae916119f222c2615c0370f8636a408780c5244e30ac046522786260c5c9d4875d0eb6008c010801f00d650a428581a498571f0c27580c5059a357401b810b0c861904189831727521d5400c801b2852167425b8c2b24aa108a8c5cb0b09ae301a586c4cd09be2c3247ec59d11fa135c4bb4b7988264b324bcd18b212608ec86947c38eaa25e401b9161018a4ea4166831706264eb40858b790eaa458429287c29ed73dac134826720793dae7b582651e8d1f0e91380f30f852fe65f8844317f14a362fb83d6a4d34274a0d8fb0a25349a41f483fb225149a67c283e31f3525e606293f70d320ae401b82ef09d20b341da8d5d09964ea4141810b01ea020c087897922271d743ad938d27be142c9b849798e9e14943aa867312f215442118345117e009c92d4df588020fe485d47c3a41e352c3e14cf985ee2da464bd113239511262288449087e33e250ac01900420232449c23b02bd177e2218a14818b0c5c062443780de2252062caf50eaa031421b916105ee00dc30180770e660ae41678d9d011a22540268ac716d2224c318875505da37d49bb81610bbe3854946889d16bd224e57a86311126)))) (q (q (ReplayFast.packedGroup 6 0x15747f68a8514ce149c16a8341068a3fce06b84230c06220c3b492a1252a4d727f6c44511e13e4e1a083431ffe122c7f6492d827e24b2609c343068a0d1c800842b1ff530262518f93038a400254ac603261929d62d2857d0b924a0a52bc4451411288e21f84511491286e3b787dc8113022415b49f186860d1c35889f0942702344184a0da4464e42501c1650fbd27f62cc85870b2a163c1a183470d621acc3e88c1d120d27e61a28347142527d61f085870b2a0d041a2862d28b526c61a183471362307451f490f86860d1c0b28163121d27c6359890e92a30d0c1a386b10d6625424e2c6391811250e16a894325460adc01489c493db110c50449e586820d0c085883089c30e9c88d42d593da2794265945109c227c416a84e5143527c61a08343076e244a270c4e309965144270892c93cb295c2cc85870b2a163c4f249ed899a511c48e49e589be1f424e2ccf701e51a8e0f3876087d701142d983eb0d462a524d5d32f131d20ce1c3842b286220cc1e34969870e0e748ab494392860e1415b8023003602324a1c029005a008c00d896705ab0d041a183b685a71da470242b786820d0c5118969056e4dfc4a182d521a208e4169909085ab08fc11e82d52061250e9bf8ee51e3e08ec76882d58b0e48ac16a894314190b4e1698a0c92d30d0477f8341227208fc9519062856f4dfc1a0899d13560adc4b49062856f4dfc4e283471356421415b848b14190ade4d58347210a267444189e5056e1fe440892be93cb123450649c5a6fe26744b4c21d12d126ae2c3801b234d26161a08345068e448c245916292870d041a390b7227a245e80d848d22f5243e4e08c1d14e9220ea26888314064cbc4c2832b005a008c014834100360d144f6928f01de245c4e289f913fe250c0fd89fd13ca108c4fa80b5135627c4979890e93ff27a401483410aae035c7d649e593f2279443689fe93f3220c5018023003600b4014944d251e245c4f489f9068214942968fad01ae250a4ffc90f09ae0594011801b005a00a49478917138a220c50189e913f215cc25889f093cb008c00d802d00524a3c48b89c5265e26144f680ef065627943c949c59106280c4f489f9031e06444a18315138927a62a88c3c93cb059448749658c46304a46ac4cb2085220e4f2860306820d144b288d51106108c9534965888a27b2441c9e51106250c06b896513d1279695387691106250c4ff834106860d144f6843f088a279446a80d7084214944f88715117621cc1db890f099607fc7344c1386820d1420f49ab86860d1c60e89ab02c6243a4ffc345068e1bb4a2548839ffa304c4ff8765289e4cbc4c2832b068a0d1c0fd85451fe615cc436887311064ed4a254ffda65e261431c89ec9fe713944874c138a8a07ec3b48345068e27c460992fb138a06347f989f5099a15cc43787bd25b93fce35f911f09d2279421f89ec982727c42a281a70e0e00b41a0801b068627e42ae8c1313ea1afc88f890f02ae13a409f8ffd1fe60e1c4f24c138a8a07ec3b484cd18264cb42b9545ba37e1a724fec62313f94cbe4f6944d04fe27f622189fc884f0d041a280d70aae109a6c1c60d10b9284e49292fb121527261a2834713924bec509489b9136360a979d2f3265d516630693aea8af1ff49c347738ede1dcc540545594a210e45194951927630744a84c3d868a0d1c61e52dda5ba243aa29c4e928a31afc88f49658c222592a27c343068e1acc35889ab183a27d2a26c9ed088a2352a25c9c50dd64bec4fc535383324d4aa24c5470a5e29faa23c4e509ae511c53386bf14ad26d61a1834702c605944da54478996135c88f8a56936b26d460e8a56a88b19b4239544389d24cea45bc8b70395510600b801503760692393c7270e3a1d8294cd29908ad50fe14982f8976b174436593f48a8714a42a1853b17693ef62e886bf27e9392e7de8e4aa87b16d4373540986860dcca0490168bdf17bc2f88760992f13940b193928e731b2c64b46858d0a137c39c46658cca1a9a7f4d01b1f8a0abc7f447398a7a1ce2a1dcbb7197237e469c5429a8523f12a1cc5070ab94f061fc83e720bd4bde2c193c09ccf1ae40b28e6725ed04be742812f239550de3328478928f40144a390690b42419a8f9c6910d2e167207bc33101ee02bc0f844af82ca135c0c391f3095d50d67fc84931fe550ce2e886bf070550c61fd803f069d4d269a48fb126920fe47c1542fa1621b4c854518d8d820bb280bc6bf09890b4e169901705aa463280bc4970946405a8c6d025093246329edc41527b550ae07883da88e30d0c1b9816d08e14c7e32b828e88e31314238859ca55f0f8c1fd8f949e1f13640b28e670965135626a81651e1e12ca1acc35f06b20d720a4d2af02913a163658e849c97392c83553138a0e4d6a2ffc0b10bfe0972699c66908f134a626786d8962f160c2c986a68d6f159c98f42e1817e0b8235ac8030a8a1bb40c69313276a4ebc9038d290d6a1adc69944c189820e0a154c30505512c5658b8b14a85350a42508495212950a684d849b211d509e3b5818f0a720b8214bc6c505da0a5c17c541f847a1b6244dc23f113550766d185d71bdd506e2c0858d0d4d4b1612c80a925894f4e2848472888f16b42234f87a7a63ed41fc8f86a7f30ed499c491793d2279c0174915922e245401753f7830a4cde0fe9336a7d3) (ReplayFast.packedGroup 6 0x10ac0ab8ffe8a8f116c130842705c216642c3869f031a0d0c1a2834722a610ac388445b884e06bc33e85310946122c016801b14a2055c6094261884e14c42cc85870d3e00b41a0801b068e116c2a3848504c1151e016801b068e45f424f81572025116e016801b068e127424584a302ae4032213c2d90a8e1524213935305c216642c3869f035e0d0c1a3853d22ba45f4215863308b6290a2a4c341068a28cc21080d711ea11145284427831a06bc33e842713c1151e29881af0a4a152433e84a30a8d152617085990b0e1a7c0d782d506860d1c2a4917b22a610ac27684a50c6515262a4853105c216642c3869f091a1dcc1a1842b038e3ffa2a4c2d9031a0d141a386808a630b640c68345068e153429886810a620b840d7834106860d1c3de867d0a92205c88a45498cfa14942a447bd8b32161c34f8341068e44d41a2834324be1dce521845b035e18ce52889b10c66246a298c54d26a6109c298454d85c216642c3869f035e0d041a1854d0ee614c43de867d12be494c2999119102f10ac52847bd86820d1c8a1913509ee25542a592528a6316642c3869f031a06bc1a089e113b619f429891428ee716642c3869f031a06bc1a08343068a0d1c97d89e113a219f492f454d8b32161c34f81af005a0d0400d83470a9a44d433e895f02ae24c409f8fee8a9b16642c3869f031a0d041a18345068e153492f87118aba4bec4e8454d85c216642c3869f035e00b400d867d091e29440ab892c85c316642c3869f035e0d041a2834705c24484895867d090e1526247854785aa24c447681ff121e4ad2170c5990b0e1a7c16c818d068a0d1c2a382e122ce12142a4854d0d03154c97d89cc8a9b16642c3869f068a0b842a3834722ce12142a4848d201207141a1914f1cda0b548b683410ab2108c30181af06860d1c2768c1d0a9a06bc3b28681120e26ec0ff8711252a46d2340c1af0eca06343598633123627e421788bd0e2118ce3598a8e8a9b0b5449889c10ede07fc45642e18a8e16642c3869f035e0b541a18345068e19f4340849d130a122c2a4914b05c20e1ca18893109da206c2528c1d11da1e0c4e08871240a515a2a3c02d00360d141a385470916128c0ab90008a8f16642c3869f005a006c1a2834722ce12340ab900885c30d141a3848b18110b6617082d90a8e16642c3869f07c206340d78341068a0d1c2a692fb0ab251542a4867d07c6450a16cc3e1031a0d141a382d90a9a4bec18a855a8a9b10e44e8452f87f6122c7ce42d986820d1492b852f07c2063421c89d105b20f8c3198f8085b310e40c689d10a5e0b84016801b05b20c540ab454986820d141a3912522ca122c8b8452f85c20634292852f0a92151c61e89db062a25522a3c3e10a9a151c43b895e8c670c548df453786860d1c4ec8c1d134d0b864ba81af11061dc43198a6b068e0d140c689d525f6296c1708315129d0b860c7853705c118ce31987070f7918ce0c689d5129e109e18882f8831b205c0d78765031a23042a0842705aa220c9d792952541109e308897484c3055c940418d831a21ba0e6c1cd116906363199353102e0b54130818d14b614ac213418d835e205c2cc8587031a1a7c1a08345068e19f429e928103861082130d353102e16642c3818d0d3e0bec0d780290b2a289451487730cfa22ec997826113124404123896c8c67149431948c1835e205c44188bb8dda081446045038c6a215c28148778a4a4d4ca244817831a22ec4af881726a6154ca2a4817831a29fc45d895f11d206bc4f88a6b064e1dbc29388ed10da21dc43f88e1102e4afc99748e191c2265a476d1b503fe24c2474c345068e1ba4378857f14fd238631c8a509177069c437c18d05f60c7a3dec1a713e915363de854d0a9229aa3deca330a962892319c2d5084f483c441418d9106063461e852511d90b661a08345068e44948b2848d200506360d782d90c661dbc16a8341068a1ef45148623148611144748423084e107c05a89550a4a063496847bd8872290a319c633110623b43b9c5270a522892319c2d90c4606bc16a8341068a18cc3b9894f143614b443787bd084602d472d47738c460d041a287728c67188c1a083450c661dce2ab841e8c67149c0d7876f0de20c9c16a863312a2252c907932f126e18e443f886d236a07fc47c463385aa22ea16cc1af0ee60b643198a6314f2149c47088ed265e264c31c8a4891db0b5490748e186860d1c5b08a6f183a26f435986f10a4e0c9c16a8d5110fe256443691b5040627fc476463385b218cc2218a428c6b116c73d463385aa238431986351476262c293920f265d23863b9845511c2110c19381af05aa28ec5b089b10d6635444ff894a91c3110c47048bba53a220a16cc2d90872110c51642d99492113451041af835e28bc21c8a4c835f06bc5408443149906be16a8341068a0d1c0d792fb13d22774542876905b2154c4ad81fb031a3a2c70286031ff50b660d789e9150a1da41a3834525f6277416a834126a6256c0fd82d91d1506be5268a6705aa00a41a0834514f6149c0d78965150a1da43758fad083e180c7c988bb10e64a1c222895b01ae23c27c9c7690e2925964b281af94f63fb42ab81af12b524b62158f92835f299c29382d5035e4a8444141af831e07ec533852710de1ef4496862306820d140d78ffb816a108a7f6ca7b149a)) (q (ReplayFast.packedGroup 6 0x20543e081f9241e110c2658a411496376c16a8a4f0d3250b40a2899e83672524221895682cf08540b380b50216035c0d985999c2e163e2c789530a4e25322c7c52d0a7e29620d9c525206606cc4ab8a77031e1e7a0d9d2bf102a110c3e08949036629020b3c603004e165c0aa83df084610942cc80f51abe059c2c745cd806e0c620b3c589003246b40aa80f51abe1d542cd8077021e0ec472e85cd0aae180c0aa8d5f0eb61d1c3aa8331042a085c0b381bb14aa07c4079816112c623ec70a897a8b9b055407a8d5f0aba00dc39882d505f1166630180270b2e0f7c2c480190b32109421191ad076a055407a8d5f0b1f0444103858f0aba00dc1784599899602d406b85992766173422189488b9b1dd42e684431481173626593968b3327ec4a08e1113ed165608593c3084514069b2859b0056499c4a089ef121a27cc28089f682cf166c2c481670dcd163e10c821703b2076c6ae45878432085c0f081e31ab9140e10c821703ae076c187874f1abd13462818a371232134451e4573842a153644d90db1d2915260f4827c8a8f239c04588d08a6f215c9484503949e26bc51b8a3d139e290435c85028a0304fc3df415582aa24d44c18501253a2632280c53711fd055647f8547062e25fc4c18549066620443da82190eee263426f814305c205544c881630a01151e4ca8547130515264c181fd11fd151e47f9379131914de26f898c8a033a144c0448b8ece5162045c1a30115116e320827c871b00b436082f0868f0a6c187434583221bc4180826f0fce201a1a1ccfb088634921a0c23d047e40c2194c01b0efa44b2170c4d714050b668f6834e85ab1d543a386e6856f1af42e941afa16e473446a8916830b1dac389919682bf17349d0408b8432085c381830e8113148c28e86f70ac501f63e783328037022403e8883011607fc00d82d5257e02242218811035e482c51f408b8036110c48d4089803611444f640798b5e0d42014c48b02bd008e6608eb2803701e401480230036220c0d782e104fe0b5410292bf10221ed43fe808913724bac48340898b32161c2ca858f01121f448fe890081130b54992401b8046006c014888308b626b446b827f1412261c0778639045e09dc3f4880d1031008e0118a23142d008e01489bd00f20b540d78a6f12521ae40b493930f621ed43fd881100460b9200dc0fb24ea006a011c22f13262064997401ba4fa295c00d802301f6022c16c407980ee49f403c407d80ee49f203cc07d00520d0c0c28a17122626b413f8079130e08bc04490c3047e4a8c8164089805226b450b827f130e08bc5048345056e4f942d28088856f0d041a2842b2169022611780890d9a17242f0888524aa1e0c3f68d630651061603b82d880fb14dc03e8912805b1df437340298112006c177888306860d1c60e82d50046151c04682b70dc615240fe802914de285c0b2807f10cd00a600d8023011a0d041a1802910622672014c5870036469c44183410686061413f838d106200a42ca825d03fa00b4011801b068a0d1c5088967130e2824a118165043a091c19989c9102a203464787e924aa08f4844850120fd0e360fe82d505b228440b28866830b220c0fe85870036469c16a83410686153440887b50a6e061c0c2816514220e341598dba8a9b220c0fe83328a93006c0118547011a0d041a188311225151e044888305de0d0c1a38c1d05aa151c48e91f1241e24c42928527187a24922a3c34106860eec0fe82d500ee0ccc40887b5030a061c0b289b50286268203ec07d119914de03f807b11ad14c635c863488b7008c1a0801b0686284a170c341068649d41dd42d986820d0c4184261983a13aa0d7d453011106364278d9482af1da42b94089868e0d140c692fb05c202240ff81af0ede0b54016834100360d0c1308157129e25442a391b510e21ed43fe88a90db21b5485b84ed183a24ec9c3823d192d09860c6831504c10636170808903fe06bc13082d9031a0b544ea89cd127e116c4f489db0a4e46d443887b50306050c18b899885c306bc3b78089031a0b844ea8feb08b702240c6816302ca14da170c347068a4bec170845b05aa296c296920e85c30d1c1a292fb035e1dbc04482d5265e116c1708a5b136a263c92c80ef1475116e0d7876f01120b541a08343256601dc9b882b68113022422d853104c206bc1a08343068a15241dd85dd1252188c08584228a9324740d7876f05aa14c422d826113fe23e49438871115227f436c4531831a242c130831504c2116c4f485310a8e296c296894e8a8f149c29f89548a63098422d89e9035e14c42a382d50ede46d49438203119d151e0d782d514b6286c4a74531831a242c43888a9035e0b543b789fd0daa24740d7868312060c4c130408985b200b40118029003624542988261011227b450b86230a8d0226044854904c2188c511454986820d144f284228a8f00a42ca85470c7e13cc12e89428a8f44a41304531811209844ff845b85b200b4011802900362452044c2d50046006c2798088884f19ec33b8d4e85c30c9419589aa84c30b640c681af05aa0d041a2834704c228944ea8a6b25f61d9452d8a3b05c2253c2ae8421016a4e5a170c347068a4bec52d852b05aa0d042228ff311c909862988547091a116c130842705c216642c3869f031a00b400d8343068a0d1c2ae92fb13a2) (q (ReplayFast.packedGroup 6 0x176c98645d5921223dc4868313011607e449789230a72376a280c145048e09cc140828302d2132c03b83a30626022c19588f7125e248c48681f90a72509c1338dda865705141398281050601dc0b484cb0656086428086cd05ee17540b0816505da28f453989f314da1aac31c876b1bfa48a22eac14506561fb43db86b1140227dc4a089eb0baa1d940c781f51389140603b84cb0ac21edc2ae85008fdb29cc71589f28ac3058c0b28a7105de26da1d1c9d71212270c136c1650f6d07b610c8e8505e209b410c8e850ace051413982d105060a0417b81690efa1afca218a150b3200dc9748a1502d2085400c8e170b1e1bdc2b0867b0e6a07740f68521074604422ccc215063e022c2ae859884db0864742814504e60b4413682828d4726dc48284d7241d1a7e421845684db4cec17b4169841608643f68e8509da00ac2cd82190fda3a14933820b14aa1624136869f02d2051410a82170d4642548489031208a415c84285a30462092412382f9055600c2351c145042e0be418886a3048e42a411d90fa8fdb082c17b46f18de2108a3f5ce8505ed1a167aa863384763d9a180c2151b8a3f4a105c63302160c0400c82070056082c0e582cf02b5134601f834c841714942a3826d0efa166c2c484d10622082c353874f071a194426586030fd6483c500899b0d0a24323f5d20f13dd13461368633004200640468207028a00ac18d82ef05a2510c0ba84d1045e041c3f544d189a226ca3f5cd57171207c2268c9bf13524de44824301831607840cb81990c6a05a401080190c66023413686a3028a091c2cd85970e0a2d34168944309a24c743f587e9100a203418092bf0dda2802351c90913be270c9bc89d28cf70794351463382d2081c01082150b22085c3f688070c66035c6d29389111a217431a82f105a20b3ca2181cb07064e7231ac219231918ce1368169100e1df40a28219042a009c2cb821722160f6c42e8651111a1d3c0db81c9061e4b9470b86350cf618cc9b68a26900f1fb410c82f71d0a164401083830ff713b41df47ed84da05141958219004216443f682f705f23a14188838116d213c478489e3143a281c50c8a0f138e1dc495f863915911fb6103826d0b12164400c877d0fda044497192b113c62874488937914151fb61368021042a162400c81c901ae385c1b0910b0ca2225433d883114090b4e0fd82d287d712141f547d18b5620ca3e7c87d25991f2613d8772868f066c1a344c18ba213023dfc66d27a50aa609582a8844716cc11147bd883a35623d8c6bb23391e7e05292c681f3006c139814501f1003601d800c8ee717e48ef476f870a47ea389c49b21a91c463b880c68de310a4340c55307bd19ee21c8541149d18d6500854113cd05a60b48635257e258a31ac14504323a144b0822f08ab20343f4925512dd05a622a814512ee258411781690d72258c95f8e49102111564b1826d257e20544398681040a25f4734897284db05142cd82190056009c2cb826d08aa19ec123896312de18e40778277045e25847428681241e149421c863512d51a0600d82191d0a166c2c485970b2223f233dc45504320c540a289c3139e18e40778277045e269474283150b3600ac01385970c66155c31ac62301ae18d4212426d828a09cc140814504da258c0a7896e84db0c5c33d8145042a085c10e9027045e081c3bd859b043200ac0108215004e165c2c8821704da26a44f58e85070640fc21590410c6b18d41ef426d84320c540a2859b00564afc969880d101e1fa43f2931d04da09ac4e78a1f135e180c05a936d0aae3a145208bab033237d445b467b828a266c0a7899e8cb7051452c89ef26da25ca31ad267175518ce4e78439139518c610a8217208e15a48224277a57e486413b41cd8dda1dac9d781cd2619176e2a2852b12a5175637486eb0dda49c22a3c20503fe243222ac14504e60a020bfce8509d905562cd82190b12165c2c88e8505de1f220a2c155028a18fc13f817f11be234c21c82050eee236c22a877d0ca206cc30188f32452203c45085470a7a238a22ac27f0c7e11542ea88f28a8f4ebc6ed85468bab09fc469820511de4afc40a887311c6161e26e8e6888ab237c21c81b311b505fe10b8155028a18fc13e81e903b6078c073827f004200642278453088a287c4b78a07010e05fa0d9c77b266905fe4f5821902fe3a141768a3d0d82292c706891882ff27ac4d78919103220543d388110f6a1ddc101807b192e058c3548103149605fc8ed8949016a1df4328813309960f0420b81ca828b05140d98a1f088628aa0d9c44d0872291a0b3c90d09ae27ca0a2c145036611540b341b3828a23ac2228a4682cf110c46f4145828a059c045831f01ae081c2a9819903960b3c2ea4167828a15440aa80f51abe00dc045831901ae081c0cc85d4828b40cc0aa80f51abe1d3c0b381450416035c10380270b2e0f7c2c481b30a4a109431380370baa161c17845d580560064432420b8432085c57841b382aa03d46af863102ce06cc3ba832507c2082c1028443257e22744648a41139e205440685d50bb60644378880b100621fc97782ff0602196c70385ed262d06ce53b92bf102a21cc4938adb285905160aa80f51abe40cc2c781b303f218cc53b92bf1bb6205454187c1006e268c0a28a5e8c6707e40aa80f51abe18c444e85dd25b6) (ReplayFast.packedGroup 6 0x100c29281df03ce2ffc46681cb01ae111455448cd97b604cc2b38c07257e20443da82e11615232629e8527183515be2b785270a56346c2228aea8adf159446084450add2306572853d15e5228e2b293bb1a29175e6ea84f71bb1100e20188a289ff0c9c0778ea3260d100e20183171181100e2b28403119222ec4518525119a175c4658dcf119e13fc6ec8e51163248742428deb1b8e35e41338bf2919f159c2b291a3161e3484a0e48cb83be079c1128bb90395175e45184030a4a1d443a48565163a18dc4658dd50e6a469495c8dd90bae368a466c8cd0a4e08745fb48cd843a2fca465c1df03ce218496081ca9193313c2938c4c9183100c2b288ba89ff15946ec8dcf09fe375245ed225168a137c67f48bb917614f42938d0e916b22d45d3852b174522ee683852b1a0122d629685451a1d22b673c82b31bb1175e27b84891a010abe2eb8dbf1b460abc6d545d78bae38fc1568dee9147100c2b28405880a14fc66144059746149c5d0440388060f9420244039ca2100a202c40507ee390a202c40507fe21846c5489d8ce61152441c5a30b4e37ba204c6550cae39145878e2e880b0ff41f28e6a8807159490e8b1d0806393c2048d848807100c2028d9a91032a54328487f8d7239ea43ec64f26b121de30d862108a91a662b280370d321de437b87350ec221be30e86250c61051e26b8443028d21b6265886d08862d7c6e484cd202e2d9a436c4cb169e133426e8b51202e2d5a433c04726791a6e34d869308a9219666e84e51665215e08c848d08d120ce37b8dfa89b3136477c47bb8aa606643dd4819915e1b9a40bcb0d2315201e2a980d107aa1082402c07311011fb60c981ca8f77081c949433580c2493a0c4c18f2586062419a476ba80a0dba235c11908d51a2e375852b10fe21b40ab444b8b5e1a2c9f788a3089630da38bc0cf02211bfe02b93c68de7173c7c545378a6e14c200dc01b23e51a8e00d86fe833b006c0ce4195803606520c9c01b0325196e00d86f28c63006c924462f80364d8a2efc01b2731175600d8a348b3b006c96a45998036496a2c7c01b267d15ce00d92a48ac3006c945454f803648c22a3c01b2435039600d80e48a03006c8d044af803618ba017c01b005d115600d859c87470cd49848716865710447094301a3663d5a0b4c66d0a1211ea0aac14504e60a040188155028a09cc141896302d224cc0fc8455066509262ee8df284830ce4a18803f2591082e2ef8a0682ab082c0188219028a08bc4b08e8512ee23ec0b282ef12c625ec0aa81fd0f6e1ac411e8de4846309941348f5882f705ec3fa41ed9e82099c813417b908e115a0b3c1170cae1eea045d0af04c63d9a018c14504e608540f6832b048e082c141828102d200c413282630baa059c44d808b0626275c26b83a281170cac018826304ca059c0a2827305020a0c0b4831f0116163c2ae8fab04763d8a0b3c14504e60a041418169042a009c00c80e302162174311859880630514139828106020a0c0b4820b05a20cac0f682150062042c0b382f702aa42441a08ed082cf05141398281050605a4013801901c60b540d985608063151c16882cf028a091c1248215006205540b382f70a020ccc3be86e7045e20443558f410fb61ff4133824105ca05ec2ea40318a8e0aac0a28219042a085c07990912062415c7e290950c060d0411881170b46195c2ea87bb00620cec25788ca84170514139820b0501140648284d7136d0cae01080190ed6021c195820b828a09cc2b9828304160be2195c301028a086410a82170656409c824903b208a08bc16782d11f72117c826432b86020064010876b010e0cac29282ab011a0e1408581ed028a085c10f82cf05a21404117823b21f6055435181668a03086410b90ad215242c47ac942f1f9e428c24d865704d2491c85790a50e66105c885432b8ed6042c0a28273042e196c31882cf050605a4195856921510cae0a28217045e08ec87d8fe11ee205540d68938860307b40a282730042085401382170032132c1418281077a05a42b982cf0a02508c3b5810b011a0ed4195831f07461c1c3bd8037036619441b48733060213d432d87ed100a08ec7dc8f43207a413492b81ad0a9d201610c8217214a42c47ac8fcf114e428a3f6c219042e43a47f090df1ee2229c882465b842a085c87f90ab0476411a180c59b0056085c23d865b0b1e0c04873432b828a09cc14082830032008404683b5021605a42b9802b004e165c17d831301160cac2ea892f0c0618441ef842312291dae10b82150bb7508c83c8ec48ae7006c0a282730506166c10c858905e20be418c83210d8247a417681eb19ad14060a2827305020a0c0b48027003214040718573063e164601b81b28ae714041898561828a09cc140810b050605a42cc4501828a091c1398281050605a426581ed042a140413282630baa226c2b983a30626022c1954501859e0514123827305020a0c0b481ed042a085c28091990ae6223442e864d271236942ea876b0626022c8858561082e385c2ed895d0a5a29f22b0c219042e0c3c3a682ed05ee1b3410a82cf05560ef40a280210b2215844d4822f206a40a4815903915da0e0c5b28d408ed70c7c49e81b3017e272a2b0c1fd059e0ef4265859b043200ac10a82170626022c187847b0e9a1ba417682f70d9a15843db8cc114d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x362c6c685711b0d11ae0408e7f1cca111c6c842db82020fec3ca40fd80c635a42b280fc83bf37648d18da28017077c02a82db001511a626684df166d100e64d84d716490fbe67084d716690d4600e930e85fb16bc29941ef859a0c820efc0511d7a1d6c0f7874903be19440888286855f483c621422586720cec72041eb81260972040c08105564b9c04082ab0eb607bc3a481df0ca20a1c1128e010221020615580631ad24adc0f58081055e0bf473e8def1b460d4436680551106100c02e8119091e351c115839108d20fbc6e7446980c635a45488cd508563752201c6cd091e018c6b481ef03be100c6e79403076a2a446bc8d55022215bc6ea4403870a017408c848f1a8e08ac1f7c57d1036208440e884b112e1e1c23584690d0e178425487670dd6018c32386491dd50d4693781ea85fb07ac1f783510f1a2e2402a823d05f90fbe0f58dd11b861e341f7805486a302046d782b31cc10bf60408d710566354a145c7490ace1d5c373892a83d70aac0318d69256e119c5c4874901021d5c3738055047637bc6ee86d30102175c4568def091e05e46ee40818556018c6b491a505fa1cc42ec8e7d051619640f58055171201741148dd91bba373c24680430b4a0d4440d881d0f061e1c2018dd105b6501c2c0858b07961b342f086450c9202046f541eb83d639f41148dca8cb3018c6b4873105fa07ac155875b0e92159c07585bb0d4e105c02a86670ca238f471b83a58c9238ea145ce7d00c635a439881eb05560e1414585bb1c061a9c3338dca8517018c6b482fd074a01541c283a105150e9673e80631ad20bf46ee8e4700ce01541d28d668c2b4bdc04045d980c635a41f984668baf11648d291a3055d07ae14482ab03d61d5c2bac2ed05e10eb61ca83ac8adf04046c945338562430227dcdd92816368a1d6c4a7080620b49e4428b8516159c7238e41075a37c46b04149808605221a6c043029a49041a64403894e4812157c5650ace0abc79088ad1b6508ae32a86570456376217fc5e50bce375458c8dc684a3159c2b28e3d1e4239da115cb0f1b95018e128822b00c62e2402a8567047a24ac6b3422b80c608ac5c480550ace019c11d892b1bb9018e115853300ce018c17f86cd1712015402e84fb08060f8411d8ddd1b9e0e842d2834b103a1e1c2f0872f0c9237aa299c2ff04561a5c5c480551d6e0b6a27dc22b09f601545c4870905b513ee02a8b89047608ac033825109f50b6e32c83ee84a349bc371822a80c708ac128848900c60b6c23344939c6610ac71842518456469403182511c8a127c249425184564694031825109270b6c6d94251845616ec0318493234a100c12893c51aca14cc6c6840f00a6398c8d6842b075e395a299c1ef03be159405a81ad020204442938a9c84570bfc29287510e92159c2b287350456444c30a802508ea14cc2b78e79090a394a2b7c487119914ce3a487510a4a0bfc39a84030c46228c03187490ea2149417f87350806188c29681e685ff018c29982ff16a514ce293856508fb14fc29e8bc08457018c115856f092610ac23e85270a7e159421f8b98892715d429984928adf39bc243856e8927159429f8bac88fb124c243847d090a398474083af1ca515be73191a30add124e2eb8493093a15bc8d18e711cae0ebc72245d79cf2202473045758aca149c5d6456f8942119a115c06305fe08ac5a942ff80c615942a28de88457100c311822b0a5a228a115c4030c46018c0f3cbb708862ea2031c4030a4a077c0f388d30396035c2ec80630456238c2ba806305fe39bc46d84030a4a079c0ef88d303960364159811d1ba90bfe201852503ce077c46981cb00c61d243a893db0e6a15ba031c57511b614940f381df11a6072c8d280630912127c73183c91c89018e29281e703be234c0e588db0bb2100c06b85d711be018c17f8407957a111465540638a4a079c0ef88d30396018c2ba85d91baa101c2c185930d4a15a43718ddc8baf14940f381df11a6072c03185750bb21c1c58b840711c237522bac6830aea1764201852503ce077c46981cb01ae175c46788e28baf1a0c2ba83c3080614940f381df11a6072c06b85651196175c69e48cb8bb2149446548cf8ace15942399361119d15d646d852503ce077c46981cb091208ac8d280631bb108ae46d822b0ae91a0e47285d9080614940f381df11a6072c06b86830aca149c473821d155d239e29385d90d061594222821d18a92396201852503ce077c46981cb01ae237c47088db0bb2100c29281e703be234c0e580d70d060bfc10e8c4285ff0bfc471cc53088a2ab217fc2ad257e203440182ff11c6111457583151569238e68d8315191523862ec86830aca14ac10e8c5a91bf159469e48db91a6119a2ecc3170bb1235e2b385650226046423a8e788bb3100c29281e703be234c0e5856f81ae15ba115c52503ce077c46981cb0806159c2b284670942122424f8e791ca62c3c23988090456103c20d85d91c7e194c73083851cde3a446b882130676018402a85e50856168402e876a91a72ee40e18133000e39f46bc48d1802a00940ad48cd893a3912341c8cd0aca149c4688bcb11a61a0c5ef48d38ace159460848d1862e2322341c8cd099a1ddc29384030aca23444698c190d062832469c56518021d6c2218c170c464d5a468c8cd0a4e14f42b28c1a919b) (ReplayFast.packedGroup 6 0x16d44578b170cc2198c1d28626825f1b2c0b98275025e00bc2ce819f00c5001e00388048793001c43343ad800e1bca1d2c00710f903de00380f686df001c2f74351800e34ca1a6c0070e4d0d2600393408687001c962432b800e4e5217fc00722650afe00393d684a3001c956422d800e20ba115c00725f907c6003866883bf001c94441c7800e44220e2c0071fc90606003886282f3001c66b4137800e19aa092c0070fa9048e003937c8243001c9c640fd800e163a035c00700d503ae003854e8197001c3804081800e0482033c0070ec1018e00381f080bb001c33480ca80ab1374907404b899a2cb2008c007100a0dfa007d38b1169002e08a81a90299001e0078007001e012c0058055024a3c4a005c0fd001e004419c800b00c635a42b3856500aa119c09285a5038a156c20e804f024639f46ea81df1bd6372c02e865f0f1a13ac2308dd080bb003c00881df08fe3772025c04b00ba002c02380631ad2042c1a8920280bb003c233404b801e35d40258bb91af1012e007804b0bd6366a025c011008a16cc0318d69001e35d48d18d8d069202042b2860307f222cc3cc882104ca225c6c083f3038e2c646cf842324023822004c57b0af20f3c004836e801f004402180631ad201542d2822d001e2094410881f0f5e225c448804b07862c6421680fd171208ec03384a301d605e402e4067802216940058137030247ac74880671bd506060058d7900ce367a09bc00b0bd2019c6e3405d80ba17743698e7f1c3e47846c840eb899603ac756805d80c635a4025842d0022010c02a822d001e20743c385a500ba060404085e10896192432b825081d7012c1e1801100860154116800f1042225c41287af1036212c2d28181001601dc04080ea8097012c5c440eb823219548e787371c121a2442b81f525c205943dc404b8302015400885a500ba010c116800f103a1e1c075804b1cd619242f086cd001608ec6ea8067026e39ba025c0eb0022010c02a822d001e207c448881d0f0e20943d785a500ba060409983490672002c040822b0656178415f804b041e08ec6f58dd105fe184c3c684271bba37bc1f684e5234a13ea195c0550c92217c6f5422b81d600440218055045a003c40d878303020cac32485dd04561d6c3a4865100220d2400587571cbe1e34a03858100ce4834373842306850cae075875b0e921944008804300aa08b4007881d0f0e169402e81810692002c03b85670bc20afc195834d074a483421184d51a110e9602a804b041e060400885a500ba010c116800f103a1e1c2f0881f11220ce400585810b7a501c72f8e610bca109c309434d80220d240058b49084611140858a92865701540c080110b4a0174021822d001e20743c385e100161d6c3a480eb0ca201dc2b38d1d09aa2d5215fc01100860154116800f10361e0c0c0822b81d22e22075c00b057e3ac473e801100860154116800f10361e0c0c08349001602040318d69171203a46e8878d1bba0fb41158def0e5a03ac08c834d034e0b44190422b8022010c02a822d001e208444b80810456368215fc055075a217c6ea422d80aa2e2400883e307f20afc735800b04763ac411642bf80220fec1fc80631ad210b407e8d9a845b00441f183f900c635a42b28deb065637520c0d39f002105e600884a3008602040318d690aca473c1168e0881d701548d28b8904763762008c00b00c635a40c0804d110e004204ecadf19f611145694011879206040318d69074a1064205801108d63c946ee40118022027424083c901d61d243ab80550dce1b4c0bc409d802206040318d69074a102c005936f01d61d6c3a485671cc23a4473784a70856015432886491a3900460c080631ad20e94205841900164dbc07583cd1cc23a446cf8e6f1cf20cec215809923462c3c1e382bf1b7e38fc46b883d0076084c02a801100d202721e6c3c901d61d243ab83cd2346015423386e70da6126c0bc43cd8302018c6b483a5081610640408e771cc6363422383cc879306043c4800a874b0e940c0874901d61d5c24686e70eb6194402a83c90c923a44369934487930e940c0874901d61d5c24686e70eb619442b38b70874b0604246800b00aa01743ad87490ca24dbc07585650aee3a0472c8e711cfe0cec32a86490cf2399458c83c907ae387c6c885e304ce0e92246d3f9001510269f38a9a830301542e38181075b3ac4005428b808e042c112d24b01bd0606005828b1c8e1e3472083ad1c8610ac11280eb1ca6102472785a908c21d6c3a480550ca20e440c0446187ce1794215875b0e920e1402a865100ba192452287cb0ed61e4400483ce875b002c1458e470f1a08940758e530812018c6b48b19085a03f470d8e4f1b0a099c2f3805500ba0e960ae888f10a50d968f1803d27cd0a2e07584cb05150afe2b38a648303192466d40eb81d601545c4800b0476019c6e740eb80c635a48d2800b278a4dbc02693fb0b7603ac44391ad06ca0f841c2805517121b3c02e820f091a001c01d8181057e396473f8e6500d217942d08649013210ac2308d168303002c03b81811cc639dc074842b0e1620aa15fc00b00c635a49b7804d110e01543678567057e0e9472f42bf8016018c6b491a5278a4dbc9fd804d110e16ec1b280550d9e12340038483171202042b384a7075a344c62c82bf092512362b38d911b36)) (q (ReplayFast.packedGroup 6 0x24fe28082f6927b059c827493b857205fa49cc10b1d8517ae0858eda81d303a421585ea926b3b7476f8ee1008a171c91b45ed8bda24d249bc321063e0ae447144ef8b56127438784ee926b027c215940f01d124ce215929916e924c66d4892f8a02217a496cd4d07be13ec8fb919e925322443838612924f3bb41328ec887333b2c1328eee872b08bc6354387870e44741c7913a870f0e6c1c39158816f02dc134838b87320e3c1cd8f7a816f0e541c54079822e01e405b824084eb1b2c39c80cb04e924960798b690d96217a491cac7125524769078c4085b31b2c2764221843e088413482d904723d747ad86591ebd0b6674e8ea11d2e0b6474f4659885619621e3c42b078e20d422b491ba41e30fa0e3c77d0dce1d640e3491984d2424248bcf5304ce412248acde304c63892489cfa12112098c87b458f800e163c03141c78efa1b9c99d81c685770aec742491186f60df42c09400921f089c41d8583002a0f6a485c4f301e5071e3a681c6919b242c19788b506122332486ce8516d1242e197825b068617f4465425984b20c24008490982e61b2c14982ec84b3096c12c858b24c5039630c861f01ca219a2f8c71f0be218b2483c77d0e3e187c34388ec920b05cc091490383921ccc475490195fe23fc907843f165123fe59f8b2515ee509c59c48fd840e0c441a14109808e492c08443c9815a356a084c109079123ee12a830311f31cc417648eb864223ac18f48f7840e0c7a458c0ad04bd11c656e8471116123d63ea86b705d20c3a3b6c2ed052e1d342b988ac8db31db436c448d891a019a479c5cd23ba389a098c2b9059e04c2064c0c90a8a14ac5de46b7865a019c06586b691e31bf4187469f8d3e0d0a477d3670d4a4f7407880628adb15b404d48ed8c621b9a288c30d0a225102475c2b9061d23a62a2936a91cf108c2b148d3a7ba234c34348e58e5e16d4438c36f0c4d061e57a81870f6a21c491c8b8e832b03340ca48b58bfa22d2471c7031bed23865b28e7320e90f4e211842907a6157246fc6571e891c2e0df870a91b700941da86e309d2201c23a85d48793011c6bb83c88983130425e83b68c3b189430e873091af066c0318127061d234e9b387730dd7007437548cf8d4a3e5c45a88cd80c6232e17580669183001c1c148b58616096a459c1f124cd22b6187831e91471eec382488f840e072a1f8c7210dee30541f848878e9a0c1c176475b8e421d6a441c63f04e6051419886190ef621f630f871f10cf1cc4033486386360a7458045cd8b9a0c7a3b5c33100ce1b2c3b5483d907a0eea42fc2ed10af0ae417c485385aa1a6c17848458d361b9a41ec3c109d24d2a417c779038920b631f8273028a0cc43be863100cd20ae26593289013127c22344a3888e128c94048058e9a50f43eac5f10d6f1bf422a43a18d6e1b1c22a42ad9fd20ab48289094872b0e8482e839520cd0e861d0838920e9012e0258b2b09ae32d23e5c3730ba51f1e22787b9888a327a025c4df00950b2e5cb8ceb19ce0b2c67147998b6e1f4a3cac63f04e60514198861f0b651e4646085270a562baa3c6c1ff15111e26129802e8edf10742b1476b86620eb491047678a0e2bea3b2c55108511d8609092668eb71cac0334757838208223a8c309036e0c7a24cc5632872108a24ac499093612548a14749875a0dfa398c6c90d8a1152396cef504ca3b52393c6a30e2b0674290432b8ef209cc0a286dd0656006a385d41301be05d4115470980c61adc0ba47018dba1b84033438ba122418c1c590708de717d422a46eb804a05d2367c72f0e191a9618480ad05b91a7e18480628d131c7c39480668d0f1b7c37280668d07185c2c1920c8cf710fc5d84679806e4792335c3bb09760f02334d1c10d391996251865714e916e62dc8db88cc70b7c14646618b66189a0dcc0a30371197e0cd80628cb316ac1fc92991155191e21f8aba8c23184476483ab20cd18461ce839f1da905e60bc92090ab1002622b88410f0646f400488788c1f49ac7a6460b885617be6c785eb908a115a2f4d299095517665698acf0cfa2b522ebc17500c5171e40e842b0d3d16ce31880ea8b5f077c22a45a9872241da2c7c4bb06f90b6616c80e88afb08ac06f457b8326018a2bcc10d020a018a2bbc5bb0cc915c62b88f550b423d4a2b8c5a70b5a3ec22b7c207032e072a2b5c1e303d204c22b3c5671545147e0ce851e8a371a8c28d45678ede11145f4436584d20d922b2c545087e2dea2a7c5e502cd14ce09b82a488c3118421f846108a2315a235c46b0a663e3c13190ee8a6709941348f6c8a3317ec1ef45178a2e19ea27dc51907bd12a69bd8ab6894f114c57044939596111466f448d8d46017223fc19d07aa02ca156cfe905660ab4888446b9e9241dc133903e88cf411c7a88267213111866248443188d0f762a2852b17310dc60cf819b005d0bf605783dc851f060495541f5840e048a0d4c0f904f901961c383fb0b5e00fc32b833b022e128c8ea82fd056201e440d882103ea491c0d487f1112e0a34147868d02c61bb43b2871524da22849d480650f8d01e62518371248201e2225c4c502da056a223c4470896404c24e8fee889712142438ff8888f4f44810442d801e483a213c0ad00c50fb61f68bed17ce182c5f743f3856615aa1f6c60f199e184467843cf87b60f642fd851e879b) (q (ReplayFast.packedGroup 6 0x224406b80cf082624dc77983df07ba178c30945ef87ce20d421585ef20910206040804e85830b044564393836e0c1418f426b84ba1a0c135860b072608fc11c90c287273c2c11d8ede84d7029410b810d020a0e4c3fa8683279a17fc1228217016a0eec9e082f905ee0c4457a826b0fce1a7c40985df066632521c9c0a5042e043408280fb07261fd42ff8239047e431c32c90bc8727029410b810d020a03ec1c987f580a624fc34f43938bfe0e4c11d8edd07f224d23e8cecd07ce253a1c9cf0112ba3c4212ec3851062014c792817b12be185a0bdc17b04ba09944b1425d9dde0eac876417b82f609944b0417b87262b9a077c0ef1e4a09740bd885c8797167c2d190a105a20f2c5a3478fa2e643641f480e882f709740778f2504fe1dec3be8645111a05ec0f5c1eb0c1741d47658303847a40b20f5c26912e905ee2ff93890e8a02dc07d82f702f607ac7a58e951ea6084e1f3860a83d70b7c19d85ff0e9603ec2a783d10606018401985a10b920be48e382ab059e23f418f82fb08020f1c8298fc12106084c146811702ce1fd42f181eb0f1d16b617d816687a30f4483f454f87a23b320bdc2df27121d2c134821d060616b42ff80fb05f2471c16788fd063e0bec2a7823f1f323ecc79e8f7707ce10ac0bd828c8a9f0cec7528ea11d523a4c74d85c90a9d1a068eb8ecc8cc70b0c4564303860623dc1a1425d81de3c9413f877d009a1f4412e85ff24d21a041da82f705f203cc16f845fa38e0b3c15c86631246098c7da8f3f08be3de2491d0e1220e117c7f146639f96428422f905a84bb1f44077827f0e8a1df405b86450cc6239c17b825d076a248c8ac48e781f60bdc12e83b5158e0ed4495916b049e03a486947d1820e043c077877d0e9609fc33185ff0fa2210e0268f2505f21a7c16782b905a201b417b808d05be05cc1da88431f1a3ccc7b98f9108be3e22421c269125641c2331c77d01de013479286628fa303ec322827f0e961df43a280b701de043c0838277009a3c9417c82cf05720b4433f869f0cc71a041da866305ed1a063be8745006224c417b437186e20c7a33fc04d00da0bdc04682df02e60ed433f83e7049e3dd47ce8f9908be3cd233fc92b1f2a03a47b042779e4a09a413382770d3e0f448204277809a3c9403682f7011a05cc1da82768cc7248c07943d188020f1a13bc26908020f1c495907a81df09fc3a2877b0efa02dc322821b01de01941dd8277257a0b241e845e9826a365a1e8c4230d3a334464a8cd3040a48a440a88730b0e332213bc3bb01f641a484e8f5520ee3b5c1fd85e90856420417b882b0bfe242a032c0b71c02086c07d894720d23d546f39077007e50c41fd8825103a1e944218457085642042ff904b012e030c0d38321059e0b4415c8fcb2142416c0d6806481df09fc3a287430ef61df405b83d11b4a03bc13b92bd05930b3408e8eb703de0c6c00a85830ade1a041ed427784fe1d0c3bd877d0e8a02dc1e88da501de17fc1dd938905ee13cc49240ef8776108c34e8cd1186632546698cc701de18e44bb824504ce091c13b8c87045e0c3c7b78c6b05260b24622867f24c10f46322827f0ef61df43a280b7043603ec3318e010133251c6a4846b1e9241742ff803f2862108c836881b104a207c2f28099237a1e9444883d10186184c27a852b034e157c83946638c8a09fc3bd877d0e8a02dc10d86631c021f4413f85ff0efa3d4c2df8f430422179c17c82d10ccb3d5c19d82cf05723cb43328f448fa3380413f82670bfe251c81e943110361fc43be82f705be0be416882cf05720aac8268fb9051a40ea331c69d11ce38042d44001800203a44b545a981f6198c7a38f4b000216a2331c0fb0cc60f1c82f4663807e48dc3e8881b0fe20be416882cf05720bdc15590831f82198c829497798663254669931d243248a2473ce010c6521267b280e91f3118ce7a9907f0fa2419a10dc21f1c3a401410d80fb0c6611ac7c7911d0bfe50c41fd8423229a209404c87a50186069c18f88e722b64b7c0074633a00a086c07d85c7109218cc2ff893384c608ec857484981f6086c80285c71c3a108c34e88491f0a24cc7cd484981f610bc1db84cb0476432404c842b08ae33f464f88491bf2365a2e3d2691f6245149a485ff2862171c8b949759f1a08fc74f421f84d2099410f89738bfe25be7b8896d84763d6210fc69d043e09a407d8f7b008a2dd44a6881b0fe20bdc8e382f9043a0b7c93082cf05723ccc1468f72843f09a407d8967043e08ec4b5cf5b0b523d7a217ccc718663254218842f047609da4b3cf831f32257602285a98856253205bc0b712ba259c79285a92139259e4ae89591c0235f24aec95d10622596792896112c741d41d58eca92c30e441c98ed492bb25747928387870e11ac1c8891692bf160c8d6495d9c0223824adcf8d04ce43b205bc21b016e11ac1c8926904ca09a44aa40b792b60e1c05b495b92ae25664ac915f07563c324acc39107263c9a4abc26912ae3a941c88e9e92af0eac1c98f8c92a70e1c934839108d50e1e1c2825d9b5209742c18362816f02dc4a98386816f086c4a980b692ab11ac1c88f7092a70e142788951a75a0be24a7c0fb1d963b340748938929b0fe494c923692973bc42158eee906b10ac22b88351c0d25261f380e8928743d41598fdc9283029c209850f07b1) (ReplayFast.packedGroup 6 0x218c58082e71849006e3aa8107021e10bc1da801b0dcd045e00080051e4a01e4934868501de194400080051e4a01e4934833b0e9e057481b904b041e01a404b82f9055600dc16882cf05720f2c8508fcb20b6195c01d81170f16057c3f9824d263d05764999268816f02dc1f4908104c643ca05bc16704c642bc07490f280f309fc07786510c7600040028065009a3c9431e87550c8a03ec10b85ff259e024c03c85c9016e1b341808da9076a214c37382ef0b76209c19083e1034e059c0ae8f6701d23e6a0b3d03701d242020aec5a7007a178498180c2816f09fc2ff8001000a019432288e680f31e3c7d840659e4a254a002c00104fe03bc32887550c8a00148af8f8f218a44741fd803f0b960e742d2834f103a08ec3c390770bc2490c3668064800b38040008645128e001493485bf0b920e4403c86cd0bc2222c41194310d0900164a3800101de194431d827f0c8a03ec2ff869d000a171c2e480790d9a17844458823108e115c2158d3f210101e6322827f01de1944000875505f2019601b8064800b0e146d6400184fe03bc328863d0c761d543228001000a3c940b3846b042e17fc96780b70d9a36a41da802d0b7611543298079028341d4816906d0b42083c2e5833d058d02de08380ef0ca21d740878001000a3c94235827f10850016700800104fe03bc328863b0c8a059c4a380050d9a01e47a49075205a417404cc5cb04b901e61348f8d04763d72002c27f01de1944000863b02ce191407d821f04d60262000c00104fe03bc3288107021e18ec3ae874f0c8a01e436680b71e4a059c00284f90b4217242f088850f0605040ae831b16020e1c1908e27060a3d04091806b240a0b9c707415d8b920cec16882b908ce09940ae88df1ead05063aa875d0e9e09a41339027240a12940a0831b16020c847138305024601ac173817482830b440a086e6800b013479286cd04fe041c087863d0c761d743aa864501f6085c2ff92cf249a024c01280ad1b520bec03183b5005a214c34d85bb05be0b9c0ad882708aa0f843298321034e00142b888490b921784445884708ae10ac1468f4a800b09a41e885a10b921784442888b0fe21e8c061800500760a447dd40b780f21b3413f80ef0ca218ec32280b704ee380419d89471ed613e41fc85c90bc222144458783104650c45ba923706963d047a18043240a057479684a508ba194c307427784fe03bc328863b00f202dc3668001020e043c3ae8645048a17fc967924d08461a7400a8025015a086c03183b709d2132c37582ef2486056c4a38e87064215bc1de8525123a0874165425d8bc24d1ca1840b79c02059a03cc001067609fc0778651020e043c31d87550c8a03ec05b80791e4a097417c82cf05560b4415c84f90b42172413b8467042209942f38f411eae3d14796865702ba21ec44f88291b42481407984a509d9119e4b68f4284ef3c9419d875d04d2099c13b8401204e413481d8fb9041e01a408b8657007616a42058467035a231c2508e2c8b534c2c1eb8093126e1e040d3879b018513e648b84ab84ca09a47b8425d820e043c3ae80fb0bfe4b3c05682f904ee018c17b82e705a20b3c33f40799c0201e210dc977198d01e6322827f01de19440008755016e086c4a3825d05f212ac2ff8f6b05a20ae416780790422099c2f3866480f33d0c813904d1f7240ec01f820f00d201e2255cd490b51000613f80ef0ca218ec01b924302ce041c087863d0c8a03ec1358001085e0ed41c6801b8062006a217c755009a00c400d86e7011a0bc49e1806d0b0a30921c3c26504d225ba180c755009a085c967801b003a02341da86e680031b349218707128e00046a483011ed6245c2e485e11116222441188912862184c2f38f428603490c4a386cd0eba1d5410b85ff0036108c37387850996149417f8e87123a0b2e7258301107250c42e484f880030994134897312ce1a74000828d84763d7a135c03705f109767a9863304ce17fc8244167870a059c13282691b5a25520b3c38711c103be077810b02ce014442e416781de042c3be874b04fe19140b3805104d60e6412e830320e90976132823f21d9059e322827f0e861d2c3bd877d01de042c135825d01f60cec1658f250b8a12ac217828d237617bc83f8fc10b421724018860b0af206dc1c98321063e414c15582d105f6059c841428d84ca08fc8788fe107ce10ac22b821d051a2102217cf250e5a10bc76284131d9912ae029840f1ada484c2bc85970c1510be1328e4c80130cec778894b0bca0f9c00442cb81de0144165441387ce20d2165c0fb0c8a09fc3a5877b0efa03bc085825d0e8609ac1dd8413128e10bc2f780310676043405a85c50c1608ac2bc81b7072624dc190831f05560b4417d86590b9219dc496921d0bc60f8447f82cb095641ac49e91a88597172440d881d103e1e0c3c388912796178430984a51a460b2a33bd1bb2106414c0b38fc08cb34124833907f213e179c1fc894109de425a305c1e111d60334069893e885f099470c823f21d2087491b85c510363f84146c7f105f20bdc8e382b905be441414690de882701441dd833b01f6249c4a383f908263b1476a85e7106a172476685c51d56010c91b881b103a207c0ae87871122178430986771db20b4497b832101ae484a209c3f901f6099470c8b751dea253440f842f1296)))) (q (q (ReplayFast.packedGroup 6 0x162ae8fac80030014028800502162174002827f00361df432891dd0c7a18ec08b810b00d2000401980a700a6057c07781b71ada0e4c2e683210832238c0b38e17075e04e2077c10d002203bc1d7831b02cf0b44373415f80a61d3c0af80d7039246ac8e4415f806e173407781e1060a15d2077c74f021a15e40038011061e0e0c1d7821902e6214a053c01b0efa194431e863b022e00140868105021601a4000804f03c206dc2e6830503460bb401882f105a2214c2e085d5096a4f7a027c007107a0042019c00504fe006c3be865123ba18f43a78117021a042c05a806900020e1405387490022014c00f8073031606dc6b691ad009e173420c85850b760c144718e23239203bc9fe82ed0996240493d807f0f6e00cc0b18b7f05a631f20aec117000e23ac9a58b8c829f070c331832082730f749958b9c822f1d2c3ae865081df03bc08b8265075642247e48489212d045e1d58fe1220a128487f40ef9e2a3aac1328eae814f184413293aa80370be417b801b000a01a400093ad10be01cc9a586510e861dec018860a80370014086810504fe00049f0801b00e61a7a00dc27f000a4f840858217014a006c30b858b020a00041c180a7021a1a7a053c4af00a619aa00dc00504fe185c9f0858b021a09640004005800200143be8651012e00143be86510036000442e8f25014e20f444a408b811640da04bc63d0c76043c0378437269602141d99443012e162439c80b785a20bc204bc75d0d3604bc4294005800a019616682f8800b006c034800105ee0be416f8065000a025c934845f01e60ecc278400585ee01a40028097a712217a002c27f0bfe019400d8001000a0ecc1d884230d3a37fc4bc406585f201a49d6401b80d2000400d80650efa194431d863d012e1b9c05b80a7070502de274837f014f004c08e4097842a16f434d822680d31d146bd406580363c94032800100d2244403cc4ed078101a600d82f705760be2032ce01003500e61ad8d04803701944468065271200e431d87470eaa000413f8217259e007444a934b003620f427486e70b76502200dc06504fe00e492693890eaa006a032c0390c7a1d743a387550002043c21b806f010a0ecc9a589510dce0b4417882750b1204ba01cc6510e8a1df401c938910be0bda021c58b070500e601c86510efa1d14000804307660bdc079885f02e624aa030c31f06420a4c18740438ca200046f8877d0e8a254201cc001021e19443be874b0e8a09fc2ff800507660ec44a384230d3a00e402182f9055617fc03791c7275a0ae416783831bfe415c2c585c320c642547e2907b04b60ce42f285ac80870be4134823b1ec24eb46ff403985ee00e46ff817300120d0a01cc9191f4d006e17b8009a87e0bb2002c00104fe34ec2c58dac80030004028800102162174000805101de194413f800123ba001439d810b07320c0c1328042800b000408580ef0ca209fc31d864523ba05ec07d80050b42172401c801b001208f411f8213205d002607d80330fa2083c1328008807300148ee817b021a04140188039047a03ec11f85a12056409c10983f91156179c817881f014e484c45f889101ae184c3838936807347743a7892707f200cc11d87d11d8a029c6a69213117e179c76980d701aa13bc47985cd005e3b640d1830f2632494427e4033927209942f5401b881e484a002d1dd27b21cb40bd810d020a03ec018800504ca104c83f80a7242622fc06b80d5126e23cc017803726320bc2002c23920910006077865104fe19140008005003600cc8af8f0d047a4312019c9591e4a0eec03280fb007200cc7b3823d1d4d00ce7928069006616942d18229229100ce01980611e4a08f485f90af05b60fec1a78211012e4af441282410bd23f62034c5c91e4a3bdc7748f030422025c03485a5007e0fec1a782410452209440e8f2b257a0b343d287871d7e030c2f08139035a1b4c48d40399e4a3c9c7d891452692436488180610066083c04b82291ae60d3c16d8241104a1e9406192bd026a408a00dc00110ba001600080ef0ca218ec13f864500363c940f5864504fe03bc328863b0002006c792800501f600e42ff888c807300e405b807912923d2c11f8ea0816f21241f38f9880f33d0411f8e96807309a41e8854f04261a0200dc0050776006c032803912b601e47ae823d1d3d01e61338eef008708f48534039800a0eec00d8065007236943a783e10d3a50ac9858111002a081c41d8037058100e603280fb00f202dc2d092bd007203a408b85e7029e08f47498e9d0592010c1a787070da1053e11e8ea0822f08f474c403981f63d6c74b8f5900720d3c2f3896b103e24a416440b781f63a947b88f831092179c2d58039069e207c44892bd0c261c1c164407981f6099c1e380790b42172416682f90d9a1784445882328623bb411e90a480f343c411492bd023a0b2400a8785117e15449854065848a17fc8ec84230d3a00dc10d401b8776001400d846b048a17fc211869d192a30cc0a78cc6803703ec44683bb000a17fc211869d198e10ac1108680800b20c44ab8964800300040028f250036457c862823b20ed006e13f80ef0ca218ec000800500ca3c9431e864500f249a408b86850eaa0134792810f0eba03ec05b801b006e0b4437383b51b52023445f806b033224da00dc107021e1d3c178801b0636) (ReplayFast.packedGroup 6 0x4014864d00324e6c885877d04fe485c9c48da5022223bc008868706de20c42f8942b05960bc4167805b0b3a04c4120846f247a1564188817982f209da120c4cb005220c413f82a904810b2e1778887063509067468e8f03fa0ccc40687e918da0aec16494231136098c9f1403385520004014864d00324e6c053827f242e4e246d2811111de03c4971803306d2215412094152736442c3be82cb06de1b9c34d88188597100c1028333101a1fa43be874d0d8223ac17882bb06220b7c2018869040a22043768e8f09ae3222154c00100520064a0a939b014e09fc1dd83c109d209d40ba82070ac6132c371893706da11cc0bdc2a902f3385c1ff83f7217505d66d29217118100a60008175010a37040ba8385020e043c0008019014e1b3432282cb0052355c9ee84e727fe026604d8099122900a6000864d014e00a4094c5b50be21c02014c001014e1df400c910b0c9a043c083817505960214041802906420c6c17887ed0d8205e2014c175014e510c000877d0032043c08382cb010609fc03b82ef02f60b6c3a685f10dce084c265806300420584375812906d20bfc0148c6318523efc650402986023f4c4a2823b122600a40b44301887232aa17fc7b7241e1494447851d15fd0b7e1ff83e507ee3df216dc1750106029c000864d0d0e0e94a1983b6833702bc0cd802e85a7328445e920e85970b3c9e782fe82eb041c08780010032029c3be81750e9a1d4c2f885b50dce084c0318161099601dc164ce8f0f6e3a32154c9370ac60b0c77384a3085a3282109c30d063e066491e41758002029c3be827f1b524d9c0af864d003207140ba83a51aae4f3c27382cf013624541ce83fb042505d6053877d000219340e2827f1b524d9c0af80c5020e043c00c94150c061d6435f8fbd06d200841548b47059e1b7c380824d0c0e499c72a9425035e338c6748c99078a3352010c06b0bad006616980b500021c7c30f86190e5e029c3be82c90c9a20bc165944300320bc416782c68033019c3188019004200ac12d81750af10b2e000871f014e193441782d3016a187c30c846505960e949d882f085a7000438f861f0c32029c3be82c90c9a485c03382cb806218c2164c001014e1c7c164832f0d820e92164c0010e66187c053871f0c3220b439787070efa1b3407d82c928861934087803111da0ed417882cf11a6241c15593ff09ce026c1fd800d1c42098c6ef42c98002187c053871f0c3220b4399872f0e0e1b3407d8a1502be18c417882cf05560e946ab93ff09ce026c1fd821305920036006849f093a36f2006c03f06a6209441087af0f4a225c006868f1b790b261ce8e82858f218404d414fa7ba053c04d42c38a861012160c01304b6001a15dc213186649546634293999a10e466c425991460c7a053c155014e0bdc12c80010c42186c398828d10bd0a46183923f063e0c6c16187ba851b177c9c4426b98764dcc649425985ee000414882f704b2029c14680010b6e1e64885832f0be20e9436586c905260e0c174826a8527000419785b70be20e9436587fa851b000412c85b70be20bdc19780a708ca0d8400a827f074a4d9c36584f116d2090212cc2f7014e096414683c0852300c4077428d92760be2135c32f0002004c0b7826a84eb4d9c00e838284b30bdc05380010c0609fc01880ef04ea20c441582f90572096213bc42d192909667428e8f1d1a13c40fe8333101e1f9413b8241016a09c412c8ee504763c7a12cc34104724342120c241068209647684277848a17fc137821b07d20fec891427580620bdc42b800101de4e6c742837a84d7096c0c0876c84b735b46d2424d849a25a488b8391227109361cd838f09c1084e1ca8c3280672384019838b04c60e6c1c790e282d343a41318f8281fb36a4062851909f603f43dd9209063d029e083810b021e0004327864d04fe029c311861b0c4205a420684110bfe0bdc19781550e62217c1d281e102de05cc10985d3049a02141d9821507aa48fc18382f9238e0b3c495824104b2415c84a8f4f211e3f14453906284b308ec85482631ec1093642f81731461090687d8fa704c64242109c7310d6e0be418f82cf111d05a600080a70c42186c083810b021e193c326827f042605a402682f702aa1cc44974229809a4bd20b4c155014e042c2108525000209fc326864f021e041c10986210c360bdc197873110be0e940f0816f0a0205ac0b9816901fa02141be85d310ee077c279882b035e483c93d42278d8e174a109c0010c42186c3118015003a009401381ad27ba0f2445a88ef00ce1cc438486eb0d8e21da053c001014e02146e08212843f115436387ca8427029c0428083020e043c00082f7065e05540778215042602bc031817309da087a110c32f0a1a232a10fc0012736020c1c183b6842b0cbc077802f0a02066c031421385ee0cbc05380850106041c085810f0002193c326827f004e03bc0d685f5119d07ae9f190d68337064c0cd831e835b02cc0c9819f063d05ee13f88b50002193c326827f27ba23bc9b3806709821baa053c001014e057e2db93ec814f000413f8da926ce2854085807705ee03bc9cd82f905723a149fa8369014d03be197864f0c9a186443e40a7921a13c401980a7255e44e485c823b20c5029e6658b3104da3252019c8e112d20e2c13190e4803718bc01781210ba9)) (q (ReplayFast.packedGroup 6 0x6040f2421389724eb20f5c383077507963b682f682eb50549cd819f07760d9c1e084cb05a20b3c75e800109d20bbc0ba8383003e499c011417597e62f6c0ba920e833f0b3c327864d02aa09fc087810b020e020c04281e50c3618840cf83b303d60bdc10a88cd0e6206b420880af111e0c7c2e988f483d70ecc2658621010a020c08582cf0c9e1934000815504fe13a417786df0ba61adc18f8193111e1eec0eec525241e2f745e68bdb178e0774117419f83ca188430d80850106041c085810f05720b44167864f0c9a00040aa827f076e23b417b832f042a23347428731004a06b40e783a5033e1fdc20883d50b1a223c23d825d002306bc00841e5859e193c32680850106041c085810f04fe0004885829d03ca0bdc1978215119a06b42f98e1303d624dc4618221111d079626582cf010a020c70084e903ca1a1c10985f083cb079419684e701360c7c447852507f609069078bd684270bbc265910b05a20b3c03b86870482084c01080630242058417f8bcd17b63efc5e3429da7360ae41db829d05ee3a143fb429d85a2020ca19802c8023483c5ed400180223af4000429985320a74178429386e60dd43934291833a147212ec277171609746f642778a4e11f2135c1e10166140201fc03f21d613420cfc1e1033e19bc17641a1819a034c12c419f8342067c3824259865e1404017806302560bb2120c5f306d207ac11ac6eb00c5086e1db943306de21120f5c19d05f9029e9f181eb1e8d00460aa8010813323a470b40318ed24a5a008c0a7002202643be80310dbe000432686210c460904053801101321df410d803109d61b7c26580010c9a186c31182ef04b20c7c9048247046a49ec5b78e16846b09ac11a929d26f219ec5ce426b95fe483a11acaf5066620443da82351c2e09745c28a53172d09762968df91a69096616780d7040e0c440c892172712369408884170d0e0604078805b04b2231401740318062000210dc0a7002202643be80010c42186c311864d02aa18c410d824186360bc435b81c5051a0a44176423583e6483a10dc0010022029c0aa864d0efa09fc310861b05a223b410d93dd116a1a1a10dc0a705a2510c15c82ef059e000432680990efa004413f86210c36188c31888ed0996053c0c8831f126e0cb435b8687061a511410d83af056d08be9d188010ffe216c3f7853124aa32ba10dc19115ea180c1dd83671c2e008c5c58aff0666203c3f2821b016a10542bc827102c21edc11c823f217a431c86583eb2165086e1998815107e10841e1821b18e610d4610421b8666204442c87b515fe086c0b192f911362ecc0c1419181ae3694447414f859e105c20e82470776485c9c48da5063e1a1c0c087bb247e0e0a07ec3210636065c92888ae8133042c00880010c42053c9e180a7002209fc00086230d9a191404c8da926ce03f46ab93cf09ce4ffc167809b122a172c1ce825c81fb029c00880010c46053c087810701321934343877d04fe285436f80770c36090407e86870dc61b7c26584eb03220c8418d890505e1064621083f50dd20bbc123831f04b21eec0dd81f104a2058417f8191046a3f4c1178c26848f0c44904855c846b0c7c3dd823524f5090605386870002004413f8da926ce01dc311806f15b2023437184cb09d612ec25a8063061a144418f831b0f760bbc7ea8235190632ec6168c67196e091c295822f215508d610d8c6118424db463c421ba41e075c0f9cb5d0a562d8a0ebc1630f6d0266083810f029e01dc00080110c46029c3668645070a020c04283b309d205540eb8d5727ba4f3c27393ff059e02620ebc27f0002193434388b50c46075c19082f106921fb40c98215082202ca0ebc6870dd21b8c36f84cb0efa09fc00086210c460b3c17785d30d461adc246831f0fda064c292841100c6058417f81910996075c0ee8fd283232c7c62f8c65183e31a40c881ff09fd07761178c23186214dc61741d78996320c5958cab197630b46338cb5196e0c9c0ff87690c721ae4345417b85a20f320a7c001014e0044018c6210c36188c018812985a200ce11a83cc80631df401888ec803302d40f28753029d0046008800110c200040088033025205ec00c939b016a171404d80a70dbe0e942f882130af236dc9ed883102c209fc26593690c06191407d8e8f1d1a0b240fe83332846203c3f28271047208fc85e90c721860f8c41a417b814e0eec2748011016a000400c939b021a171404d82c1070505d695f8541102231f4697885925f104a600080a70032193400880b50b8a026c09480a70002006401983c1002217143be827f0dce4cec0e386c110620bc415c874d07824da47478e8d03fa0ccc40687e910060aec0ba81b70ede24dc0bcc2c31c2d05d69ed9369282a240c18785211c2e11cc14981af0a6a09aa019c10b002100a61528b468023029c3be8001002216dc2f880290c9a485c03386bf1b4a00649cd879911d61a1c1038175077e4bb2008c011040e075c0f982a9005200cc41880a70efa09fc00c831f00024e6c885817b126e23ac2af8805099605e20bdc603048a17fc10d8e8d0666203c3f2826f07d20fec85a8efb047a449a019c0a700220064103831f00021df401481dd055219341b680330dbe1a1c904830b09d6157c26584b506420b440bd403386420b440e34011814e00cc36f84cb0552) (q (ReplayFast.packedGroup 6 0xc84168815d0dce186c3108630803301cc0468011000201fc17c8b3d02620b3c00c407f80020044039808d02aa045c10380d7022203c490b93891b4a06043be80fd09960ef436f84eb00fe0bbc18d80cb0342064495e81ad1f5a0f7c02b8f1c835b247c3819209150e15841d286ff0b81068618d877d0aa60bb4183935b0e92307203fc2f1059e06443dd852500fe068487e411797de2c145ea937917d503f63be808d00e6035c90b93891b4a060400880fd10aa2254328817b038d03f6046807301ae485c9c48da503020004008881706fa3c245f78bd523e22faa03fd20f00fe2c0a046c01102aa36a4039808d05f20bdc15c80fd009a24fc49893a5052e21dc03440fd821601cc07e8429011a0bdc17c82b9002200047428b69012f149404b40fd811a0044279808d05ee0cbc039861b000205543108731074a00446d4827f26ce193c32682f90572471c0628e8516d203f449b825d025d03f616783110f760d4491f81af27ea09345f5408d80e600446d4810b021e09fc3be80fd009a02340d68651022e4b3c03581cf126e059c2ae8424839f06640dd8167084906b60088ec701fb1df403980111b52042c13f80fd084610a42ff81670aa624da07ec0fd0dbe1df40398011020e043c0aa864d0c4206b418f832d0d6e1a1c15b830d0b1d06b630180fd099601cc0088107021e01dc00084eb035a048c188817305e106b618d82cf05de1eec0d08b0317ca2f445ed81ff0dda232401841a1a41e2c4c46481d7179d03f63be8073002236a408580fd084610a40ae855302cf22fc328415d8efa0c841688d7e81fb1df40aa827f26ce186c31088ed05a203f20a7c52500b9025e907813080e700440008e8880333ca40c8401180320bdc17c82b902fe006417c82b905ee3a1400c8011012e055413f8069177605741df4011802201cc20b80970836485c30d85b7003200040aa82f905ee2c4409882cf0e6206441d2831f0e0609749074073802216dc3e985f12736193c326809700320bdc19780670d961fec0398382823700040e7409780320044000815504fe01dc087810b020e020c04282f704520ed417c832f158e0b3c0e7809700d22eec08d83550262053c0b3819f8c7a174a0b3c07710be05840f0920f0f6e23ac2928aff0bfe1c9a0a7c1931e52223a098cbe316062f946918bda8237073c00d824f0bfe066c03181e100ba23ac292888e812f193432785b7042a23340d6802d881a229200cc011000205543be8019012e19440348bbb005a132c098832105e2081c08d828d06aa1f2443183288263004400c877d012e19440348bbb005a1b8c27484cb0002055431d827f059e0ae4177811b06aa1754098831f025e14940a786170bfe10920a7c8e3053e11d2097d20f025e2c0c5ed813f16ed04c618887bb03ba064208dc05d17fa38e2016c63b0efa09fc01681670b761a9c3338321168e081c30b93890ee5025e00c877d0022055432685b702364f3c18d817b012e0efc36f82b70d6d04be9078bdd160650445f2411b802216dc326860300321df413f8001059e0b44a218097077e132c36f8861242e1a1c37488b50be2053c0c8893715ea0974907803117c9025e2db877d02aa0ebc01688ed0e9a1d642fa861b286601ce00982c104b6081c47540198efa0044000815504fe043c08581070106021411483b5003219440348117177618ec31e816705aa214c190831b025e16ec353866702462c0440b882702c217fc2128525241e2c0c5e48be502362f6a00cc15500324f3c0bd838c803316dc3be82d111da186c9af401180220be400883210636065c196820700321df4328863d00e6013c1dd407380321df4328800102aa0044178831b17760c840cb832d040e09fc03b8e010216041c042809700c614041db816105ce132c6d38b4711b617fc34e81308023006416682d105720044039815504fe01a45dd83c10776084c0aec2f710be4e240b7860b0086185a039c15504fe1df4a218651022e17041dd883d0baa007400f807308ea4b3c49b81990301006e5838bf502ca04c2008c15500320b3416882b9021e041c0418085003605740084175815e00ba0aec93b05ed04c658387b717ad0176120920f08722f62008c01900d200040aa82cd05a20ae408781070106021400d82f7021601dc167838504fe0edc1b38e8510be073c0f0816b00ba04c421184290bfe14941c1815d0b1a22dc0084131960e2f5c5fa8bfb03fa3c3a02ecf870dde1b6c89d83f32125006e3be82ef2886045c32885c10036175437588c3057d00660aa864d00324f3c190831b040e065c02e83c10776001c17c82070dbe1a1c178830705da07a40d0938880bb006418d8321032e081c327864d02aa09fc08581070106021409182f102d60b9c10a88cd11c606b4709841102b6223a00ccebd0c9e19340aa82b9033e0f041dd84cb02ea1884117805d06ee21dc098801927b6035c20e81f10a360882098c27f003a4d9c1bb8da503c901761e083bb04fe1934327822f04263af40aa81eb0ba209d4086810526d2006406b80cf01aa24dc1d2831f005e24fc02e830d026109d6326864f045e0ae49c493a505ed08be1e084cb059e3af427486df029e064418f92090443097470b417584fe067c1dd83c105723af49cd8175042609d40f5801300e6096c0f28019051d07960398155242e) (ReplayFast.packedGroup 6 0xa1c04c877d00e6188430d817b11d901ce03782870c9a010c3be815501320ecc114939b00e6086c17840f784a61402021c04305ee0ecc114806f05060a1c139810b020e043c0428145039e10bc21180f704fa02c492e850107d503de13981450eaa4d2c12c817301ed10be17c82f705060ae4742934b036633e490a442d80c609cc0a281b30035073e0e78043050e0214083810b05060be417b822900de01dc15c8e85269609f4216831324ba1a741c18dff274a104e0b08412885b0a1c083828305ee0be415c8e8504e6051408780770036018c0b0892b082732c43db8b14839f010c1418287021e041c17c82f70c56071e01b81b38d120bac03186a504f9011e963827c80870be4168804300020a0431f81b300de021c0239285264e0be417b83b304520ae4742892b038e073c21484990a4a06bc14e41cf8c7e055432786210c360dc4963923a838f24ac000828100de021c0238017264e0ecc114836700ee0c440e38423085249741e580f3035e303460384d51615071e31f81550c9e188430d82dd24760dc2077d22108b5010e000828100de021c02382f7076608a403b8043038224ac31f80ef0ca208bc3bd83f7038e073c90740ef82aa03bc9cd921480870004140863f00de4c9c17c81c1082607a4188827d0086097a209c2f905ee0ae442f8311274a01a4910840585ba35720e0c2f70d9625420ddc1c10376018a201c43f18050e865c98ccf16624e0c1d040e98c9203a21fdc19d0a450896023822487f31b0412c43f79bc20b4a1f9c1bf036e018a1f5c65f005d04ae21c8c02824f049c09543e9a3960ecc60e43019a22329c5a483011a1107d6218879283bb077422384a103e90f9e36086e687c70c140dd831c8323064415642b19f82420c15890528733145c0eb4377966a338426b8398861b36d41bb830c87bb50dc80b43d988de405a1eac519117e07121e9d3b7245e10fc5aa43d18bee17ec34343cb8a0e11d21e3ceb51fe90f162249278877b312c2218c50876310e462b43a1999211446814143962a050c6588b150eee4fda1cccc9919c209b459a439598a6110c62e4393905e0bc21c8c71b06850e3e3d88599031d0e3623a81ae8717367417843898bfa17e43804387838a0bc21bdc32f0d820dba181c62b0ef20c0c373404588721a52020c04500810dde6da8837093e46421b8c32f10cd0d8683d80c11f290d6e57e8b73165d010601e80411e610d4e26f84cd08862d421a8d2df063d0d3e2288c0a86871d343a186e686831264214433da41e2f8219dc4230ece10a219cc155056e11520c7c779031d022616991c101120b0a19bc5850c4d0ca6289850908410c9e5d28443173d0c368a384a1227d0c0e2da872306de18a20c3c7b7030e3312180c77109b10bfe188855324790bf60b5885e802f005c93942db8c3a0b2e01b868880e71df419786c1038a0bbc039838c85932aa42228bfe852f07a414b82ba854707f415142c78c321e52160c0010cf1002e01d800a81e303c438b41818cde06020fdc1fb24710aee0aa88768553000414042a587c614ba151c4cf066d0a7e8cf8060853b483c203428f8f722ae213fcaa5088a2fc213ac5610ba5097687c9155219e17b48b4425b87c219a2120c047010e007405a856d021108be377913b07f63ea2116ccf3088a2b3a110c4990ac619cc1e98454842b085424a9434842b44dc89e84a11fe1084e26d846883eb1224404913483df19c4711922c825704ac03141eb895e13120f2c1ff164d077694084a3225e111a0e8d38503a1073e29d81ce83af04841a841d19bc2073e29e853f174d071e6548b27170e32843b492b2835b132c4358b3319aa1f145ca41a18742019a0c8c84d0712392a0c7c63111da1c640334181860e0a8a0aec0af07b1054618382b90459053e19081f5063504c6190831b168e0b9c091412fa3fe1f0a08dc207020e020c042857a822f05440a9802e81fb2b0c1a090d104724242065c20701ae044204dc6b10ee2465c3e68d28811b014c20c81b880ff14542858f1c80e70dbc2da87190c59017639885d28037064c1b8401180924bfa006d3a708ee238a000c073099601fc008877b000205541de800d06320bc417c86f901de1cd4292801b09d2032c90790fc803700443bd8073077a00040aa800d05e203bc03f83190df21cd429284cb003620cc9078bdd16062f6c5bb8bdf02ca3fac0c784b0803700443bd8073077a055400682f101de01fc18c86f90e6a1494265800100b90036008877b02aa00dc006808d05ed003616682cf002200dc1558073077a132c3bd87070002055407d86cd0b22194404c801b09d24bb4273809b27fe0fec00682408037000400d9217016a0b1a00dc4cb00ee4fe400d84e707f6026a04cc64d0c321cbc483407380221dec0aa807305f20bdc01b808d81de1942039c15500e60bc401b877b22c21ec432886bd0ae501fe008831705f201fc008831705e200040aa80ef0dc6132c3bd8bbb0ca247248f7814e80ff004418b815505e201ce360870d0f621c6c34b8561105d00660db8578802301cc17b801906420ae40088e850236000408b812f087e15946024073803200040aa807300fe09fc008808d03de132c07e855d04ba483c04c40fd863e24dc0d187030bfe1484292920f160649ec5f281d116ed032e9078bd4813302645f2407f8efa))))) (q (q (q (ReplayFast.packedGroup 6 0x864079833d241e352a015c085000200fc0158217050603a427486bf1e72094c386831e81d300ac000828304f60bbc1678107007e010c0428083021e042c07d80e905f6018c01086eb02424b1c291868705a6093c2268e3a85a70b4c9c782c3117a50a4867823b23090b4e29282d285f70a0c13d82170792006c37a868723921494169824f162a0116226804485a732c458a920f09ae0b06684844319e903a6141827b042e0aac1c283e1084610941da83550a4a0d0c15b80e900420484291855d0e0e16cc2f18219007a09be907826f0435086671d8353282d03a610b81e10792067400d85e30b2611cc383821901d200f4137c25d23ea463c80c848f22f109768428fc5091e425210cc26f01d338ec0a3886c8057041c042810b01d20784059802b02aa12ba015c0e903c20bbc1678107007e010c087810b004200ac09082190582147412e869d076a0d0c8e488ea84bb00041c2825d271d0b060008563006e373210cc423084a0ed41aa82d50686180429188ed0ef21572074c03f01d20506274885481d300fc000810b020e020c0428043021e018c0a082cf043203a41c28155033a00bc090938f0ab6097612e83b503b90866000810b020e010c08788c3043203a6074869c84330004085810700860504167810f04320ed49c7855b057e077210cc001020e086212ec2c3117a09720a0c42301d30ed410c40c183c20bb201ecfa91f4e03047ca4003800600f4a0c836506c23e9c060cf8901d23d8201ec03d1ece08ec7d8403d807a030420485b12329000e1698003206a3d4c1609074800719242d081410b921784442888b11121e0c3d18891240a000c1cb8f5e85a741dc81b8f5505831e7490241cf8a0e0f5c0e3c40b076d010e0428083021e041c0858001007e071c1418273028a046c02185f504f60b0417c82f1039e1a1c0d982cb86160c6a160c001050609ec1398145059e0c5c3f6862b1b72105c17f83b70d0e3eda021c1c700020a0c139814502360214041810f020e042c02182f705f209ac167831726421fb2021c1c701060214000828304e605140c9811b021e041c085804305e20d2413587ed23624c82021c03f038e00041418273028a046c02184e9076a132c0428083021e041c0858385059e0c5c17787ed0c5648cc29283e108220484120826fa41e086a120cfd3048209bc11d83c684df21d444942419e46382c82e85ed20bd086e94f8dd68087020c0428001050609cc0a28193021e041c085804305e205ac13e874f0262056c8d8404384e605140428083021e042c00082cf062e1fb4021862a838f02140878107000200fc1418273028a071c2fa827b0436073c343871f06160c7a10dc6a500c609cc0a282f7127e06cc129831e838f00041418273028a0214041810f020e042c10d83b504820bdc17c82b9038e09661398145063e006c18782578e9e09f2120c00109d21b7c12b82cb048218aa12bc2f106420c6438f80ae84830bbc165801b126e018c3758004843700041418273028a0214041810f020e042c10d82f705f201bc1db85b7081a0b04135842c8437000410cc28305aa09f20e7c3b7056e16dc33040eb800218aa037c3b70b6e4d7a021c417076d010615b80ea807f01bc02180410dc200fc0e6c28125ae0a1a037c04300820ecc0378107021e02140e682f1039e05cc8e5863500c604840ce83dc839f07341788085020e010402183b300de0864089934b1abe1c0408d85010722073a10cc1cd05e2010c042810f020e01bc089934b1abe09f41fc8253063107361688040822700041414041807e010c1d98d89050e010c1d9834305aa0104178882f00de041c0428b4d0226046c0e7850082270ecc021834305aa0104178882f0641030e10c82e7023502be71a808985ce0c1403140418766010c01f8d89050e010c17783b306860b54114803f0b823624037810b020e043c042828304fa357c16782b90112006c0318041097e12bc35f837304ae2272020c3b305aa357c037808504fa022400d82ab00820084188888f0242497429281af08461a741694089a8661c32020caf500de0ecc04282d504fa357c6c489470d9a0d9c1c2807700360c7c0578021024a0bec08981af0186010412d8089000a13d40e6821b048245141348f82848308ec32490be84370d2c10d8241047646541348fb2848343741348f688437208444b881b10961fc498f87370d1e183488741cd928e086c0e6881b113e0d2c9de904e84374284324909e839b212c3f88737263e4152057c0250dd6008446180af08461a741c683f682f72b3c6378b43194222f40a6c16323b5030e40b8bcf1616399c6034073a43e34ba01fc229007e042c120403f80860ecc037838500e60004083810f010a0a0c139814502f6086c17882ab059e0ae416882d504fa17d401f8625031d00fe083810f00020a0c16a827d0d4a018c07d8603045201bc67c8db90b3e00fc1c140419c7650ea01fc24506860f8413981450d9a129435f84bf095e1b9c0d780930162094c3b184210a460c7c29281a7007e09646078bdb039a2f4a01fc03f00824184827906b279221449de40418082030c3d087ab1fa22e0c0a6425984de1f9c4099197196e0d14641421b80020a0c13981450d820bbc1fc86cf039f0004141831b029e094c0b9934b04f905ee0009433060501ce02183b302aa) (ReplayFast.packedGroup 6 0x116c13e874f0c86166442991e706561a6c18d40178dc61b741db804d0b76021c00b86930cce0e2a00bc01701f205542cc870104fa17f419c4003800600ac17c808300361df40e640838056000c00d82f905e21b041d2864d0efa005c9938151258e48ec140402b8056020c0e040459efe0112041c02b0006510c143406f889e10e455d4045a7d245042008f808057006c037806900560bdc001932702aa0114026892e80df000c01f802b00360a043268017264e01bc022804d0b6e03e413e85f504be0c4c316406f8c9e193417b932702aa188430d82a90e620dc4963827d0ba60a5a025c04b2302120c812404b8902126c8074045805600fc27683b68057000c0aa801b0efa00ac04c81cc8057006c3be802b05de000c00b9327007e0e1414081cd282a18fc1b4806f24ce1a1c26583b5059e089499392c7008a029c16f829d1fa608ec0258169054a244a025d20f0f8e2a82022c24102f500ae001802b0ef20734311828680570ae4001815500560a1c3be8045007e000c143877d264e05541db82810212073436f863f1f5a0e9431082b70d4501161da83551b12186c4764043899a137c5b5403d82c631da015c3e10006005c9938155007e0e1429282cf00361df401583b709961b7c01e83110aa6073416e84750822090414e403d99ee157401e8bbb0ca2170431e8220807b0e94963893680570ed420b8d8880370a1c001c03f0002041c0878083010a010c001801b05f20bc40aa804b013600f4141802b00c60b9c13e845b008a1d3c946831b063215548e4404591c60f5a01ec107021e020c042800300360be4178815500961b04021810b007a0ed421480450e42155c0578318808b010c085803d076a10a400d82f90002041c0878083010a000c1788155009601141418257168d011617383e300c500f6083810f01060214001801b05f20bc40aa804b0d820114386803c809702c41fc403d8216041c08780850692020c18e803d0186046c3f682ad02d6149420582af079606ba022c089008900f60858107021e02141a483c30106000418e811b0fda154c0b58525081638ec1e5804b11aa491440a880b088600f2022c343061e0d1c0ba401b80060214041810f020e011417b801b02e60fa40aa8063024205d200dc04509da010c001804500020a0c49580850106041c0608001050609cc0a282cf0572043c083810b00360c443f6925d01e6025a056c18706b50116167800300860214041810f020e042c000803f050609cc0a2804509d21afc26188551e720784058845b01d202b40e787ec81d31afc01b87790cb6019a056c34311d50116000828304e6051417782cf010a020c0878107021603a4056831102361fb42a9925d0dd60112074c273028a4704015845b00c61bac1ed40ad80020a0c17780850106043c083810b015a0ed437286df085203a401b875a81d309cc0a2819b063e091c010827b1c4d02b60008283010a020c0878107015a030618980371b3102b6139814505de066c18f806300421bac09081c7274e2bec022c45b07bd00f664587e31a2900ae0ce815c8007010c04281070216000400182f905e20554141802b007a011204dc4e9158d0116360810b000201dc38683b51b4e165434e938f02860ef201ec6c109961c32015c14f063603dc1354003820e010c042810b00020ae4167800305ee00ac1418311062e09cc7428145023609ac122803d0236058404280830216043c3f6800101360ed42118044813714940008077049e0b4c2a9825d012d00f617b8e85125500ae00182f70572041c02180850106043c085800100ee0a0c139814500360c4c01e84cb076a108c34e8e850056104c031402b80ee0c0426580c1033a1aac0158ca1170e328c5938ca51cea31fa015c07700562d2c5a18b450bba026a015c26d049200aa01ec00305ee0ae401f80430216000403b8ac7125600f4292842524fe32c458a82ed02c21eda01ec10b00860004083803f00060bdc563892b049e020c042803701d21c1c1418273028a0b3c155810f01f600f403182eb0a021d6c0498fa5211e0d948c3403d958e24ac127828304e605141c283c9015a178c017803d024209ba074c0010506041c13e401b84e6051412c831f0036094c49f80628057342c21d8d1e80070b3c1558107007e010c0428083021e042c00080fb070a1b34015828306220c5c13981450236064c3f6816101d2129427486bf0986151c0b680930166091437387630a4a01dc0018cb1162a465c3db880f11422c5426f8219271e086e21c8d16800714940d383e10aa622dc329821b00060976907825d197e321459792f10f664e4a12ec44319662ca4646860d03fe00c210dc21b232e0974221916e84bb32ac26f8b288437203c450880d1006086410d84df16da4bc4591421b9a624bc464842198886086426f8b0916b2122c590421999162ffc2458d1a81d3021401582cf0106042c0878001050609cc0a287ed0236058418b831105de041c01f80430dd648cc09080e904f64b1c343857f04321562022c07719622c5416980450f6d08660878107023648cc09080850106042c1c283e10fda149400080fb043200f4907821b04ba0bec2218be1197a09a48bc42fb995a32bc6328537190103a613981450fda01dc07482d30d3a0ed41a1935485a732c458a88bd0f6d03a62928423076a)) (q (ReplayFast.packedGroup 6 0x19341d287bf05720b3c3de875700b6070496382790d4a08d20efc01103bd052620382c903f208041998815101e1e9c3f2810304e208e411f8fd7029242f20fccab115c64c1495f41ef82fe385a0efc2f9039f0ae406283c0838f472c7f3415b8872113c56b40fb82b64f1c07d41c184fa15ac0d441bb8a52150469a40e5865e03920c4c539031104c62248130836705b41ec41b1842e1bca0d0c7690d69013e3ae804e833b1614238419b83f206c2072c77b01c9064e10b88fa8323154434c418784ee37b20bfc7911bda14b42228d14823f047c5e2852b177d02ce0f081e9016505ee79d8faf091e3e7a0bac03f00cd047e2a2852d1a8503ee08f84c881f303e407d40c18e8a03020b5d22104f905a6148923e82c30cbc174836e82bb40548c4848f22ed0546361844a820f041c111906b0b46419a0a7c32d0541050e3ea910c82630f1422693808227078418282ec809b044c026412799e2110c66f412196d203f208dcdff01f9044e1d4839b074e3c02059c0b3095d042628082ec820f088c2d885a7228d030e70b8107021208fc061410fa46a12ca084cdb12262121c8a341079e363bf42438f0481f7316c2948c4c81f314ec2938c4e81ef066428e40c582fe0bda061c0c325520312079c12d0881031676c87e1213d030e24e8485211903063a687550eb20682054c0a9084d02c6115934e815f1df400081cc815b038406f801d0e15029e54b844516f5026637c8318812f174c35b40398072137c26e8b4a810f07c4239406f80de0a3a041c013070101fe562844519a901de23483ee80eb02948fc406d86ea01d2035c4b306ce0efa026c04d1e3e0e7477f404d87560e7c89c4049800a0a1c07a827c808f0294071404586ae035402d4041800a03d4065403f84f64b3a010c0f51f2d006e09382a680233804001c00300130cc4002c1130501000e001808f021e03146d48a15000a01341b1802f0b0601ac00482f7011e00041418107142a24c41e493148013000c047810f1b5228540628005009a00bc03583630b76160c0008283020e002416a83c904f90026001808f021e36a450a80c5000a0134017806b00da0d8c2c2835f0452042c36f8009099201fc23c4009800613aa002c005238e001417c82f70006023c0878107021600442798b3d00360b3c010817300122b1a010c0011be208bc1268463035e0afc3b283c48037000c04782f9006e0bdc0008283021e041c0d94011800a0bdc001808f0002043c0838011176a10dc00d8df102e61314031877f0731006e001800509e5002621b8bb5011e000414181071b5234ec2c5800918550046001808f0002001417c82f7021e041c08580c509e62cf4563824d08c60044167822f000206bc93382bf078a19b43dd833b053d004617c82f7011e00041418107018a36a450a808524ce06bc02482bd002224fc1888404800b000c04780010506041c08580c51b52285400286e100360bc49998021086e1c040ef8d3b0b02162c353827d0df2097a010c6e30dc2008436e8ac7049a50342318ff7007e1a4434b8599008100fe58b83ed0de20c82010c5b506f60e3c1e6401b85a20016001800505e2023c000810b1b52006c010803f008a4c2c04c4045905e0fc41e2403f8ef220cc1ea84228043006c00180c5000a0bc404780010506043c083810b0042053c0b98df080434ccc000802104b60f14214842306762bec60e855309d6020a010c2570261006e00282f10d82000c047810f020e006c01084370d110086360870d09d605cc60e806303de0bb200dc003018a001499982f1011e043c083810b000201dc67c862b0642053c3dd817305ce248415f84eb27ea14940d7803e800b000c04780010506041c6d48005006e1de400d8fbd008e019a00dc00506260c5c001808f006e025c0008283020e042c6d4807704fa096c963925d0d0e108c12683a0800b006c04b80a7063e0b3c001808f0002043c083810b1b5237c421b8005258e0c24343806302c212fc0d7808708c602b41d3839b1f06419c13491448037025c053831f05de000c04780010506043c083810b018a36a450a800504b64b1c184827b0d0e008400d83c4800b24dc002855d008a0f12053c3110006023c00082830216029c12d925d08460f12053c08f020e042c0008da908b61bc41ed80998d3a0f1204bc003011e000414181071b52025c01b831305ba09f204bc2cf0006023c0008283021e041c0858da919f218ac04c80a7084217cc05783c9258e09ec031868702c2025a056c07708a202b204bc08f000201dc69d824d012e118c10a8491092e4192057c27d126e22fa053c00305720b3c04c831f011e000467c86030506043c08380770a4a15744718703034634ec13d80630d0e05841268463012e21a49df83d31ba6026e09f83a3092e3f4204cc08f000218ac1418107021636a403b83110f760b7413e82d51f5a132c0dd8161012f4efc3db83d2810f0d3c5f540858b260cda01fc377032200fa041c4290a4a01dc1a0855d239606bc287837700c637c401f82e7032100fe15784e31635006e35f84c31e7201341a0401787a604f46e94003800600fc00d80010502005c8e3402b8c7e055430d805d0575006e00191c70506000c01f86e3076e16ec37086dd04e6051400d838904f6174c2d7401b80061b8c01f83b70b760a1c1398145020e) (q (ReplayFast.packedGroup 6 0x1b60008b5f02c64afc4088859102a1ddc07a81fd064a38ec695920f046a4be468b81270862340c0ea80cb03562eda035c00116be4afc4088859002201b436086cb1a6e34ac276806a80db000403684cb1b920bec386406d80022d7c95f881510e620443fc877701ea483c68b81271a06032c5db87dd1a6201b401b839517020a5c10e8d2b056a0a24742406d8a4a1bdc9a8800101ea032c5db8011051a4afc40888590f6a20345af882f1a6e07d4695806d05c20d5c06a842900420122170c02f08de147a0fac1fd064a059417084b3035607d2180c0010602339421f8d1686030004228846285ff0004a1042fb8d221a5c2cc839105910ba66e4943a85cf00041118c3884cf0b9c15e4223888630d20ffc0010445026604c873482bb05740ff905904290906123826704d23ee2064cf15042a032475d415d83fe057410a84872015057e1da815e801300241204175801205d2044c009011102060048080845f002411740ad801202b2043c009010d0b7e004857c85bb0024459401b8012006a074c00901d10656004819485b700241e842d980120fca16ac00911c9075e00481d6831f00240c7401980120062169c0090eb50b260048700857f002434342bd801215e20c8c0090321001e0048006856f00241d642af80120e92156c00906dd0a9600482be84a30024128422b801208aa0f8c00903e104de0048136824b002409240678012019a031c00900c5096601582f6837b002412c41b5836a191c25441b588a612a208bc009036a045c0de8006830f061c296853f0a8a34d2150c1fd264904c609880010f9d0a5e0b2877709ae466a138c00904e10a06207932283cf00040f3425b824e4e3a11ad3370fbd086e27483be842f1df496b403d82ca00f20ffc2970e261284244917a833b2cf407e417f833a22ea095c12b00020a02013c02702fd05ee2c9817a83770cb446b419d8a7606ea0abc53d02ad032e00880ca81e300440784021800200820a1c5850285013e2e7804e805718840154195840e06520bfc01d08fd05ee2cd819c81630024058415783fe137c0ab4127889a086a08fc44d08722eba088c17b022208542448fa28223121c2508f368193121c75c40a9a38a02a47e68489211902a624384a11f85026e913925d05420b72010c011000a03242fa811127ba085c13d80211b721a2416d863105ed008608880a9059e3af406485f5004216dc312827901fa01340658603024e374c9df83d308c6152c04d41118bea00849ee80c9000a09ec17882f90d821a2406583208193004405487ad04f204c2054c0c9000a09ec19880a90e3e1a1a054c00501520444198925d05ba0054932801d0022032410b82f705f21c7c39982db0e2a05e2088c005066209ec06486f90d0e0974064c01104b616e470b825b000a36e42db862b04f60cc408880c90e064e9c3438234819302a40028db90b6e096c315811104a609ec19880c915ea132c18586870efe047c0ba85dd0d5637940bf425b8c5636e42db800501521044008855d04f60cc418f830b0d0e08d497d4111a44e1ea2054c11101520c5498840a982224f74054825b0e3a09ec1a6882f05b1096e08882070bea0c5c18a82dd11a2096a054c11101ea4f7410385f507920c5403182dd015212f413d868882230a94315820701ea035c0088110854b00449b482070bea085c315936727ba4c447cb8015003a0c4469683490fd90a8600a8f1c853f1144201429d853a049a00bc01708c10a7621f84511a4d00b62db802c822b2ffc3068d1a801704548d7800a852f1c4c0ae421580224094760823d1fb501c6038821484eb188413a82ba851f218405a4283850e001431f827c850309fc2278439154d09e62db83c081531bac0544277804a005412981a884e316d45e191e50e021852137c273000909b63de841d0e6603aa135d2770989097618982f881070d741af85810105096e3cb83c9039509661178062844b0be41f382f082a70b3c0e5405b82a6016a0cbc1e3032e089212bd35f06b9093696391c88483048c12040a792e22df400080a68493483c64e4175a58e05d2123cf2f1e7e099479641e5840a0792113c4b5044d005e0008016848b0dd425793428483006c176423589da4d34279422f896e1d82112c8b104f9088e65584431971088639592ca843300040984215a63609f2101c3bd089a0ec2100c11101ea00120efd26903be245a0fcc5b70f59077e255926882572fe4226812a829308140a4417f91d22e420a7c58b274a097c2a440f381e6107a02ec61f0c320174072414984061e32083c14f0a65040e1e7851c81cf002443840b583be02d437183c11d62000a05ac0e7016a0bc414388830009039e00880b503be0f0436f82f127720a1c00283a506360c1c185923a816b0a1c00880b503be0f0436f80090c9a1a2205ac28703be00441e083850776132c27486e505de0804166864d00121a1c36f86cd059e19340028645020e004415c8215016a16342e1939b01860c341f0926708e6178401284f50a26221496391bd0bb64fcc340823f04763b8205ace17020e0d9c1558603080e07e41028333102a1e9c0bf81a7062208549cd923f100e0864963832904fa02d4073810300f6052210cc0f7082a497402d81c0842b0e0c0b5801d258d05fe18f920902fd080617786df050e0b340088009000a) (ReplayFast.packedGroup 6 0xfe12082471f96098c7f140358d9a1764116867d088a33f2014c0cd0a020b6200dc6370052014c8d581c302e20724145809f00360334430800504e60514257893f00d61b7c372802702ea02a409a812a80370a2c9808053005205c40f481bf0c6e46ac02c93eb00361614117828b006a02b410d82f6806b30743a040298c6e0384085809f021a041400080530232047c58a91ab01ba0b0c040825b0152032409f823f2039006e02381c3008e027c9f58583242216242c2859f10c204640298059036e06fc0b881e9037a03e400d80292132464c159901e805300fc0818029006900fe0b880a9007e00a6095814704ca0acc880401b836e06fc0b881e9037a4844041801b0152032411f8028807f02943cf803f0a020afc17a4029824e4604250900e80370ff40b881e92422040c6808cf3003613dc21580a322a1006e1fe8bf3037e04b4158908300360c1c38783150052038a096c2651285020e09680830276401c84082b322e904ee27b83e51a0104b609391830942404207cc0f91c2d011e4308119013e014c023815901c20004161812b04062c5408f813d028d03769f5858500d611e425b80dd025a0af208cc09f27e1040e6a280450c2d038e5758d07087a346a051cf07047e41ba04fc09f03920384029809f0372027c08691d3020a06f4029804723a216245bc92ab07f61d3c13e8004813f027c9f588610b0a028c09d92e517760a1a051c199020a043406681bd0205027e02993d501c2038c9558ae9020a04340518715052219b40de40359da63f1c01a90872136425c83e9047237641cc19f81190caa172404f8211066905c600c81bf05bd020e8bf81811e3101661d792ed075e020c0b8817d22fe016499c8f1880b301640c0c23f211505f61d7835881070ebc25a808282e30ebc02c930106ba0d7c1ac93f90b02004c1c084b502e205f47a68ecf211210040808649199e00045604171875e0d7c009835d0b020e0425a805927f20d640b8817d82fa08fc11d8ee282fb3c5c11c90ca82e33b3c1d5908882c70e4c17c40e58ba2193413c815501ca1f4c14140e581ca0b1c17b414b8c9a193c0aa80b50c420d5c30d82a902c6052c282836d063e0ae413b81c1258e05b61b8882d05ed058e05a840d082e0d420adc351030d052e04381f1043d051e7ef8fc704ca407a09dc053050104de118808a81871b7406186910d2e166203fc29f00fd048e08f8b9f0002111454c402983760334069831102461404014413590ba09942ed4133830e385a094c2b90fd5049e24384890429047e08f8326822f041c16282f8822b04140ca4007800e50ca083c71b0d221a5c00282c901e309cc0a2859881871c9438d80668163056c116407f8ace0004256407180e201fc3be86dd055a1b8c2da81550d2215840c7407f825201c6430800102aa4aec083841d0c36188405a8631055e01c415d87d50cda489c000808f05064b8c41880c300fd01c60008155020e186c3108631055e19343be80b511da023c311841d01e24aec2e9800500e2052c1be84b50976082411580b103ba4b1c49b81ee80e3174c06c80d102120bc408b92c70382089c0384107800202d43e740f1800203c4a09864d0efa04dc15c8107054e0c1c0e240f185720004282800102aa186c3108631055e1df4476864d016a04dc15d8623082a107406c80d10302174c27584b506f20a44017829b247d032e15b8454818f0774013409389c6134c5ad406d840e0802035c67508e50116139802783fe011404982ff00d6491440788a1102a21cc0a28301044603d4226877500220004221938f022a346c5a781fb26ea15149d784cb2372051c68a8c8b03661afc036837507820d5c01780cf04a6009a049c045044603d4000844d08864e3c0658ba880d703c4049806b03fe051402282050002110c0638127072a344c5d48297169d049e3ba819125b220544398d1317522d3c68a84d70fb903c60358145060213a435f870d05f60b9a076c207002203a606b82008127081c02280110125031e226938e80d70114008806b040e024e10080d7089a00049c7406b800201ac04984e501d9024e0ff800105fe01143838205257e20444548813113201ac2ee87db0eea1b5c36c80c703ce1cfc35686af0c96182430280ed0126110c51c4093812621ec43c87d9113e1a3410e8e29046e090a049c20d041e090a035c04508863462022c001187203d40ff830105fe05140358d39008a38ec907943b0a82032c681404585fe07fc0008145060230e403580f5024e340c06582e9287613a435f806d06ea01141778320808b0c0427480011a7230e407a80cb176e15140ff92bf102a1f040a282f1059a024c0cd929b0d42062c6488d31059e1c0c0d980450f1223aa049c301002213a40ff82f1059a0aac0008b5f18f6058c61c80f501962edc2a286cd05fe4afc40788a1102a1f0440681fd14c229740a2813302fa04ec09a804501d2024c06780f10e7a1cfc98681a1109e094c64840f1a57e203c45088110ffa1ddc17282e304661e043c5889f0fe619740c2920727790116008804481d31afc01781eb036611640c48d3080db004426383b903b205c40b6835701e200ba035c00101ea01ac63d806d024e340c06581ab1b9203a417841ab80022d7c0b192bf102222a43fe87b50eee0a8411a8b8101d234dc9c386b3283d)))) (q (q (ReplayFast.packedGroup 6 0x416040898a9a100442e4077800e2eea02ac77b00e500b60e980ff0f6d00860108007193a4afc102881510e601545cd807719de13742c391b519e2149c098831519da2fb43eb802d04be22e400980d7121501de64e92bf102a21cc00380211676055c56d8cf1026233b43bc810710650156010853f00aa2cea006c01100ee003200ac011014604c2009c2cd00a204747928eb700ca4cc400980150b02022200bc001002d02260088201040e0bc436080071b4a0c8418c877901321c3437c817505a60c3c41e837f0262108c989826080df1de40378098810f1df40394085800e01a2040c00726ad01de109809300ed01ce0008007039901c6002827b05a201c438d816280e30b44002827b05960b24125406f86321c8403380891c69019e1298174806b158c01a405589be0922021c04300e501161898162807b09a486d403583a2385a019c08b026e07b2018c007042d00b637b93768057014c06f4029835e009a010c045050d0026372877e800f0014004802b00420254003806f0162004400d8035005218fc2db8f250be20afc2a6809d07fe0152003c02b0052004401083bf0c9e18fc04a85b7001217c403380e503c6076c3b5800705ed00ae0148623004200240a580290c46008404a8417005a186c20d864f0c7e16dc0aa892100661d340158031098a07c486640318c7e02541d784e904a20962015c021012a16dc014864f081a106c20b86230c3600b4019874d06ae18fc0aa8031010200a4311800900420254206802b0022055431f864f06ae106c20b861b005a16dc0198031077e101c4908f2501ee132c3a68155015a385c2a6866f0f2207cc47c8101007a1eda018c1970396076c13e92c706160074012838305ba05a2015c021012a16dc014864f0836105c311861b005a00cc31f802b032e072c0ed827d258e0b2c01282d1013d00ae01080950b6e00a4327861b00660ebc018802b0dfa1bec0384031804202542658603001216dc014864f081a105c311861b00661ba4042807101ee052422c8031010e2afc5778ab3066648d443f4087888a32cc63a814d16b100c629e803080e300a4327863f010e01c2042c31105e101c601080950052188c20b802d083600440048f2506360b44064811102021e4470b40338c7e05540b64021801200cc75e84f3004100ce00481310052188c01984930c9a193c310861b02aa01c431882af0dd2021400281b50292220429282cf011e0c2c04d408f8a4a09f40f181db039624dc09c4085826200a4311800506360bc41658307247500ce00481310052188c25381b5087e114c546937915ad00a600482868043023c0ce400d89d603f2004c00d00120044010874f005200cc2e680051b4a23ac02e80f10c4a04c2019c029002201b2014c001010a035c069862b00660414014831705e10216136800908ca00043a3875505aa1734071800504e6044c1788037059e021471180c681c717343a7802111d60c3c01b826705e1028e05183be81bb00141398027016102fe0fe810f064502f635d8672816b00444184095801202d202fc357012a4332004c05f0011027e16e815c80bf037401b800d80420004024400980122be406e87330e3e1ca405f802105f20bc418c816307ce1b041a384e9001a11d402f8625000a055404f80f080bf02fc000805f0179002606e8011017e0084000820701da001407a83170e521c7c39982f905e2089415f86c10012017c41e40dd800218ac07680111d7a038c70b80dd0ab9038e0c380dd804224da05fc72f017d03060d282bc817f00041688270817b09bc06340bb8e220a8411e9386801305bc024800908da1e12059c1070ef2155c373886f24fd02b61d78355033e1152054c0a502e9029e046806b11d5028e00d83ba812b1b0c0bd4075802a01d2035c05300d5000e166800280170254005409f8b1a050a04bc0130489020e321814e8103193c32681f104e9011e0238aab017e2a7a02ec29911e1016658a8001151611145a04035816a020400081550c9e19342db85f1055e1aac7928083012e132c0af805900ba02c404e806f0ee2465c40888a90daa00d439983171c2e14fc0914097a5da020c792808102aa16dc2f882af0c9e193404b822904ad017617986c50d921cc402e816103622d1a04bc0050be20efc15b809705e61b14398876b0362116a04bc0fd012e35ac2b48e16812f0014094816a8107020497685b70be20abc32686bb0d7a1afc0d882bf000a00440b583be810307e42db91c3009101d601280a503510116022800480d7106403a4057858a199c08b86a68067165c2c48628805b00cc035802d0106193400883bf01021d3402b4083816a16dc8f28bc3010200441df4081857e13b202bc06b016a00cc2db8155059e0a1c326864f012e0c6a016c06b016a020c019808100ae16dc0aa802d0c36030416780fa805b02d402b85b7005a05546dc80b302821dfc05380e6806701ac05a808100ae16dc0168155075e00cc04f829306e6028ca2186bf1b720214059826a8147028c327877e814702d402b85b702aa028c15680a78d960b3c17a40a38c4e115432681f1059e054204fc06b016a020c01983af0b6e055404f861b0c9e23b48db403385ae00ca04fc06b016a16dc6dc8cf90c4e03bc142408380d64b0405a4081851e01ae07580ed06d9011e05d80bd014d) (ReplayFast.packedGroup 6 0x20f2004c003000e000421184290aa62bec00480ab008500260018007000200142148011078213b403b8553084622fc03282f70026031414a8048800b005c0438092800700440018017059a006a001c005007204c400b82ef00061df400284cb00ee0efc01d82b7004d0016004800b0262001479283b50035001600480050002001c34e400b800a00240038001049d00260038009015e0be2004c00b02460c5c03b80050012483c292804a8017021c01f8059002a00240d3803710221ed4406832505f201940088035000a0004003854d10ba003c05c826902520064010800d0d0202fc0b28d6f06d610cc0058182802b0164004801519f61dc403d8bf1005a1aa200dc001000e0222002c0050255004e17c877d070e0be2002c005059a243a002d1c1000e00040ef8011031a08f401940018022021c028800100260f040ce4001800a000200bc08705f1001600d801700aa0c8418f8005009a242401884ec802f021406c80d1002e0014026803105f9006e04280248027014c014801300b6010400d405b8002016c01480131e4a014c06883bf002e01cc1ba877d003d016e014801300a64c04020c0d1010a005c012c04d00e605bc3be885e8027021c012805305ee004c16c8085005500a6029802900820284021404d810e0bda025c1d125ca05fa024c3bb00b60dd400b40098f8e0022005c13f02ee04f40058792808b001c0b3403d800e362201dc0070ca1002e01d800a801f01140918bfb0172003a013c63b007900061458027000e00bc002863f00620bdc034802b05b205cc03a800100f204c2015c1e910bd0006000802a808f055405940458002011a021c0010505010600080da807f000413f403d82aa214a01bc00100f900d600081f6805f0004143402980020242013c00101c1008e00082088043000446e40198002236200bc155005d00560008acc801f0004569400d80022b42004cab90003003c00083e10012081c008800d01a6070c06681c9036e0064082800504e605140138501016e028c09281dd00360572009c155127d003e007821880030024103801101d20864000800f80220104004400180020036008806d0011000600080dd0012081c00880d303860334028810502aa0034371801b09d2028c01182a503320492006c00902aa0144008808f117a03f2000c03901ba0164004820700024d14658800d05464afc0458811241e1ed43fe88a90a4a149c05d8d0d18e206640b982f9057a054a006c1e500720374000934519620be436b867d0012110c18b8cfc8013003417b82f900120ae4007801301360012009c009001e033c06a800d05f20b4415c82f7000e00440aa828d057a004c046927f0211004e004800d05f20bdc007801102aa0a3415e800504e604140868313006e0b4416782b900261cac2a881d7018a00a2009c00701e6031a007c00d05f2003c189803705720bdc0048001000a004c00a82bd05d6012403a817524ba088200ac00f001a0be415c80370626004c0f082f9000a09cc16882cf0572019417b800710be04a493f850b018a012c0134013801204343af801304560302009c00500124aac00682f702e601d404183830029003e00680650022004c2af800f1c2d004e18f8001001a1dfc17b8097001100360048007021a04140028155001a0bc43608321018601ba006c009001a2ba41688051000e004400980a500d609340ad8e1680270024006805100220004024874f006e24dc0538132801b0b4415c8005001204140868051000e000400985c10dca1b7c05480490e9e00dc078800d126e19cc27482a4801b001c00880010042184409a807e801300241688016801300f40098011002e0b3415c803f001a000400480070b8202540aa8035084610a416d855d0932143405e80ca80270044009403d802200fc0068da50002001418f803d00121b7c03388eb0e9e012201ec043002e0b340108011000e217407e83a9074e04bc01e8ed48087005c1668011001a00d40088017059a001401f8201001a0c7c2818da5068623ac12a82532712017c07e8007002200040218e3b1b06205a01fc0170126004400b82b9007e03141df403f802e0b3409482f7007e0ebc02280110132046a022c0112712005c15c82ed0e9a00346d28355000a0c7c0c98060807f00440e78017801a0c82009c3c1009a0082006c011002e0c640068129002613b400fc92b01f9003600b85cd002600fc92e804505a61afc0068017007e00442e68013000a0c64168925d008a0b4c39082bf077e50cc00f86bf0e560b3c139802705ba012e0038011000203f442e8e3b0c92012a022c0111b4a001c965842502f100fe002801701ea173413e40178022369400386f900e20014100825d0a06472402283130eaa09ec321864100ba11543868013000e00041fa8da7013a0d5400b803f00fd027600380111ede04aa038c6f90022369408b8071061d025600880b50776008600080950041026e1398145020a004414682bd0ea2357204cc0070022022204bc937034602940ba82eb0579025600083d3277e07f43ba92d9102a21cc2218131000203b45ca809510ca4a1c2314095826200041058095053a03b49df83d3012e336456d8cd4812f2e542a8819119aa05640d6929c812b00041e9815708c5024e00882cd025213c4090408f819a004404b81148117)) (q (ReplayFast.packedGroup 2 0x13c1dd400b80163c9404382f700220314742801e80170ae41908009810e0024276808512a1002600580091e4a004407e400b8006001400884cb077e021400483550016471c05b82d100ae011ca0d8577038d002e2658085007a254449540098006001c00080050852154c21180090efa0204022801d0022) (q (ReplayFast.packedGroup 1 0x8c00180070002001400584290846157428780110782021427682f70cd600ac031400d8006001c0008005001610a421180090102157401180110a1e) (ReplayFast.packedGroup 0 0xbc02a800d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34486 : (runProg 6 (evenMask 217) (s34486,get4 s34486 0) p34486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h48 h76 h83 h84 h86 h88 h92 h94 h103 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u94 (R u92 (R u88 Z1643 88) 92) 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,Z7146,(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R Z4550 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1940 40),(R (R Z5392 u86 86) u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2750,(R Z6264 u83 83),Z2750,Z2750⟩⟩,⟨⟨Z163,Z3773,Z7270,Z163⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4724,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2139,(R (R Z5655 u96 96) u103 103),Z2139,Z2139⟩,⟨Z2979,Z6688,Z2979,Z2979⟩⟩,⟨⟨(R u40 Z366 40),(R Z4064 u76 76),Z7485,(R u40 Z366 40)⟩,⟨(R Z1471 u30 30),(R (R Z4938 u76 76) u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2313,(R Z5797 u106 106),Z2313,Z2313⟩,⟨(R u127 Z3165 127),(R Z6845 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z587,Z4318,(R Z7841 u116 116),Z587⟩,⟨Z1815,Z5112,Z1815,Z1815⟩,⟨(R u113 Z2525 113),Z6044,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z6997,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,Z7169,(R u65 Z26 65)⟩,⟨(R u20 Z877 20),(R Z4592 u103 103),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1972 u104 104),(R Z5436 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2791,Z6334,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z221 65),Z3847,Z7292,(R u65 Z221 65)⟩,⟨Z1282,(R (R Z4788 u86 86) u96 96),Z1282,Z1282⟩,⟨Z2155,(R (R Z5718 u96 96) u106 106),Z2155,Z2155⟩,⟨Z3013,Z6723,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z437 65),(R Z4100 u76 76),Z7742,(R u65 Z437 65)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R Z4994 u76 76) u103 103),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨Z2345,(R Z5829 u103 103),Z2345,Z2345⟩,⟨(R u94 Z3213 94),Z6876,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4400,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1832,(R Z5158 u106 106),Z1832,Z1832⟩,⟨(R u49 Z2542 49),Z6102,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3376,(R Z7024 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,Z7194,(R u1 Z43 1)⟩,⟨(R (R (R u20 Z991 20) u24 24) u28 28),(R Z4630 u103 103),(R (R (R u20 Z991 20) u24 24) u28 28),(R (R (R u20 Z991 20) u24 24) u28 28)⟩,⟨(R u40 Z2036 40),(R Z5533 u96 96),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z2847 127),Z6536,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z268,Z3882,(R Z7361 u83 83),Z268⟩,⟨(R u94 Z1319 94),Z4859,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2235,(R Z5746 u96 96),Z2235,Z2235⟩,⟨(R u127 Z3051 127),Z6747,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z474,(R Z4146 u96 96),Z7764,Z474⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5021 u76 76) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2362 48),Z5867,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6901 u83 83),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4468,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5186,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2593 u116 116),(R Z6170 u83 83),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3456,Z7045,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,Z7251,(R u1 Z92 1)⟩,⟨Z1075,(R Z4663 u106 106),Z1075,Z1075⟩,⟨Z2093,(R Z5591 u106 106),Z2093,Z2093⟩,⟨(R u113 Z2940 113),Z6600,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4020 u103 103),Z7421,(R Z297 u86 86)⟩,⟨Z1356,(R Z4882 u103 103),Z1356,Z1356⟩,⟨(R u48 Z2259 48),(R Z5768 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u92 Z3110 92),(R Z6771 u83 83),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z512,(R Z4262 u86 86),(R Z7795 u116 116),Z512⟩,⟨Z1761,(R (R Z5040 u76 76) u106 106),Z1761,Z1761⟩,⟨(R Z2399 u106 106),Z5992,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3263 127),(R Z6927 u83 83),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4512,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1924,(R (R Z5370 u86 86) u96 96),Z1924,Z1924⟩,⟨Z2668,Z6220,Z2668,Z2668⟩,⟨Z3525,(R Z7079 u116 116),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z7151,(R u1 Z8 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4560 u103 103),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1944,(R (R Z5398 u86 86) u106 106),Z1944,Z1944⟩,⟨Z2766,(R Z6276 u83 83),Z2766,Z2766⟩⟩,⟨⟨(R Z189 u76 76),Z3795,(R Z7280 u116 116),(R Z189 u76 76)⟩,⟨Z1235,(R (R Z4740 u76 76) u96 96),Z1235,Z1235⟩,⟨Z2143,Z5666,Z2143,Z2143⟩,⟨Z2987,Z6700,Z2987,Z2987⟩⟩,⟨⟨Z390,(R Z4074 u76 76),Z7591,Z390⟩,⟨(R u94 Z1481 94),(R (R (R Z4944 u76 76) u86 86) u103 103),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2327,Z5804,Z2327,Z2327⟩,⟨Z3183,Z6851,Z3183,Z3183⟩⟩,⟨⟨(R Z591 u28 28),Z4336,Z7845,(R Z591 u28 28)⟩,⟨Z1820,(R (R Z5140 u96 96) u103 103),Z1820,Z1820⟩,⟨(R u113 Z2529 113),Z6070,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3321,Z7004,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R Z7175 u83 83),(R u65 Z30 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4604,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1976 u104 104),(R Z5455 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2802 u86 86),Z6344,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R Z7302 u83 83),(R u65 Z232 65)⟩,⟨Z1287,(R (R Z4792 u86 86) u106 106),Z1287,Z1287⟩,⟨Z2203,(R Z5724 u96 96),Z2203,Z2203⟩,⟨(R Z3017 u106 106),Z6730,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4112 u76 76),Z7746,(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5004 u76 76) u96 96) u103 103),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 Z2350 48),(R Z5838 u106 106),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u94 Z3218 94),(R Z6882 u116 116),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z676,(R Z4426 u96 96),Z676,Z676⟩,⟨(R u40 Z1836 40),(R (R Z5165 u103 103) u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2546 49),Z6112,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,Z7029,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R Z7199 u116 116),(R u65 Z63 65)⟩,⟨Z1027,(R Z4640 u103 103),Z1027,Z1027⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5548,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u40 Z2871 40),Z6556,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z272,(R Z3943 u103 103),(R Z7375 u83 83),Z272⟩,⟨Z1323,Z4865,Z1323,Z1323⟩,⟨Z2241,(R Z5754 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z6754,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z482,(R Z4158 u103 103),Z7768,Z482⟩,⟨Z1712,(R Z5026 u76 76),Z1712,Z1712⟩,⟨Z2366,Z5914,Z2366,Z2366⟩,⟨(R u127 Z3251 127),Z6908,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4476,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1885,(R (R Z5329 u86 86) u96 96),Z1885,Z1885⟩,⟨(R u49 Z2597 49),Z6182,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,(R Z7050 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,Z7255,(R u1 Z104 1)⟩,⟨Z1095,(R Z4670 u106 106),Z1095,Z1095⟩,⟨Z2107,(R Z5603 u96 96),Z2107,Z2107⟩,⟨(R u113 Z2952 113),(R Z6620 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4032,(R Z7450 u116 116),(R u15 Z309 15)⟩,⟨(R u92 Z1371 92),(R Z4887 u106 106),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2276,(R Z5773 u106 106),Z2276,Z2276⟩,⟨Z3124,(R Z6777 u83 83),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),(R Z4276 u86 86),Z7808,(R u15 Z531 15)⟩,⟨Z1774,(R Z5045 u76 76),Z1774,Z1774⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6016,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6931 u83 83),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4520 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1928 40),(R (R Z5374 u86 86) u103 103),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2712 49),Z6226,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3536,Z7102,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z7161,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4568,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1958,(R Z5403 u86 86),Z1958,Z1958⟩,⟨Z2773,(R (R Z6284 u83 83) u116 116),Z2773,Z2773⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3813,(R Z7284 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1261,(R Z4746 u76 76),Z1261,Z1261⟩,⟨Z2147,(R Z5690 u106 106),Z2147,Z2147⟩,⟨Z2992,Z6712,Z2992,Z2992⟩⟩,⟨⟨(R Z401 u104 104),(R Z4082 u76 76),Z7626,(R Z401 u104 104)⟩,⟨(R u94 Z1532 94),(R (R Z4950 u76 76) u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2331,Z5814,Z2331,Z2331⟩,⟨Z3198,(R Z6860 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),Z4346,(R Z7850 u116 116),(R u15 Z634 15)⟩,⟨(R u40 Z1824 40),(R Z5147 u96 96),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2533 113),Z6084,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,Z7008,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R Z7183 u83 83),Z35⟩,⟨(R u20 Z924 20),Z4617,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u40 Z1984 40),(R Z5459 u96 96),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2806,Z6416,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R Z7306 u83 83),(R u65 Z239 65)⟩,⟨Z1298,(R Z4831 u106 106),Z1298,Z1298⟩,⟨(R Z2212 u47 47),(R (R Z5729 u96 96) u103 103),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3024 63),Z6735,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R Z4120 u76 76),(R Z7756 u116 116),Z455⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5012 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2354,(R Z5844 u106 106),Z2354,Z2354⟩,⟨(R u94 Z3222 94),Z6891,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4440 u103 103),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1848,(R Z5171 u103 103),Z1848,Z1848⟩,⟨(R u49 Z2550 49),Z6140,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3432,(R Z7034 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3704,Z7218,(R u65 Z67 65)⟩,⟨Z1048,(R Z4648 u103 103),Z1048,Z1048⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5556,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6566,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z282,Z4002,(R (R Z7389 u83 83) u116 116),Z282⟩,⟨(R u94 (R u92 Z1327 92) 94),Z4870,(R u94 (R u92 Z1327 92) 94),(R u94 (R u92 Z1327 92) 94)⟩,⟨Z2246,Z5759,Z2246,Z2246⟩,⟨Z3082,Z6759,Z3082,Z3082⟩⟩,⟨⟨Z491,Z4168,(R Z7784 u116 116),Z491⟩,⟨Z1736,(R (R Z5030 u76 76) u103 103),Z1736,Z1736⟩,⟨Z2382,Z5956,Z2382,Z2382⟩,⟨(R u127 Z3255 127),Z6913,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4484 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1896,(R (R Z5352 u86 86) u96 96),Z1896,Z1896⟩,⟨(R u113 Z2634 113),Z6200,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,(R Z7058 u83 83),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,Z7260,(R u65 Z127 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4686,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2125,Z5622,Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6656,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4044,(R Z7465 u116 116),(R u79 Z328 79)⟩,⟨(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96),Z4895,(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96),(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96)⟩,⟨(R (R Z2293 u76 76) u112 112),Z5787,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3140 63),Z6785,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4284 u86 86) u103 103),Z7814,(R u79 Z556 79)⟩,⟨Z1789,(R Z5054 u76 76),Z1789,Z1789⟩,⟨(R u48 (R u40 Z2472 40) 48),Z6028,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨(R u63 Z3271 63),(R Z6943 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4528 u96 96) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1932,(R (R Z5382 u86 86) u103 103),Z1932,Z1932⟩,⟨(R u113 Z2731 113),(R Z6234 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,Z7132,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7165,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4582,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1968,(R Z5410 u86 86),Z1968,Z1968⟩,⟨Z2781,(R Z6292 u83 83),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z201 1),Z3829,Z7288,(R u1 Z201 1)⟩,⟨Z1268,Z4759,Z1268,Z1268⟩,⟨Z2151,(R (R Z5710 u96 96) u106 106),Z2151,Z2151⟩,⟨Z3004,Z6716,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4090 u76 76) u103 103),Z7737,(R u1 Z415 1)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R Z4970 u76 76),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨Z2341,(R (R Z5821 u103 103) u106 106),Z2341,Z2341⟩,⟨Z3208,Z6872,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z648 79),Z4376,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1828,Z5152,Z1828,Z1828⟩,⟨(R u113 Z2537 113),Z6094,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z7013 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R Z7187 u83 83),(R u1 Z39 1)⟩,⟨(R u20 Z973 20),(R (R Z4623 u103 103) u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5491 u106 106),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u63 Z2826 63),Z6436,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z261,Z3875,(R Z7357 u83 83),Z261⟩,⟨(R u94 (R u92 Z1315 92) 94),(R Z4850 u96 96),(R u94 (R u92 Z1315 92) 94),(R u94 (R u92 Z1315 92) 94)⟩,⟨Z2223,(R (R Z5735 u96 96) u106 106),Z2223,Z2223⟩,⟨(R u63 Z3037 63),Z6742,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z465,Z4138,(R Z7760 u116 116),Z465⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5016 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2358,(R Z5851 u106 106),Z2358,Z2358⟩,⟨(R u63 Z3233 63),Z6896,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z706,Z4448,Z706,Z706⟩,⟨(R Z1866 u104 104),(R Z5176 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2574 113),(R Z6160 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3439,Z7038,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R Z7224 u116 116),(R u65 Z71 65)⟩,⟨(R Z1070 u86 86),(R Z4654 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,(R Z5566 u106 106),Z2083,Z2083⟩,⟨(R u49 Z2926 49),Z6584,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z291,Z4013,(R (R Z7395 u83 83) u116 116),Z291⟩,⟨(R u94 Z1332 94),(R Z4877 u103 103),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2252,(R Z5763 u103 103),Z2252,Z2252⟩,⟨(R Z3096 u28 28),Z6763,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4180,Z7789,(R (R Z508 u76 76) u106 106)⟩,⟨Z1754,(R (R Z5035 u76 76) u103 103),Z1754,Z1754⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5968 u83 83),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3259 127),(R Z6917 u83 83),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4492,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1919 u103 103),(R (R (R Z5365 u86 86) u96 96) u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u20 Z2657 20),Z6212,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3500,(R Z7066 u83 83),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3765,Z7264,(R u20 Z149 20)⟩,⟨(R u88 Z1158 88),Z4700,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2134 u106 106),(R Z5633 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2968,Z6672,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z343 79),(R Z4052 u76 76),Z7479,(R u79 Z343 79)⟩,⟨(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u96 96),(R (R Z4914 u76 76) u106 106),(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u96 96),(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u96 96)⟩,⟨Z2301,(R Z5793 u103 103),Z2301,Z2301⟩,⟨(R u127 Z3154 127),Z6839,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z569,(R Z4302 u86 86),Z7835,Z569⟩,⟨Z1811,(R Z5078 u86 86),Z1811,Z1811⟩,⟨(R u49 Z2515 49),Z6036,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z6969,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4536 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1936 40),(R Z5387 u86 86),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2739 113),(R Z6254 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3566,Z7136,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7148,(R u1 Z4 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4552 u96 96),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1941,(R (R Z5394 u86 86) u103 103),Z1941,Z1941⟩,⟨Z2753,(R Z6270 u83 83),Z2753,Z2753⟩⟩,⟨⟨Z174,Z3774,Z7271,Z174⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4726,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2140,(R (R Z5656 u96 96) u106 106),Z2140,Z2140⟩,⟨Z2981,(R Z6690 u116 116),Z2981,Z2981⟩⟩,⟨⟨(R Z374 u24 24),(R Z4068 u76 76),(R Z7486 u116 116),(R Z374 u24 24)⟩,⟨(R u94 Z1478 94),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2318 u47 47),(R Z5799 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3166 127),Z6846,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4326 u96 96),Z7842,(R Z588 u28 28)⟩,⟨(R Z1817 u103 103),Z5117,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2526 113),Z6050,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R Z6998 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R Z7170 u116 116),(R u65 Z27 65)⟩,⟨Z889,(R Z4593 u106 106),Z889,Z889⟩,⟨(R Z1973 u104 104),(R Z5443 u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2793,Z6336,Z2793,Z2793⟩⟩,⟨⟨(R u65 Z225 65),Z3848,(R Z7294 u83 83),(R u65 Z225 65)⟩,⟨Z1283,(R Z4789 u86 86),Z1283,Z1283⟩,⟨Z2156,(R Z5719 u96 96),Z2156,Z2156⟩,⟨(R Z3014 u106 106),Z6727,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4102 u76 76),Z7743,(R u65 Z440 65)⟩,⟨Z1553,(R Z4999 u76 76),Z1553,Z1553⟩,⟨Z2347,(R Z5831 u103 103),Z2347,Z2347⟩,⟨Z3214,(R Z6878 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z660 79),Z4410,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1833,Z5160,Z1833,Z1833⟩,⟨(R u49 Z2543 49),Z6104,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,Z7026,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,Z7196,(R u1 Z44 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R Z4632 u103 103),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z5535 u96 96) u106 106),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z2850 127),Z6540,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z269,Z3883,(R (R Z7367 u83 83) u116 116),Z269⟩,⟨(R u94 Z1320 94),(R Z4860 u103 103),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2236,(R Z5750 u96 96),Z2236,Z2236⟩,⟨(R u127 Z3056 127),(R Z6748 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z475,(R Z4148 u96 96),Z7765,Z475⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5022 u76 76) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2363 48),Z5868,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3248 127),Z6902,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4470 u96 96),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1871,Z5191,Z1871,Z1871⟩,⟨Z2594,(R Z6172 u83 83),Z2594,Z2594⟩,⟨Z3458,Z7047,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,Z7252,(R u1 Z100 1)⟩,⟨Z1082,(R Z4664 u106 106),Z1082,Z1082⟩,⟨Z2095,(R Z5599 u96 96),Z2095,Z2095⟩,⟨(R u113 Z2943 113),Z6608,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4022 u106 106),Z7444,(R Z298 u86 86)⟩,⟨(R Z1364 u28 28),(R Z4883 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2260 48),(R Z5769 u106 106),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u92 Z3113 92),(R Z6773 u83 83),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4270 u86 86) u96 96),Z7803,(R u15 Z518 15)⟩,⟨(R Z1762 u106 106),(R (R Z5041 u76 76) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6000,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3264,(R Z6928 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),(R Z4514 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1925 40),(R (R Z5371 u86 86) u96 96),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2700,(R Z6222 u116 116),Z2700,Z2700⟩,⟨Z3527,Z7080,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7158,(R u1 Z9 1)⟩,⟨Z811,(R Z4562 u106 106),Z811,Z811⟩,⟨Z1955,(R (R Z5400 u86 86) u106 106),Z1955,Z1955⟩,⟨Z2767,(R Z6278 u83 83),Z2767,Z2767⟩⟩,⟨⟨(R Z190 u84 84),Z3799,Z7281,(R Z190 u84 84)⟩,⟨Z1242,(R Z4742 u76 76),Z1242,Z1242⟩,⟨Z2144,(R (R Z5680 u103 103) u106 106),Z2144,Z2144⟩,⟨Z2989,(R Z6704 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u88 Z391 88),(R Z4076 u76 76),Z7596,(R u88 Z391 88)⟩,⟨(R u94 Z1482 94),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2328,Z5805,Z2328,Z2328⟩,⟨Z3188,(R Z6853 u116 116),Z3188,Z3188⟩⟩,⟨⟨Z618,(R Z4340 u103 103),(R Z7846 u116 116),Z618⟩,⟨Z1821,(R (R Z5141 u96 96) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2530 113),Z6072,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,Z7005,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R Z7178 u83 83),(R u65 Z31 65)⟩,⟨(R Z914 u84 84),Z4610,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u40 Z1978 40),(R (R Z5456 u96 96) u103 103),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2803 u86 86),Z6348,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R Z7303 u83 83),(R u65 Z233 65)⟩,⟨Z1288,(R Z4797 u86 86),Z1288,Z1288⟩,⟨Z2204,(R (R (R Z5725 u96 96) u103 103) u106 106),Z2204,Z2204⟩,⟨Z3018,Z6731,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4114 u76 76),Z7747,(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 Z2351 48),(R Z5840 u106 106),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u94 Z3219 94),Z6883,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z678,(R Z4428 u96 96),Z678,Z678⟩,⟨(R u40 Z1837 40),(R Z5166 u103 103),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2547 49),Z6120,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,(R Z7031 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3697,Z7200,(R u65 Z64 65)⟩,⟨Z1031,(R Z4642 u103 103),Z1031,Z1031⟩,⟨(R u40 Z2042 40),(R Z5551 u103 103),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2881 u24 24),(R Z6558 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z273,Z3951,(R (R Z7385 u83 83) u116 116),Z273⟩,⟨Z1324,Z4867,Z1324,Z1324⟩,⟨Z2242,Z5755,Z2242,Z2242⟩,⟨(R u127 Z3063 127),Z6755,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z483,(R Z4160 u103 103),Z7770,Z483⟩,⟨Z1733,(R Z5027 u76 76),Z1733,Z1733⟩,⟨Z2367,Z5922,Z2367,Z2367⟩,⟨(R u127 Z3252 127),Z6909,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z719,Z4478,Z719,Z719⟩,⟨Z1891,(R Z5335 u86 86),Z1891,Z1891⟩,⟨(R u49 Z2598 49),Z6184,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z7051,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,Z7256,(R u65 Z115 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4672 u106 106),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2108,Z5608,Z2108,Z2108⟩,⟨(R u113 Z2953 113),Z6624,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4038,Z7451,(R u15 Z315 15)⟩,⟨(R u92 Z1377 92),(R Z4888 u106 106),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5777,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3127 63),(R Z6778 u83 83),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4278 u86 86),Z7810,(R u79 Z550 79)⟩,⟨Z1783,(R Z5046 u76 76),Z1783,Z1783⟩,⟨(R u48 Z2466 48),(R Z6018 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u63 Z3268 63),Z6936,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4522 u96 96) u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1929,(R (R Z5375 u86 86) u106 106),Z1929,Z1929⟩,⟨(R u49 Z2717 49),Z6228,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3538,(R Z7104 u116 116),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,Z7162,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4572,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1959,(R Z5405 u86 86),Z1959,Z1959⟩,⟨Z2774,(R Z6286 u83 83),Z2774,Z2774⟩⟩,⟨⟨Z194,Z3816,Z7285,Z194⟩,⟨Z1262,(R Z4748 u76 76),Z1262,Z1262⟩,⟨Z2148,(R Z5692 u106 106),Z2148,Z2148⟩,⟨Z2995,Z6713,Z2995,Z2995⟩⟩,⟨⟨Z406,(R Z4084 u76 76),(R Z7631 u116 116),Z406⟩,⟨(R u94 Z1533 94),(R (R Z4951 u76 76) u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2338,(R (R Z5817 u103 103) u106 106),Z2338,Z2338⟩,⟨(R Z3200 u30 30),Z6861,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z645 79),Z4360,Z7851,(R u79 Z645 79)⟩,⟨(R u40 Z1825 40),Z5148,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2534 113),Z6086,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,Z7010,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R Z7184 u83 83),(R u1 Z36 1)⟩,⟨(R u20 Z925 20),Z4620,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1990,Z5464,Z1990,Z1990⟩,⟨(R u63 Z2814 63),Z6420,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3868,(R (R Z7329 u83 83) u116 116),Z244⟩,⟨Z1308,Z4837,Z1308,Z1308⟩,⟨(R Z2214 u47 47),(R (R Z5731 u96 96) u103 103),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3025 63),Z6738,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4126 u86 86),Z7757,Z459⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R Z5013 u76 76) u103 103),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2355,(R Z5845 u106 106),Z2355,Z2355⟩,⟨(R u94 Z3223 94),Z6892,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4442 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1853,(R Z5172 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2551 49),Z6148,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3433,(R Z7035 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,Z7219,(R u65 Z68 65)⟩,⟨Z1063,(R Z4649 u106 106),Z1063,Z1063⟩,⟨(R u48 (R u40 Z2048 40) 48),(R (R Z5559 u103 103) u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2912,Z6568,Z2912,Z2912⟩⟩,⟨⟨Z284,(R Z4006 u96 96),(R Z7390 u83 83),Z284⟩,⟨(R u92 Z1328 92),Z4874,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u48 Z2247 48),Z5760,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3085,Z6760,Z3085,Z3085⟩⟩,⟨⟨Z502,Z4170,Z7786,Z502⟩,⟨Z1737,(R (R Z5031 u76 76) u103 103),Z1737,Z1737⟩,⟨Z2383,Z5960,Z2383,Z2383⟩,⟨(R u127 Z3256 127),(R Z6914 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4486 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1905,(R (R Z5356 u86 86) u106 106),Z1905,Z1905⟩,⟨(R (R Z2645 u83 83) u116 116),Z6202,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3493,(R Z7062 u83 83),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z7261,(R u65 Z129 65)⟩,⟨Z1129,Z4690,Z1129,Z1129⟩,⟨(R Z2130 u106 106),(R (R Z5625 u103 103) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2961,Z6660,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),Z4046,Z7466,(R u79 Z331 79)⟩,⟨(R (R u92 (R Z1442 u84 84) 92) u96 96),Z4897,(R (R u92 (R Z1442 u84 84) 92) u96 96),(R (R u92 (R Z1442 u84 84) 92) u96 96)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z5789 u103 103) u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3151 127),Z6789,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4286 u86 86) u106 106),(R Z7815 u116 116),(R u79 Z557 79)⟩,⟨Z1799,(R Z5055 u76 76),Z1799,Z1799⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6030,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6962,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z758,(R Z4530 u96 96),Z758,Z758⟩,⟨Z1933,(R (R Z5383 u86 86) u106 106),Z1933,Z1933⟩,⟨(R u113 Z2732 113),(R Z6236 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,Z7133,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z7166,(R u65 Z23 65)⟩,⟨Z864,Z4584,Z864,Z864⟩,⟨Z1969,(R Z5411 u86 86),Z1969,Z1969⟩,⟨Z2782,Z6312,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z206 1),Z3830,Z7289,(R u1 Z206 1)⟩,⟨Z1273,(R Z4761 u106 106),Z1273,Z1273⟩,⟨Z2152,(R Z5711 u96 96),Z2152,Z2152⟩,⟨Z3006,Z6718,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4092 u76 76) u103 103),(R Z7738 u116 116),(R u1 Z424 1)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R Z4972 u76 76) u106 106),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨Z2342,(R (R Z5822 u103 103) u106 106),Z2342,Z2342⟩,⟨(R u94 Z3210 94),Z6873,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4378 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1829 40),Z5154,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2538 113),Z6096,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,Z7014,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,Z7189,(R u1 Z40 1)⟩,⟨(R u20 Z974 20),(R (R Z4624 u103 103) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u40 Z2033 40),(R Z5493 u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z2834 127),(R Z6440 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z262,Z3878,(R Z7358 u83 83),Z262⟩,⟨(R u92 Z1316 92),(R (R Z4851 u96 96) u103 103),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2224,(R (R Z5737 u96 96) u106 106),Z2224,Z2224⟩,⟨(R u127 Z3045 127),Z6744,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z470,Z4140,Z7761,Z470⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5018 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2359 48),(R Z5852 u106 106),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3234 63),Z6897,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4452,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5177 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2575 113),Z6164,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,Z7040,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3722,Z7225,Z87⟩,⟨(R Z1071 u86 86),(R Z4656 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2084,(R Z5567 u106 106),Z2084,Z2084⟩,⟨(R u49 Z2927 49),Z6588,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4014,(R (R Z7396 u83 83) u116 116),(R Z294 u86 86)⟩,⟨(R u94 Z1333 94),(R Z4878 u103 103),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u48 Z2253 48),(R Z5765 u103 103),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3097 u28 28),(R Z6764 u83 83),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4184,Z7792,(R (R Z509 u76 76) u106 106)⟩,⟨Z1757,(R (R Z5036 u76 76) u106 106),Z1757,Z1757⟩,⟨(R (R Z2396 u106 106) u112 112),Z5972,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3260 127),(R Z6922 u83 83),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4496,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1920 u103 103),(R (R (R Z5366 u86 86) u96 96) u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u20 Z2660 20),Z6214,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3510,(R Z7067 u83 83),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3767,Z7267,(R u20 Z158 20)⟩,⟨(R u88 Z1159 88),Z4704,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,(R Z5635 u106 106),Z2135,Z2135⟩,⟨Z2976,Z6676,Z2976,Z2976⟩⟩,⟨⟨Z353,(R (R Z4058 u76 76) u86 86),(R Z7480 u116 116),Z353⟩,⟨Z1447,(R Z4916 u76 76),Z1447,Z1447⟩,⟨Z2302,(R Z5794 u103 103),Z2302,Z2302⟩,⟨(R u127 Z3162 127),Z6840,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z574,(R Z4306 u86 86),Z7836,Z574⟩,⟨(R Z1812 u103 103),(R (R Z5080 u86 86) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2518 49),(R Z6038 u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),Z6992,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4542 u96 96),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1937 40),(R Z5388 u86 86),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2743 113),(R Z6256 u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,Z7139,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z7149 u116 116),(R u1 Z5 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4554,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1942,(R (R Z5396 u86 86) u103 103),Z1942,Z1942⟩,⟨Z2757,(R Z6272 u83 83),Z2757,Z2757⟩⟩,⟨⟨Z180,Z3793,Z7278,Z180⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4732,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2141,(R Z5660 u96 96),Z2141,Z2141⟩,⟨Z2984,(R Z6692 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u88 Z382 88),(R Z4070 u76 76),(R Z7487 u116 116),(R u88 Z382 88)⟩,⟨(R u94 Z1479 94),(R (R Z4942 u76 76) u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2319 u47 47),(R Z5800 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3175,Z6847,Z3175,Z3175⟩⟩,⟨⟨(R Z589 u28 28),(R Z4328 u96 96),(R Z7843 u116 116),(R Z589 u28 28)⟩,⟨Z1818,(R Z5120 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2527 113),Z6064,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,Z6999,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7171 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4596 u106 106),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1974 u104 104),(R Z5447 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2796,(R Z6338 u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z226 65),Z3849,(R Z7297 u83 83),(R u65 Z226 65)⟩,⟨Z1285,(R Z4790 u86 86),Z1285,Z1285⟩,⟨Z2189,(R Z5720 u96 96),Z2189,Z2189⟩,⟨(R Z3015 u106 106),(R Z6728 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4104 u76 76),Z7744,(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5002 u76 76) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2348,(R Z5835 u103 103),Z2348,Z2348⟩,⟨(R u94 Z3216 94),Z6880,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z669,Z4422,Z669,Z669⟩,⟨Z1834,Z5162,Z1834,Z1834⟩,⟨(R u49 Z2544 49),(R Z6106 u83 83),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,Z7027,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,Z7197,(R u1 Z45 1)⟩,⟨Z1023,(R Z4637 u103 103),Z1023,Z1023⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5542,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2859,Z6548,Z2859,Z2859⟩⟩,⟨⟨Z270,Z3885,(R Z7368 u83 83),Z270⟩,⟨(R u94 Z1321 94),(R Z4861 u106 106),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2238,(R Z5751 u96 96),Z2238,Z2238⟩,⟨(R u127 Z3057 127),Z6749,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z478,Z4150,(R Z7766 u116 116),Z478⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5023 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2364 48),Z5882,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3249 127),Z6904,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z715,(R Z4472 u96 96),Z715,Z715⟩,⟨Z1873,Z5192,Z1873,Z1873⟩,⟨(R u49 Z2595 49),Z6174,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,Z7048,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,Z7253,(R u1 Z101 1)⟩,⟨Z1083,(R Z4666 u106 106),Z1083,Z1083⟩,⟨Z2096,(R (R Z5600 u96 96) u103 103),Z2096,Z2096⟩,⟨(R u113 Z2946 113),Z6612,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4024 u106 106),Z7448,(R Z299 u86 86)⟩,⟨(R Z1366 u28 28),(R Z4884 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u48 Z2261 48),(R Z5771 u106 106),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u92 Z3116 92),(R Z6774 u83 83),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4272 u86 86) u96 96),Z7804,(R u15 Z519 15)⟩,⟨(R Z1763 u106 106),(R Z5042 u76 76),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6008,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z6929 u83 83) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4516 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1926 40),(R (R Z5372 u86 86) u96 96),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2706 49),(R Z6224 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3528,Z7097,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7159,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4564 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1956,(R (R Z5401 u86 86) u106 106),Z1956,Z1956⟩,⟨Z2768,(R Z6280 u83 83),Z2768,Z2768⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3800,Z7282,(R (R Z191 u76 76) u84 84)⟩,⟨Z1259,(R (R Z4743 u76 76) u103 103),Z1259,Z1259⟩,⟨Z2145,(R Z5682 u103 103),Z2145,Z2145⟩,⟨Z2990,(R Z6706 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4078 u76 76) u96 96),Z7604,(R u88 Z393 88)⟩,⟨(R u94 Z1483 94),(R (R Z4946 u76 76) u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2329,Z5808,Z2329,Z2329⟩,⟨Z3189,Z6854,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z621 15),(R Z4342 u106 106),(R Z7847 u116 116),(R u15 Z621 15)⟩,⟨Z1822,(R Z5143 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2531 113),Z6080,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z7006 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R Z7179 u83 83),(R u65 Z32 65)⟩,⟨(R Z915 u86 86),Z4612,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u40 Z1980 40),(R (R Z5457 u96 96) u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z2804 u86 86),Z6410,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R (R Z7304 u83 83) u116 116),(R u65 Z237 65)⟩,⟨Z1296,(R Z4819 u106 106),Z1296,Z1296⟩,⟨(R Z2210 u47 47),(R (R Z5726 u96 96) u103 103),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3019 63),(R Z6732 u83 83),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4116 u76 76),Z7754,(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5006 u76 76) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2352 48),(R Z5841 u106 106),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3220,Z6884,Z3220,Z3220⟩⟩,⟨⟨Z689,Z4432,Z689,Z689⟩,⟨Z1838,(R Z5167 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2548 49),Z6132,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,Z7032,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,Z7201,(R u65 Z65 65)⟩,⟨Z1032,(R Z4644 u103 103),Z1032,Z1032⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5552 u106 106),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u88 Z2889 88),(R Z6560 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z275,(R Z3976 u76 76),(R Z7387 u83 83),Z275⟩,⟨(R u94 (R u92 Z1325 92) 94),(R Z4868 u103 103),(R u94 (R u92 Z1325 92) 94),(R u94 (R u92 Z1325 92) 94)⟩,⟨(R u48 Z2243 48),Z5756,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3071,Z6756,Z3071,Z3071⟩⟩,⟨⟨Z484,(R Z4162 u106 106),Z7774,Z484⟩,⟨Z1734,(R Z5028 u76 76),Z1734,Z1734⟩,⟨Z2368,Z5930,Z2368,Z2368⟩,⟨(R u127 Z3253 127),Z6911,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4480,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1893,(R (R Z5341 u86 86) u96 96),Z1893,Z1893⟩,⟨(R u49 Z2610 49),Z6194,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z7052,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,Z7257,(R u65 Z116 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4674,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2121,Z5611,Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z6625,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4040,(R Z7458 u116 116),(R u15 Z318 15)⟩,⟨(R Z1393 u83 83),Z4891,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5780,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3128 63),Z6783,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4280 u86 86),Z7811,(R u79 Z551 79)⟩,⟨Z1786,(R Z5048 u76 76),Z1786,Z1786⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z6020 u116 116),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u63 Z3269 63),Z6937,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4524 u96 96) u103 103),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1930,(R Z5379 u86 86),Z1930,Z1930⟩,⟨(R u49 Z2719 49),Z6230,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3539,Z7128,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z7163,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4578,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1960,(R Z5406 u86 86),Z1960,Z1960⟩,⟨Z2776,(R Z6288 u83 83),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z199 1),Z3817,Z7286,(R u1 Z199 1)⟩,⟨Z1264,(R Z4750 u76 76),Z1264,Z1264⟩,⟨Z2149,(R Z5708 u96 96),Z2149,Z2149⟩,⟨Z2998,Z6714,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z411 1),(R Z4086 u76 76),Z7735,(R u1 Z411 1)⟩,⟨(R u94 Z1536 94),(R Z4967 u76 76),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2339,(R (R Z5818 u103 103) u106 106),Z2339,Z2339⟩,⟨(R Z3201 u30 30),Z6870,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z646 79),Z4366,(R Z7852 u116 116),(R u79 Z646 79)⟩,⟨Z1826,(R Z5149 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2535 113),(R Z6090 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,Z7011,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R (R Z7185 u83 83) u116 116),(R u1 Z37 1)⟩,⟨(R u20 Z926 20),(R (R Z4621 u103 103) u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2003 u47 47),(R (R Z5481 u103 103) u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u63 Z2815 63),Z6428,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3873,(R Z7354 u83 83),Z247⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z4842 u106 106),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2217,(R (R Z5732 u96 96) u106 106),Z2217,Z2217⟩,⟨(R u63 Z3031 63),Z6739,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z460,Z4130,Z7758,Z460⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z5014 u76 76) u106 106),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2356,(R Z5846 u106 106),Z2356,Z2356⟩,⟨Z3224,Z6893,Z3224,Z3224⟩⟩,⟨⟨Z702,(R Z4444 u106 106),Z702,Z702⟩,⟨Z1859,(R Z5173 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2572 113),Z6152,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,Z7036,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,Z7221,(R u65 Z69 65)⟩,⟨Z1064,(R Z4650 u106 106),Z1064,Z1064⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5561 u103 103),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u49 Z2920 49),Z6572,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z286,(R Z4008 u96 96),(R (R Z7392 u83 83) u116 116),Z286⟩,⟨(R u92 Z1329 92),Z4875,(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨(R u48 Z2248 48),(R (R Z5761 u103 103) u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3094 u28 28),(R Z6761 u116 116),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R Z506 u76 76),Z4172,Z7787,(R Z506 u76 76)⟩,⟨Z1750,(R (R Z5033 u76 76) u103 103),Z1750,Z1750⟩,⟨Z2384,Z5964,Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z6915,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4488 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1906,(R (R Z5363 u86 86) u96 96),Z1906,Z1906⟩,⟨(R u20 Z2654 20),Z6204,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3495,(R Z7064 u83 83),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3763,(R Z7262 u116 116),(R Z139 u83 83)⟩,⟨(R Z1153 u24 24),Z4692,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),(R Z5631 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,(R Z6664 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4048,Z7467,(R u79 Z334 79)⟩,⟨(R (R u92 (R Z1443 u76 76) 92) u96 96),(R (R Z4910 u76 76) u96 96),(R (R u92 (R Z1443 u76 76) 92) u96 96),(R (R u92 (R Z1443 u76 76) 92) u96 96)⟩,⟨Z2295,(R Z5790 u103 103),Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z6790 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4288 u86 86) u106 106),Z7817,(R Z562 u76 76)⟩,⟨Z1800,(R Z5056 u76 76),Z1800,Z1800⟩,⟨(R u49 Z2509 49),Z6032,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z6963,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4532 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1934,(R Z5384 u86 86),Z1934,Z1934⟩,⟨(R u113 Z2733 113),(R Z6242 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,(R Z7134 u116 116),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z7167 u116 116),(R u65 Z24 65)⟩,⟨(R u20 Z875 20),Z4586,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1970,(R Z5424 u106 106),Z1970,Z1970⟩,⟨Z2787,Z6328,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z207 1),Z3832,(R Z7290 u116 116),(R u1 Z207 1)⟩,⟨Z1274,Z4763,Z1274,Z1274⟩,⟨Z2153,(R Z5714 u96 96),Z2153,Z2153⟩,⟨Z3009,Z6721,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4096 u76 76) u106 106),Z7739,(R u1 Z426 1)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z4974 u76 76),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨Z2343,(R Z5825 u103 103),Z2343,Z2343⟩,⟨Z3211,Z6874,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z657 79),Z4384,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z1830 40),Z5156,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2540 113),Z6098,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3373,Z7015,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,Z7192,(R u1 Z41 1)⟩,⟨(R u20 Z980 20),(R Z4626 u103 103),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u40 Z2034 40),(R Z5514 u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z2837 127),Z6444,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z263,Z3880,(R (R Z7359 u83 83) u116 116),Z263⟩,⟨(R u92 Z1317 92),(R (R Z4852 u96 96) u106 106),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2225,(R Z5740 u96 96),Z2225,Z2225⟩,⟨(R u127 Z3049 127),(R Z6745 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z471,Z4142,Z7762,Z471⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5019 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2360 48),Z5855,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3237 63),(R Z6898 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,Z4460,Z708,Z708⟩,⟨(R Z1868 u116 116),Z5184,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2576 113),Z6166,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3452,Z7043,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7248,Z88⟩,⟨(R Z1072 u86 86),(R Z4661 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2086,(R Z5569 u106 106),Z2086,Z2086⟩,⟨(R u49 Z2930 49),(R Z6592 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z295,Z4015,(R Z7397 u83 83),Z295⟩,⟨Z1334,(R Z4880 u103 103),Z1334,Z1334⟩,⟨(R u48 Z2254 48),(R Z5766 u103 103),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u92 Z3101 92),(R Z6769 u83 83),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R Z510 u106 106),Z4186,Z7793,(R Z510 u106 106)⟩,⟨(R Z1759 u106 106),(R (R Z5037 u76 76) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5980,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3261 127),(R Z6923 u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4508,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1922,(R (R Z5367 u86 86) u96 96),Z1922,Z1922⟩,⟨(R u20 Z2665 20),Z6216,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3517,Z7074,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3769,Z7268,(R u20 Z160 20)⟩,⟨(R Z1181 u83 83),Z4706,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2137,(R Z5637 u106 106),Z2137,Z2137⟩,⟨Z2977,(R Z6680 u116 116),Z2977,Z2977⟩⟩,⟨⟨Z354,(R (R Z4060 u76 76) u86 86),Z7481,Z354⟩,⟨Z1464,(R Z4918 u76 76),Z1464,Z1464⟩,⟨Z2303,(R Z5795 u103 103),Z2303,Z2303⟩,⟨(R u127 Z3163 127),Z6842,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z580,(R Z4310 u86 86),Z7839,Z580⟩,⟨(R Z1813 u103 103),(R Z5085 u86 86),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2520 49),(R Z6040 u83 83),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3295 127),Z6993,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4544 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1938 40),(R Z5389 u86 86),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2744 113),(R Z6260 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,Z7141,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z7150,(R u1 Z7 1)⟩,⟨(R u79 Z786 79),(R Z4558 u103 103),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1943,(R (R Z5397 u86 86) u106 106),Z1943,Z1943⟩,⟨Z2762,(R Z6274 u83 83),Z2762,Z2762⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3794,Z7279,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4733 u76 76),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2142,Z5663,Z2142,Z2142⟩,⟨Z2986,Z6696,Z2986,Z2986⟩⟩,⟨⟨(R u88 Z385 88),(R Z4072 u76 76),Z7488,(R u88 Z385 88)⟩,⟨(R u94 Z1480 94),(R (R Z4943 u76 76) u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2326,(R Z5801 u106 106),Z2326,Z2326⟩,⟨Z3177,Z6850,Z3177,Z3177⟩⟩,⟨⟨(R Z590 u28 28),Z4332,Z7844,(R Z590 u28 28)⟩,⟨(R u40 Z1819 40),(R Z5139 u96 96),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2528 113),Z6068,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,Z7000,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R Z7173 u83 83),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4602,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1975,(R Z5454 u96 96),Z1975,Z1975⟩,⟨(R Z2801 u86 86),(R Z6340 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R Z7298 u83 83),(R u65 Z227 65)⟩,⟨Z1286,(R (R Z4791 u86 86) u103 103),Z1286,Z1286⟩,⟨Z2191,(R Z5722 u96 96),Z2191,Z2191⟩,⟨(R Z3016 u106 106),Z6729,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4110 u76 76),(R Z7745 u116 116),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5003 u76 76) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2349 48),(R Z5836 u103 103),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3217,(R Z6881 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z671,Z4424,Z671,Z671⟩,⟨(R u40 Z1835 40),Z5164,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2545 49),(R Z6108 u83 83),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,(R Z7028 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,Z7198,(R u65 Z62 65)⟩,⟨Z1025,(R Z4638 u103 103),Z1025,Z1025⟩,⟨(R u40 Z2040 40),(R Z5543 u103 103),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u40 Z2865 40),Z6552,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z271,Z3886,(R (R Z7374 u83 83) u116 116),Z271⟩,⟨Z1322,Z4863,Z1322,Z1322⟩,⟨Z2240,(R Z5753 u103 103),Z2240,Z2240⟩,⟨(R u127 Z3061 127),Z6751,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z480,Z4152,(R Z7767 u116 116),Z480⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5024 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2365,Z5886,Z2365,Z2365⟩,⟨(R u127 Z3250 127),Z6907,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4474,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1880,(R (R Z5316 u86 86) u96 96),Z1880,Z1880⟩,⟨(R u49 Z2596 49),Z6176,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3462,Z7049,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3745,(R Z7254 u116 116),(R u1 Z103 1)⟩,⟨Z1086,(R Z4668 u106 106),Z1086,Z1086⟩,⟨Z2104,(R (R Z5601 u96 96) u106 106),Z2104,Z2104⟩,⟨(R u113 Z2947 113),Z6616,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,Z4030,Z7449,Z300⟩,⟨(R u92 Z1370 92),(R Z4886 u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2262,(R Z5772 u106 106),Z2262,Z2262⟩,⟨(R Z3118 u116 116),(R Z6775 u83 83),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4274 u86 86),Z7807,(R u15 Z525 15)⟩,⟨Z1765,(R Z5044 u76 76),Z1765,Z1765⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6012,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6930 u83 83),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4518 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1927 40),(R Z5373 u86 86),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2707 49),Z6225,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3531,Z7098,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R Z7160 u116 116),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4566,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1957,(R (R Z5402 u86 86) u106 106),Z1957,Z1957⟩,⟨Z2769,(R (R Z6282 u83 83) u116 116),Z2769,Z2769⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3810,Z7283,(R (R Z192 u76 76) u84 84)⟩,⟨Z1260,(R (R Z4744 u76 76) u106 106),Z1260,Z1260⟩,⟨Z2146,(R Z5688 u106 106),Z2146,Z2146⟩,⟨Z2991,(R Z6708 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4080 u76 76) u96 96),Z7621,(R u88 Z396 88)⟩,⟨Z1499,(R (R Z4947 u76 76) u86 86),Z1499,Z1499⟩,⟨Z2330,Z5810,Z2330,Z2330⟩,⟨Z3194,Z6855,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R Z4344 u106 106),Z7848,(R u15 Z622 15)⟩,⟨(R u40 Z1823 40),(R Z5145 u96 96),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2532 113),Z6082,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,Z7007,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R Z7180 u83 83),(R u65 Z34 65)⟩,⟨(R u20 Z922 20),Z4616,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u40 Z1983 40),(R Z5458 u96 96),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z2805 u86 86),Z6412,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3864,(R Z7305 u83 83),(R u65 Z238 65)⟩,⟨Z1297,Z4821,Z1297,Z1297⟩,⟨(R Z2211 u47 47),(R (R Z5727 u96 96) u103 103),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3023 63),Z6733,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4118 u76 76),Z7755,(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5009 u76 76) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2353,(R Z5842 u106 106),Z2353,Z2353⟩,⟨(R u94 Z3221 94),Z6886,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z693,(R Z4438 u103 103),Z693,Z693⟩,⟨Z1846,(R Z5169 u103 103),Z1846,Z1846⟩,⟨(R u49 Z2549 49),Z6136,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,Z7033,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,Z7217,(R u65 Z66 65)⟩,⟨Z1046,(R Z4646 u103 103),Z1046,Z1046⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5554,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u88 Z2900 88),Z6564,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z277,Z3980,(R Z7388 u83 83),Z277⟩,⟨(R u94 (R u92 Z1326 92) 94),(R Z4869 u106 106),(R u94 (R u92 Z1326 92) 94),(R u94 (R u92 Z1326 92) 94)⟩,⟨Z2245,Z5758,Z2245,Z2245⟩,⟨Z3073,Z6758,Z3073,Z3073⟩⟩,⟨⟨Z485,(R Z4164 u106 106),Z7775,Z485⟩,⟨Z1735,(R (R (R Z5029 u76 76) u103 103) u106 106),Z1735,Z1735⟩,⟨Z2373,(R Z5942 u116 116),Z2373,Z2373⟩,⟨(R u127 Z3254 127),Z6912,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4482 u103 103),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1894,(R (R Z5345 u86 86) u106 106),Z1894,Z1894⟩,⟨(R u113 Z2632 113),Z6196,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,(R Z7053 u83 83),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,Z7259,(R u65 Z118 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4684,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2122,(R Z5618 u106 106),Z2122,Z2122⟩,⟨(R u113 Z2956 113),Z6628,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4042,Z7459,(R u15 Z320 15)⟩,⟨(R u92 Z1424 92),Z4893,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5786,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3138 63),Z6784,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4282 u86 86) u103 103),Z7813,(R u79 Z555 79)⟩,⟨Z1788,(R Z5050 u76 76),Z1788,Z1788⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6024,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6941,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4526 u96 96) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1931,(R Z5381 u86 86),Z1931,Z1931⟩,⟨(R u113 Z2727 113),Z6232,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3540,Z7131,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R Z7164 u116 116),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4580,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1967,(R Z5409 u86 86),Z1967,Z1967⟩,⟨Z2778,(R Z6290 u83 83),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R Z7287 u116 116),(R u1 Z200 1)⟩,⟨Z1265,(R Z4752 u86 86),Z1265,Z1265⟩,⟨Z2150,(R (R Z5709 u96 96) u103 103),Z2150,Z2150⟩,⟨Z3002,(R Z6715 u83 83),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),(R Z4088 u76 76),Z7736,(R u1 Z414 1)⟩,⟨(R u94 Z1545 94),(R (R Z4968 u76 76) u96 96),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2340,(R (R Z5820 u103 103) u106 106),Z2340,Z2340⟩,⟨(R Z3203 u30 30),(R Z6871 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z647 79),Z4368,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1827,(R Z5150 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2536 113),(R Z6092 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,Z7012,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R Z7186 u83 83),(R u1 Z38 1)⟩,⟨Z943,(R (R Z4622 u103 103) u106 106),Z943,Z943⟩,⟨(R u40 Z2031 40),(R Z5489 u106 106),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u63 Z2820 63),Z6432,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z255,Z3874,(R Z7356 u83 83),Z255⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4849 u96 96),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2219,(R (R Z5733 u96 96) u106 106),Z2219,Z2219⟩,⟨(R u63 Z3036 63),Z6740,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z463,Z4132,Z7759,Z463⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5015 u76 76),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2357,(R Z5850 u106 106),Z2357,Z2357⟩,⟨(R u63 Z3232 63),Z6895,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4446,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5175 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2573 113),Z6156,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3437,(R Z7037 u83 83),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,Z7222,(R u65 Z70 65)⟩,⟨Z1065,(R Z4652 u106 106),Z1065,Z1065⟩,⟨(R u40 Z2053 40),(R Z5563 u103 103),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u49 Z2921 49),Z6580,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z288,Z4012,(R Z7394 u83 83),Z288⟩,⟨(R u92 Z1330 92),(R (R Z4876 u103 103) u106 106),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u48 Z2249 48),(R Z5762 u103 103),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3095 u28 28),Z6762,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4178,(R Z7788 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1751,(R (R Z5034 u76 76) u103 103),Z1751,Z1751⟩,⟨Z2394,(R Z5966 u83 83),Z2394,Z2394⟩,⟨(R u127 Z3258 127),Z6916,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4490,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1918 u103 103),(R (R Z5364 u86 86) u96 96),(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨(R u20 Z2656 20),Z6210,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3496,(R (R Z7065 u83 83) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z7263,Z141⟩,⟨(R Z1154 u24 24),Z4698,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),(R Z5632 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2966,Z6668,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z340 79),(R Z4050 u76 76),(R Z7476 u116 116),(R u79 Z340 79)⟩,⟨(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u96 96),(R Z4911 u76 76),(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u96 96),(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u96 96)⟩,⟨Z2300,(R Z5791 u103 103),Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z6791,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z567,(R Z4290 u86 86),Z7833,Z567⟩,⟨Z1801,(R (R Z5077 u86 86) u96 96),Z1801,Z1801⟩,⟨(R u49 Z2514 49),Z6034,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6968 u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4534 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1935 40),(R Z5385 u86 86),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2738 113),(R Z6244 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3561,Z7135,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z7168,(R u65 Z25 65)⟩,⟨(R u20 Z876 20),(R Z4590 u103 103),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R Z1971 u104 104),(R Z5432 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2790,Z6332,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z213 1),Z3842,(R Z7291 u116 116),(R u1 Z213 1)⟩,⟨Z1280,Z4766,Z1280,Z1280⟩,⟨Z2154,(R (R Z5717 u96 96) u103 103),Z2154,Z2154⟩,⟨(R Z3012 u106 106),Z6722,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4098 u76 76),Z7740,(R u65 Z434 65)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R Z4980 u76 76) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨Z2344,(R Z5826 u103 103),Z2344,Z2344⟩,⟨(R u94 Z3212 94),(R Z6875 u116 116),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4390 u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 Z1831 40),(R Z5157 u103 103),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2541,Z6100,Z2541,Z2541⟩,⟨Z3375,Z7023,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,Z7193,(R u1 Z42 1)⟩,⟨(R u20 Z986 20),(R Z4628 u103 103),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5532 u96 96),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u127 Z2841 127),Z6448,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z267,Z3881,(R Z7360 u83 83),Z267⟩,⟨(R u92 Z1318 92),(R Z4858 u96 96),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2230,(R Z5744 u96 96),Z2230,Z2230⟩,⟨(R u127 Z3050 127),Z6746,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z472,Z4144,(R Z7763 u116 116),Z472⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5020 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2361 48),Z5860,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3241 63),Z6899,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4466,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5185,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2577 113),Z6168,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3454,Z7044,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,Z7249,(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),(R Z4662 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2089,(R Z5587 u96 96),Z2089,Z2089⟩,⟨(R u49 Z2932 49),Z6596,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4018 u103 103),(R Z7420 u116 116),(R Z296 u86 86)⟩,⟨Z1341,(R Z4881 u103 103),Z1341,Z1341⟩,⟨(R u48 Z2255 48),(R Z5767 u103 103),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u92 Z3107 92),(R Z6770 u83 83),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4188,(R Z7794 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1760 u106 106),(R (R Z5039 u76 76) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2398 u112 112),Z5990,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3262 127),(R Z6924 u83 83),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4510,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1923 u103 103),(R (R Z5368 u86 86) u96 96),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u20 Z2667 20),Z6218,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3524,Z7078,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3771,(R Z7269 u116 116),(R u20 Z161 20)⟩,⟨(R u88 Z1218 88),Z4708,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2138,(R Z5654 u96 96),Z2138,Z2138⟩,⟨Z2978,Z6684,Z2978,Z2978⟩⟩,⟨⟨(R u40 Z360 40),(R Z4062 u76 76),(R Z7483 u116 116),(R u40 Z360 40)⟩,⟨(R Z1470 u30 30),(R Z4920 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2304,(R Z5796 u106 106),Z2304,Z2304⟩,⟨(R u127 Z3164 127),Z6843,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4314,(R Z7840 u116 116),(R Z586 u28 28)⟩,⟨(R Z1814 u103 103),(R Z5095 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2524 49),Z6042,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3316 u96 96) u112 112),Z6996,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4548 u96 96),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1939 40),(R (R (R Z5390 u86 86) u103 103) u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2745 113),(R Z6262 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3577,Z7144,Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34486 ok34486)

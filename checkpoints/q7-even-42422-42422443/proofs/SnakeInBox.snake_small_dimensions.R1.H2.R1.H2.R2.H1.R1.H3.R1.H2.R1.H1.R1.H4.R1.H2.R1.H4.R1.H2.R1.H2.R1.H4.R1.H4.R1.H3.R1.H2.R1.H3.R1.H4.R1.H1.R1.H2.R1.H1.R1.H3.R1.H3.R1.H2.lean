import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s33477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 990910676686569514) (lf 57349)) (node (lf 270351) (lf 7084252365015470014480) (lf 270351) (lf 270351)) (node (lf 14564270279) (lf 864793388674187322) (lf 14564270279) (lf 14564270279)) (node (lf 16980484331) (lf 8117233999950018412552) (lf 16980484331) (lf 16980484331))) (node (node (lf 40133852274697) (lf 3539321) (lf 9003056050843736145988) (lf 40133852274697)) (node (lf 3959808043) (lf 6715398552731947221016) (lf 3959808043) (lf 3959808043)) (node (lf 131955221397648) (lf 1004379691844468744) (lf 131955221397648) (lf 131955221397648)) (node (lf 112434676557187077582389300) (lf 747674506507878412) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224996691971784716) (lf 981874339434151964) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64324987412501) (lf 85767544537116) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765561280206010400794) (lf 122606955348004) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846119099) (lf 7748380189865518874644) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429659287) (lf 1080971125435793466) (lf 14429659287) (lf 14429659287)) (node (lf 4362510365) (lf 1135002771931168814) (lf 4362510365) (lf 4362510365)) (node (lf 7315693605) (lf 122608834625592) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 108856349229092) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1138823) (lf 3227987) (lf 972892980178993202) (lf 1138823)) (node (lf 1564823) (lf 837748699420852240) (lf 1564823) (lf 1564823)) (node (lf 8560262138234951729288) (lf 927847081992372288) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943791) (lf 7231889363602151653384) (lf 16040943791) (lf 16040943791))) (node (node (lf 7379382255801213173892) (lf 107215269134371) (lf 8560280153176907939914) (lf 7379382255801213173892)) (node (lf 303117) (lf 1116976278525083672) (lf 303117) (lf 303117)) (node (lf 51132995624981) (lf 1062972116733624328) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 7231889365801174908940) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 963877534318641198) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 8855301932278463594524) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 127556167467044) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910172) (lf 7453367392674450538516) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 119307280507029) (lf 109964249694280) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564855) (lf 1116994970222805044) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 990899676335603775) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 1098987168514752548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 118760812396600) (lf 4630618117)) (node (lf 10805813393) (lf 864770298930003984) (lf 10805813393) (lf 10805813393)) (node (lf 1663117) (lf 9298276011418640646208) (lf 1663117) (lf 1663117)) (node (lf 16175177961) (lf 1062924286098341896) (lf 16175177961) (lf 16175177961))) (node (node (lf 1946296333) (lf 981891930814890000) (lf 9003056064037875679324) (lf 1946296333)) (node (lf 131403384971431) (lf 8855301930079440338968) (lf 131403384971431) (lf 131403384971431)) (node (lf 1540295949585891350) (lf 1004418175020449804) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 13872496543863466164280) (lf 7305793435686459179020) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46730922074131) (lf 13086916660) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023607) (lf 9298140883638609985564) (lf 66524816023607) (lf 66524816023607)) (node (lf 193522637176864) (lf 945860936248999974) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056415) (lf 1044953870738718740) (lf 2056415) (lf 2056415))) (node (node (lf 6107389979) (lf 119859854393428) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910847266882) (lf 113255335444532) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13282196222757368004680) (lf 1099000918181838922) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162407) (lf 7231889380094826070054) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 972888583340376132) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 9298140877041540218896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43435743043599) (lf 1080983764853276756) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 1044953869933412360) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 981891931351760920) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 9150666008041444212760) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441666201) (lf 105013293023252) (lf 119311441666201) (lf 119311441666201)) (node (lf 2056315) (lf 1098997065730392076) (lf 2056315) (lf 2056315))) (node (node (lf 702645114753925252) (lf 981891933365026870) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 855786745484361882) (lf 9297978763947629002798) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 990896932791222314) (lf 1925351) (lf 1925351)) (node (lf 1056833) (lf 882798990016725028) (lf 1056833) (lf 1056833))) (node (node (lf 6241361933) (lf 684626311687372816) (lf 6241361933) (lf 6241361933)) (node (lf 118210990497927) (lf 1135043453861691444) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 1099008064269221996) (lf 7181262891) (lf 7181262891)) (node (lf 3277113) (lf 7305712387385840779306) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548869) (lf 3162443) (lf 8707908131370195288106) (lf 548869)) (node (lf 516119) (lf 7895909104260166680592) (lf 516119) (lf 516119)) (node (lf 119310502125705) (lf 900822185693216826) (lf 119310502125705) (lf 119310502125705)) (node (lf 1135039063399416036) (lf 801715503818375176) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9740205143286557491204) (lf 3391869) (lf 8117513257211776352326) (lf 9740205143286557491204)) (node (lf 129205167022219) (lf 783709903683698712) (lf 129205167022219) (lf 129205167022219)) (node (lf 47834460741651) (lf 860278797419986952) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104933028083) (lf 882782497342259212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956877) (lf 1134996726765027356) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1116978477548339228) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855819) (lf 14965735460) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 801722101290909716) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 900827140743299136) (lf 14429642887) (lf 14429642887)) (node (lf 8389140509) (lf 837769590141796404) (lf 8389140509) (lf 8389140509)) (node (lf 15906709733) (lf 122610311200824) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 134148203675684) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3359063) (lf 9003074055346641010738) (lf 1204363)) (node (lf 8191210140627507527822) (lf 79170474770448) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175256455500754599946) (lf 963875879145603136) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 8707628889501600137224) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033517067) (lf 878287698908119056) (lf 1062968273408983122) (lf 5033517067)) (node (lf 1433647) (lf 7600878297068635340824) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 122604942032908) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 8117333081340843999244) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570256915) (lf 1135002771930857507) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 8043681221830785957916) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492372788973043740) (lf 129757338239012) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056879) (lf 8560172037099036901396) (lf 1056879) (lf 1056879))) (node (node (lf 119307280490633) (lf 1117002666804314147) (lf 119307280490633) (lf 119307280490633)) (node (lf 17248559265) (lf 105558753935412) (lf 17248559265) (lf 17248559265)) (node (lf 16040911047) (lf 1062972120760156228) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 990907372917112868) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 1098993765584617528) (lf 9463472261)) (node (lf 12953329809) (lf 9150449830861283524624) (lf 12953329809) (lf 12953329809)) (node (lf 1941701) (lf 1080973869248577608) (lf 1941701) (lf 1941701)) (node (lf 1974509) (lf 8117450172732132589576) (lf 1974509) (lf 1974509))) (node (node (lf 9731940485) (lf 878287699444989976) (lf 9731940485) (lf 9731940485)) (node (lf 1974447) (lf 900803493995544600) (lf 1974447) (lf 1974447)) (node (lf 119311441748119) (lf 1044940126306500620) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 8707745985290935238668) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46732801155093) (lf 131954482479156) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279119897) (lf 819750793317351470) (lf 66524279119897) (lf 66524279119897)) (node (lf 942183) (lf 990896932522786854) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 8707854076080038838292) (lf 2023615) (lf 2023615))) (node (node (lf 14698127515) (lf 981902379597906006) (lf 14698127515) (lf 14698127515)) (node (lf 11953940565910645915652) (lf 119852807913524) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257865) (lf 1062972121699680338) (lf 15638257865) (lf 15638257865)) (node (lf 3162411) (lf 972875387187380262) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 8117513256112264724548) (lf 13355786375)) (node (lf 11745419399) (lf 702645108243398680) (lf 11745419399) (lf 11745419399)) (node (lf 16040714443) (lf 1135039055815114836) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 8707854069482969071624) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 878297595318222876) (lf 11745222795) (lf 11745222795)) (node (lf 1089971177395601554) (lf 7084333436405832597532) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311374549144) (lf 1004411578487455764) (lf 119311374549144) (lf 119311374549144)) (node (lf 8255332411) (lf 9003056020057410568204) (lf 8255332411) (lf 8255332411))) (node (node (lf 85772108734596) (lf 864793393975787578) (lf 85772108734596) (lf 85772108734596)) (node (lf 9224227823600260169882) (lf 7600923345159537033262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 1098983323848310826) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 118758664650788) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230797) (lf 7379382255796850196496) (lf 121506572230797) (lf 121506572230797)) (node (lf 7896134315035445444742) (lf 8855301946572114755638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726059) (lf 6272523563778688778248) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 1062942977796014122) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3293515) (lf 118759201636402) (lf 155659)) (node (lf 1319055) (lf 9297861653864642740240) (lf 1319055) (lf 1319055)) (node (lf 13490495625) (lf 9298086856935755857978) (lf 13490495625) (lf 13490495625)) (node (lf 7584211023) (lf 118756382900232) (lf 7584211023) (lf 7584211023))) (node (node (lf 110511187370119) (lf 3383707) (lf 1098997069622706246) (lf 110511187370119)) (node (lf 1053944578863022218) (lf 837753097467363352) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020455122562727954) (lf 122604673761288) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138555110105330) (lf 118756651335692) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9731940489) (lf 878301994572759086) (lf 9731940489) (lf 9731940489)) (node (lf 7852171301) (lf 8855256896282189807644) (lf 7852171301) (lf 7852171301)) (node (lf 9224371956933029675162) (lf 122608834625572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 9002812830075578630164) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31337759301653) (lf 963877535526600768) (lf 31337759301653) (lf 31337759301653)) (node (lf 1024029) (lf 1080963973643681844) (lf 1024029) (lf 1024029)) (node (lf 15906676933) (lf 134155384815672) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 118760409694244) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 990899676335603768) (lf 7158066364012550996100)) (node (lf 270365) (lf 1116971880478572560) (lf 270365) (lf 270365)) (node (lf 15772278987) (lf 1135012667535818816) (lf 15772278987) (lf 15772278987)) (node (lf 1657395039200723052) (lf 972875385174114312) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624254603) (lf 837759150552727568) (lf 9003056058540317540434) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 9297978751853001097240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308438262509879364) (lf 860285394758287372) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577650871) (lf 801717703244398604) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 102265520603188) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 7896134290838605381660) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353181) (lf 1004400584578973734) (lf 16980353181) (lf 16980353181)) (node (lf 14093889000144529899582) (lf 8707754996888236507156) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 972865490711134356) (lf 963883583041880142) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 581699) (lf 1116998268757737524) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1004418178912763974) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 129756868476964) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 134154915053624) (lf 13221666949)) (node (lf 352291) (lf 9298059812248247402512) (lf 352291) (lf 352291)) (node (lf 1941645) (lf 9150666034429723279432) (lf 1941645) (lf 1941645)) (node (lf 1990771) (lf 8117459179931387346952) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 878304192119652376) (lf 1171471) (lf 1171471)) (node (lf 1974417) (lf 9150512885654113337368) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 1099000914021089292) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 8707754992490189996044) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 83418980732527781374738436) (lf 138551552344116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11511308769138242387992) (lf 927837185984856110) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 876579) (lf 1062972118746890278) (lf 876579) (lf 876579)) (node (lf 8658067577) (lf 9003074038853966594068) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 1080983770423492698) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 981902372551442484) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 122610312216668) (lf 16712081641) (lf 16712081641)) (node (lf 3522863) (lf 9002893904764476096550) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 990910678431400004) (lf 13355901063)) (node (lf 15503515783) (lf 7600761203478323494936) (lf 15503515783) (lf 15503515783)) (node (lf 8781650092016033906830) (lf 9298276037806919712880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306159701) (lf 666609713080860684) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892968591) (lf 837759151358033948) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579237) (lf 8855220867485170778140) (lf 31339638579237) (lf 31339638579237)) (node (lf 136354006106264) (lf 122610043224084) (lf 136354006106264) (lf 136354006106264)) (node (lf 16980599027) (lf 81367618846740) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 5838675991) (lf 5838675991)) (node (lf 8389140539) (lf 9150449847353957941294) (lf 8389140539) (lf 8389140539)) (node (lf 8929278100447367282850) (lf 1004411580500721714) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 1098971775351734308) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 8043465042451602014224) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646665) (lf 9150485880549023481910) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 8559919828922833928200) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 8560172049193664806954) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 972885283597484082) (lf 1138821)) (node (lf 1269903) (lf 783705505637187600) (lf 1269903) (lf 1269903)) (node (lf 15638143177) (lf 900825484228100160) (lf 15638143177) (lf 15638143177)) (node (lf 16175194347) (lf 6272640657369000624136) (lf 16175194347) (lf 16175194347))) (node (node (lf 13490004101) (lf 3539327) (lf 8707908146763358076998) (lf 13490004101)) (node (lf 7315218469) (lf 83568521281560) (lf 7315218469) (lf 7315218469)) (node (lf 1089990970752647314) (lf 1004411577682149384) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 1098955282677268492) (lf 2023543) (lf 2023543))) (node (node (lf 1187981) (lf 878307492130979886) (lf 1187981) (lf 1187981)) (node (lf 31339772796967) (lf 9297996768450533867548) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869909) (lf 14497079332) (lf 6241869909) (lf 6241869909)) (node (lf 139104664527069) (lf 990873288056438804) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428900450345598996) (lf 1116998271643877440) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516151) (lf 900822184887795764) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 1004413780731969604) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 1098986069003108388) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 118760543928376) (lf 2483101701)) (node (lf 4362346513) (lf 7084387473004291375120) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 9150566950839874437184) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 891787497708126216) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624369291) (lf 900827137522073616) (lf 1062977069904658536) (lf 13624369291)) (node (lf 16040452267) (lf 7600923333064909127704) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 882810539720867852) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 118756651499532) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013756563) (lf 105557613084724) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 1116978477548601372) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 1004410480183771174) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 8117513229723985657876) (lf 2105567) (lf 2105567))) (node (node (lf 1269787) (lf 1135020368882270286) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 981894675969933364) (lf 1630403) (lf 1630403)) (node (lf 62129454243913) (lf 1062972120894373958) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195173) (lf 1062977062656868388) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 972886384317087812) (lf 1543577607)) (node (lf 1466531) (lf 1080943082922999824) (lf 1466531) (lf 1466531)) (node (lf 15906611341) (lf 1080977167783460942) (lf 15906611341) (lf 15906611341)) (node (lf 8255332435) (lf 972892977360420872) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 927848735823216664) (lf 5301739535) (lf 5301739535)) (node (lf 32439284424723) (lf 1116976278525345816) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061571222) (lf 1004393986301149204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284696) (lf 9002956940865608237068) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 83418980840616371656237060) (lf 878307492667850806) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 32439015923739) (lf 1116988373152989230) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 882810541734133802) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 118758396182564) (lf 1056889) (lf 1056889))) (node (node (lf 51129505521677) (lf 1135039060579942512) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821732469624815622) (lf 1117012562409111604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742795) (lf 1062972122370768988) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 990910676418134054) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 8560280149878373056580) (lf 13745036271623)) (node (lf 15637733513) (lf 8855139800492854706200) (lf 15637733513) (lf 15637733513)) (node (lf 16174932169) (lf 122609103093823) (lf 16174932169) (lf 16174932169)) (node (lf 66528306045013) (lf 7748299120674179547148) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 18143082815497) (lf 927848736091652124) (lf 18143082815497) (lf 18143082815497)) (node (lf 3557187605) (lf 837755296490618908) (lf 3557187605) (lf 3557187605)) (node (lf 67626206978123) (lf 1099000914557960212) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 990873288056274964) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 963877535123947578) (lf 5838921751) (lf 5838921751)) (node (lf 483357) (lf 9298059828740921819182) (lf 483357) (lf 483357)) (node (lf 7047258181) (lf 990896933328093234) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 118759201587236) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489084556) (lf 6420169578360718196752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729259970569) (lf 9150666024534118629430) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194661) (lf 7231790284410349322248) (lf 7584194661) (lf 7584194661)) (node (lf 3293509) (lf 8560181056392919564330) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 1062968270724628522) (lf 90117)) (node (lf 221207) (lf 7379400270195359711248) (lf 221207) (lf 221207)) (node (lf 15638012103) (lf 8043645209526441345082) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091621) (lf 8559955857719852957704) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9003074065242245660740) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 7084333434206809341976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1004384089891045384) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 765688905285795852) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1224996691971784712) (lf 981891931620196380) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 3825639461) (lf 963856087936040988) (lf 3825639461) (lf 3825639461)) (node (lf 12765696388745191374874) (lf 105015306240036) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9298289549712696230074) (lf 9002758786880050085908) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 1116999922454822970) (lf 12282159251) (lf 12282159251)) (node (lf 8389140533) (lf 9150666020136072118318) (lf 8389140533) (lf 8389140533)) (node (lf 7852564549) (lf 122609640030264) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 14495973412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3277139) (lf 9002956961756329164850) (lf 1204359)) (node (lf 1826967) (lf 864770297587728400) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 8855365002464456196160) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7305676339897124077576) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 13086916643) (lf 8707854105766852788298) (lf 1138699)) (node (lf 892965) (lf 1134990677303001112) (lf 892965) (lf 892965)) (node (lf 64327135158341) (lf 1099000913752653832) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 7305676342096147333132) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 981891932828155950) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 9150449837458353291292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 127558314950692) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703836) (lf 7748515297854340235284) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 119307280507017) (lf 963880284506996808) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564847) (lf 1135009369000722484) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 1004423676336767044) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 118760812396580) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 990902974870536248) (lf 2483200005)) (node (lf 12953329821) (lf 7896071233846752313360) (lf 12953329821) (lf 12953329821)) (node (lf 15906463941) (lf 8043708267617806041160) (lf 15906463941) (lf 15906463941)) (node (lf 16175177961) (lf 1098953083654176776) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887580933094851559428) (lf 1080971122617221136) (lf 9003074078436385194076) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 9150449835259330035736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1540295949585793046) (lf 118760074739724) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 13872528070710259417144) (lf 7748515293456293724172) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46731190509587) (lf 117660831105076) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524279136281) (lf 9150666010240467468316) (lf 66524279136281) (lf 66524279136281)) (node (lf 23623368736) (lf 1004418176765280294) (lf 23623368736) (lf 23623368736)) (node (lf 2056383) (lf 1062968269248233492) (lf 2056383) (lf 2056383))) (node (node (lf 10537361555) (lf 131954482479188) (lf 10537361555) (lf 10537361555)) (node (lf 11953868501719538221060) (lf 1080977167783411764) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136905372803303) (lf 118761349333055) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 7305676356389798494246) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 8117477227315245695044) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 9150666003643397701648) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1504262753983479822) (lf 1117012562409111636) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16443662515) (lf 1062968268442927112) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 1080971123154092056) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 9298239960631389061144) (lf 133603213598867) (lf 133603213598867)) (node (lf 136903762043033) (lf 122605479067668) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389615707) (lf 8707854071681992327180) (lf 8389615707) (lf 8389615707))) (node (node (lf 85772108734610) (lf 1080971125167358006) (lf 85772108734610) (lf 85772108734610)) (node (lf 1126004372998078634) (lf 837765193840148526) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 1044940128319766570) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 891806189405683748) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127537679366701088780) (lf 6715299469142098378768) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023109831) (lf 7379562420672666271798) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 1099008066416705644) (lf 16040960235) (lf 16040960235)) (node (lf 3309881) (lf 972875387455815722) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 90119) (lf 3195211) (lf 9003074050948594499626) (lf 90119)) (node (lf 10551816850932691550222) (lf 8043483056850111528976) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 128106595147913) (lf 8855337977568157040698) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 74770549080072) (lf 1957999) (lf 1957999))) (node (node (lf 9740205143287027277828) (lf 3416479) (lf 990910678565617734) (lf 9740205143287027277828)) (node (lf 837765199679471754) (lf 9150368770466037219352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63228026200147) (lf 1004393985495842824) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104933028069) (lf 891789696731217932) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956873) (lf 1135014318951071772) (lf 9731956873) (lf 9731956873)) (node (lf 64325255864357) (lf 1134992876326256668) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855771) (lf 107764957872164) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389566573) (lf 7231925398996240449556) (lf 8389566573) (lf 8389566573))) (node (node (lf 14429905047) (lf 927847087293972544) (lf 14429905047) (lf 14429905047)) (node (lf 434205) (lf 864791188308672564) (lf 434205) (lf 434205)) (node (lf 16443580645) (lf 129755190755384) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 891820483057057828) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3408215) (lf 891820483057057848) (lf 1597579)) (node (lf 1318945) (lf 963849490866274320) (lf 1318945) (lf 1318945)) (node (lf 12175328513094792527882) (lf 981890277923520576) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 801715504221143048) (lf 1974385) (lf 1974385))) (node (node (lf 9597722763) (lf 878297594512916496) (lf 1098997070428012626) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 819738700702728216) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132995510293) (lf 860278797688422412) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 8560054939110678544396) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 1135002771931029550) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 8855337961075482624028) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 134153237332004) (lf 16980353243) (lf 16980353243)) (node (lf 1007735) (lf 9002893894868871446548) (lf 1007735) (lf 1007735))) (node (node (lf 119307817394313) (lf 1117002666804314179) (lf 119307817394313) (lf 119307817394313)) (node (lf 140750441922720) (lf 963875879145439284) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040911015) (lf 1098986074036666436) (lf 16040911015) (lf 16040911015)) (node (lf 3522841) (lf 1098993765584617508) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 120960775323704) (lf 10000343173)) (node (lf 864779649611399312) (lf 9298023783451228373008) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1613965) (lf 1117002666804412488) (lf 1613965) (lf 1613965)) (node (lf 17248952553) (lf 8707745983091911983112) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537279629) (lf 878297595049787416) (lf 10537279629) (lf 10537279629)) (node (lf 16174817455) (lf 8855337958876459368472) (lf 16174817455) (lf 16174817455)) (node (lf 135804250415303) (lf 1044957718492545036) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 9002893890470824935436) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46731190509573) (lf 136350381572148) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524816023577) (lf 837765192095268910) (lf 66524816023577) (lf 66524816023577)) (node (lf 843843) (lf 1004423674323501094) (lf 843843) (lf 843843)) (node (lf 1958111) (lf 9003001981259928535060) (lf 1958111) (lf 1958111))) (node (node (lf 12550627475) (lf 1080981571400237142) (lf 12550627475) (lf 12550627475)) (node (lf 15369576645) (lf 131948912214068) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803301) (lf 1098993770618060882) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359023) (lf 118758396330022) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3506545) (lf 8560235113882099269700) (lf 11208351879)) (node (lf 15503581351) (lf 6715317487938654404632) (lf 15503581351) (lf 15503581351)) (node (lf 13893197967) (lf 1135043453861691476) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 9003001974662858768392) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 89620667072540) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376418857106) (lf 7379481341585722294300) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136354006220952) (lf 1004413777510744084) (lf 136354006220952) (lf 136354006220952)) (node (lf 8255266907) (lf 9003074034455920082956) (lf 8255266907) (lf 8255266907))) (node (node (lf 1237015) (lf 878307492936286266) (lf 1237015) (lf 1237015)) (node (lf 4362559541) (lf 864786791604420654) (lf 4362559541) (lf 4362559541)) (node (lf 1925315) (lf 122607492333618) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 990885382684229668) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 7600743184681767469072) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 9150449851752004452406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 7231754255613330292744) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 1098971775351849002) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3342667) (lf 990889780730855474) (lf 286739)) (node (lf 1564833) (lf 783705503489703952) (lf 1564833) (lf 1564833)) (node (lf 128107668906181) (lf 1080966172667183162) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584210991) (lf 1044909887320260616) (lf 7584210991) (lf 7584210991))) (node (node (lf 13490004103) (lf 3408255) (lf 8560280150977884684358) (lf 13490004103)) (node (lf 8633913991695749628042) (lf 864774695634239512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 882810539452432392) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136355885498596) (lf 990868890009763852) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9731940489) (lf 837765199141748782) (lf 9731940489) (lf 9731940489)) (node (lf 7852171285) (lf 9150404801462079504412) (lf 7852171285) (lf 7852171285)) (node (lf 9224371956933029609626) (lf 122609103093796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 882786895388934164) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 31338296188949) (lf 981891934036115520) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564735) (lf 1116992771199516724) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 891820491177246788) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 990899676335603748) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3539287) (lf 1044942872669356088) (lf 1089541)) (node (lf 2214797329) (lf 1134986279256490000) (lf 2214797329) (lf 2214797329)) (node (lf 13893197963) (lf 8855401031261475225664) (lf 13893197963) (lf 13893197963)) (node (lf 1657395039200723048) (lf 8560090965708674318344) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476787339) (lf 878304191582781456) (lf 1044956074325377116) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 7084387477402337886232) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544200348022960848916) (lf 1004400582834143244) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2039929) (lf 972875385442549772) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 107214866432052) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161174) (lf 8855364982673246896156) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138553297944732) (lf 105014500982822) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 9002902902068126203924) (lf 2105595) (lf 2105595))) (node (node (lf 972861642219094152) (lf 981897981551394894) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 614467) (lf 1135012667535654964) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 122610043633734) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 134154915053604) (lf 3490079) (lf 3490079)))) (node (node (node (lf 882786900221427845) (lf 3228003) (lf 1098999263142838328) (lf 882786900221427845)) (node (lf 417827) (lf 9150512881256066826256) (lf 417827) (lf 417827)) (node (lf 15906611397) (lf 9298239987019668127816) (lf 15906611397) (lf 15906611397)) (node (lf 7852679251) (lf 8707754990291166740488) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973579) (lf 864780748853870616) (lf 1140973579) (lf 1140973579)) (node (lf 131954281660560) (lf 9298086838244058185752) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116066455) (lf 105013292859412) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185305) (lf 9002902897670079692812) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 83418980840616371656237074) (lf 837769597188259894) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1531963) (lf 95663149187118) (lf 1531963) (lf 1531963)) (node (lf 942147) (lf 1098983323579875366) (lf 942147) (lf 942147)) (node (lf 8658067569) (lf 765703198936973348) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 1117012567442522202) (lf 14698373275) (lf 14698373275)) (node (lf 47834058006599) (lf 1080981565829988404) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016073) (lf 129756869156972) (lf 16712016073) (lf 16712016073)) (node (lf 3162419) (lf 972886382303821862) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 1044953873959944260) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 702645110390882328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695945) (lf 122604673818632) (lf 1695945) (lf 1695945)) (node (lf 68727329415253) (lf 6272559594774731063308) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7600842263877932630150) (lf 878304192388087836) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 9150368772665060474908) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 1004423673115541524) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 882786895388770324) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175955) (lf 927848738104918074) (lf 3691175955) (lf 3691175955)) (node (lf 483381) (lf 9298023799943902789678) (lf 483381) (lf 483381)) (node (lf 1876069) (lf 909832140035276850) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 97860293378084) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 8855121781696298680336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259987013) (lf 9150512902146787754038) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 8707493781512778776584) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 8707746001783609655338) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 8560172053591711318066) (lf 1204357)) (node (lf 1564827) (lf 9150368766067990708240) (lf 1564827) (lf 1564827)) (node (lf 14564270217) (lf 8855337980866691924032) (lf 14564270217) (lf 14564270217)) (node (lf 16175194343) (lf 7748380183268449107976) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268844169) (lf 107212852977692) (lf 9003056051943247773766) (lf 10268844169)) (node (lf 352269) (lf 963853888912785432) (lf 352269) (lf 352269)) (node (lf 8929206034056095482002) (lf 1004413776705437704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 6272640659568023879692) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 900827139535339566) (lf 10805715081) (lf 10805715081)) (node (lf 31339772796951) (lf 7379562406379015110684) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369947) (lf 14967046180) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131228) (lf 1062930883168108564) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345598984) (lf 1116999922857476160) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516143) (lf 927843783054671924) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 945863686705791044) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 118760543928356) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3244381) (lf 990900775847247928) (lf 4630585349)) (node (lf 270353) (lf 9150422809263519252496) (lf 270353) (lf 270353)) (node (lf 1663173) (lf 9298140903429819285568) (lf 1663173) (lf 1663173)) (node (lf 16175194349) (lf 118756383064072) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624500363) (lf 927848735286345744) (lf 1099005866923688040) (lf 13624500363)) (node (lf 11745419407) (lf 864774696976515096) (lf 11745419407) (lf 11745419407)) (node (lf 65426781003847) (lf 1004410478438940684) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 990868890009927692) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 107215269134388) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813337) (lf 1134992876326518812) (lf 31339772813337) (lf 31339772813337)) (node (lf 23623368796) (lf 891817740720455718) (lf 23623368796) (lf 23623368796)) (node (lf 2105535) (lf 8560235087493820203028) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 117660831105108) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 1080973869248479284) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 1099000917913403462) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 1099005860212703268) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 8117459212916736180292) (lf 2617319431)) (node (lf 6778429477) (lf 1116971880478834704) (lf 6778429477) (lf 6778429477)) (node (lf 1062970471896088716) (lf 9298276019115222040654) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7718199347) (lf 8117513223126915891208) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239499) (lf 107212584943640) (lf 3154239499) (lf 3154239499)) (node (lf 92487031301390908245950482) (lf 1134990677303263256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061472918) (lf 860280997248581652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521933528) (lf 990910674673303564) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86321931657363) (lf 900827140072210486) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816351084699) (lf 1135002771930906670) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 1004411579963850794) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 1062940778772611108) (lf 8658034753) (lf 8658034753))) (node (node (lf 1946329101) (lf 1135043458626453624) (lf 1946329101) (lf 1946329101)) (node (lf 118211393167559) (lf 1135026961187029044) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 1099000919389798492) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 1044953871946678310) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852209159) (lf 3449251) (lf 8707854102468317904964) (lf 40133852209159)) (node (lf 1908873) (lf 9150287705672744402968) (lf 1908873) (lf 1908873)) (node (lf 1974473) (lf 122609640030271) (lf 1974473) (lf 1974473)) (node (lf 66528305913909) (lf 972858892767887372) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035172900632860393480) (lf 89620667334684) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7852171315) (lf 864776894657495068) (lf 7852171315) (lf 7852171315)) (node (lf 51133398212635) (lf 105014500835364) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 1062930883167944724) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 981886984287633466) (lf 10268893331) (lf 10268893331)) (node (lf 1024059) (lf 963865983540953134) (lf 1024059) (lf 1024059)) (node (lf 7047258149) (lf 1062954527366152242) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 1062947375842476068) (lf 3285391) (lf 3285391))) (node (node (lf 990878240020267148) (lf 702640710196887568) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1477237857281687620) (lf 9298276005921082507318) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 8389533805) (lf 7305577260705321746440) (lf 8389533805) (lf 8389533805)) (node (lf 3342661) (lf 8707755008982864412714) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 8707854088174666743850) (lf 155653)) (node (lf 221199) (lf 7600761199080276983824) (lf 221199) (lf 221199)) (node (lf 13490512009) (lf 8855301948771138011194) (lf 13490512009) (lf 13490512009)) (node (lf 16980517101) (lf 8707529810309797806088) (lf 16980517101) (lf 16980517101))) (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 972888583474593862) (lf 79791760533807327459983364)) (node (lf 102816082649227) (lf 7379481339386699038744) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 105012487553032) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676543674628493180980) (lf 801717702841630732) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1224996691971768328) (lf 1080971123422527516) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 3825639445) (lf 981870486713958428) (lf 3825639445) (lf 3825639445)) (node (lf 12765696388745191309338) (lf 122607492284452) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2072701) (lf 765693304271880212) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 1135009371618508858) (lf 14429642899) (lf 14429642899)) (node (lf 532509) (lf 9298239972726016966702) (lf 532509) (lf 532509)) (node (lf 7852564517) (lf 14497079352) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 120952453529636) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 3391829) (lf 1044953872751984690) (lf 1335431)) (node (lf 1564815) (lf 900799095143563280) (lf 1564815) (lf 1564815)) (node (lf 58829979639883) (lf 9150512907644345892928) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 972870987127537672) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 119859854393379) (lf 990910679370924114) (lf 5033271307)) (node (lf 7315169293) (lf 7084369463003828371480) (lf 7315169293) (lf 7315169293)) (node (lf 46734814781461) (lf 1004384090159480844) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 7748398199865981878284) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 1080971124630487086) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 9298023790048298139676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820701) (lf 129749620351012) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609204256988) (lf 972885281584218132) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88520954912905) (lf 981894683016511560) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 900825483422728244) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 1044942878508122180) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 1062960569982205988) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 118761349333048) (lf 4630683653)) (node (lf 10805780625) (lf 8043645186436697161744) (lf 10805780625) (lf 10805780625)) (node (lf 15906463885) (lf 9150512912042392404040) (lf 15906463885) (lf 15906463885)) (node (lf 17248952557) (lf 7748515291257270468616) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731940491) (lf 1116999919636250640) (lf 9731940491) (lf 9731940491)) (node (lf 1581231) (lf 9298023787849274884120) (lf 1581231) (lf 1581231)) (node (lf 119311441748167) (lf 122610043158540) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710125199416) (lf 972885281047347212) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 29139004497941) (lf 119852807651363) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 9298239962830412316700) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 118760074952742) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 1098997066267262996) (lf 2023663) (lf 2023663))) (node (node (lf 10537361547) (lf 136352529055828) (lf 10537361547) (lf 10537361547)) (node (lf 11953940559313576148996) (lf 1117005965339246644) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915977) (lf 122610043732050) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309863) (lf 972870989140803622) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3375473) (lf 9002920942854914785348) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 9298275985030361579536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1504262753983447054) (lf 1135026961187029076) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16577880275) (lf 1098997065461956616) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 1116999920173121560) (lf 9731956871) (lf 9731956871)) (node (lf 837769598262853778) (lf 9298275989428408090648) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136903761928345) (lf 882810540257738772) (lf 136903761928345) (lf 136903761928345)) (node (lf 8389615675) (lf 9003001976861882023948) (lf 8389615675) (lf 8389615675))) (node (node (lf 83572884127876) (lf 1116999922186387510) (lf 83572884127876) (lf 83572884127876)) (node (lf 1126004372998078618) (lf 9150422825756193669166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 1062954526829281322) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 909820588183601188) (lf 17249050865) (lf 17249050865))) (node (node (lf 86322065875085) (lf 6862873421732043227152) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 7600923349557583544374) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 5460866824533992112136) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 882798990016839722) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3244363) (lf 882803388063350834) (lf 155655)) (node (lf 1319067) (lf 8855139796094808195088) (lf 1319067) (lf 1319067)) (node (lf 14564270277) (lf 9150485882748046737466) (lf 14564270277) (lf 14564270277)) (node (lf 7584211051) (lf 882780298319003656) (lf 7584211051) (lf 7584211051))) (node (node (lf 84122371432583) (lf 3506557) (lf 1044953874094161990) (lf 84122371432583)) (node (lf 1053944579064422562) (lf 9297942723055982067736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020456222141603906) (lf 860280996443275272) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863588) (lf 909804095509135372) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187983) (lf 95668450787374) (lf 1187983) (lf 1187983)) (node (lf 64325255864341) (lf 7084369465202851627036) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675210) (lf 122608700391460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389566557) (lf 7748434233061047418900) (lf 8389566557) (lf 8389566557))) (node (node (lf 7896026202252887867526) (lf 927848738507571264) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1024053) (lf 900819985864507444) (lf 1024053) (lf 1024053)) (node (lf 15638241477) (lf 129757338239032) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 909834881834975268) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3424599) (lf 945863679390810168) (lf 1335443)) (node (lf 2214830105) (lf 981863889644191760) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 1080969471202066496) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242088) (lf 7231925392399170682888) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 107212047810576) (lf 8560280157574954451026) (lf 10403029131)) (node (lf 11142328850567594852390) (lf 8855256894083166552088) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045589) (lf 1004393985764278284) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 8707628891700623392780) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 1135014320159031342) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 9150485866255372320796) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 134155384815652) (lf 14832853149) (lf 14832853149)) (node (lf 1007727) (lf 8117459186528457113620) (lf 1007727) (lf 1007727))) (node (node (lf 720660063086346376) (lf 1117002671837872200) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1597507) (lf 981890277923356724) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 1099000917779185732) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 120960775323684) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 127557845188664) (lf 13221568645)) (node (lf 303139) (lf 8855337954478412857360) (lf 303139) (lf 303139)) (node (lf 1941725) (lf 1135017065582329928) (lf 1941725) (lf 1941725)) (node (lf 1974505) (lf 9002893888271801679880) (lf 1974505) (lf 1974505))) (node (node (lf 10537246853) (lf 107212584681496) (lf 10537246853) (lf 10537246853)) (node (lf 1581201) (lf 9150485864056349065240) (lf 1581201) (lf 1581201)) (node (lf 119311441649815) (lf 1062954524816015372) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283625) (lf 972886380558991372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 46732801187861) (lf 136352529055796) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511308769138242404404) (lf 864786790262145070) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 843811) (lf 1044940128051331110) (lf 843811) (lf 843811)) (node (lf 1958079) (lf 8707908119275567382548) (lf 1958079) (lf 1958079))) (node (node (lf 14698111123) (lf 1117010368419266646) (lf 14698111123) (lf 14698111123)) (node (lf 15369543813) (lf 136347495596084) (lf 15369543813) (lf 15369543813)) (node (lf 16712016101) (lf 1099000918718709842) (lf 16712016101) (lf 16712016101)) (node (lf 3457327) (lf 7748515307749944885286) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3539313) (lf 8707809066472044118084) (lf 13355835527)) (node (lf 12282290311) (lf 7084252369413516525592) (lf 12282290311) (lf 12282290311)) (node (lf 16040714439) (lf 9298239996915272777818) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 8707908112678497615880) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 107212853116956) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 7600842270470639566876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1117012018962432152) (lf 945860935041040404) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8255135803) (lf 765693303332306964) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910035) (lf 900822190994817082) (lf 1677910035) (lf 1677910035)) (node (lf 532539) (lf 7896071250339426730030) (lf 532539) (lf 532539)) (node (lf 1990851) (lf 882810542271004722) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 1044928579017981988) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682645) (lf 684626313834856464) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466154191170060422) (lf 9298023804341949300790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 7305541231908302716936) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 7305793452179133595690) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 1098976173398360114) (lf 77978150488493595035746308)) (node (lf 1826977) (lf 6862972500923845558288) (lf 1826977) (lf 1826977)) (node (lf 119310502109321) (lf 9150666026733141884986) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960527) (lf 1062924286098178056) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268778629) (lf 3473791) (lf 8707854103567829532742) (lf 10268778629)) (node (lf 352293) (lf 900803493190074392) (lf 352293) (lf 352293)) (node (lf 981902380672499858) (lf 1004410478170505224) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138554908754148) (lf 1044912086343516172) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10805715085) (lf 878304193596047406) (lf 10805715085) (lf 10805715085)) (node (lf 64324987297813) (lf 7084387479601361141788) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956382669815962) (lf 115461539381284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 945837291111645204) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759285257) (lf 1080969474624847936) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 1135007169977434164) (lf 532543) (lf 532543)) (node (lf 1099008067021611204) (lf 1004411581708681284) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375377) (lf 1044942872669356068) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3359067) (lf 1062957271447273528) (lf 872488965)) (node (lf 4362346521) (lf 7084369458605781860368) (lf 4362346521) (lf 4362346521)) (node (lf 15772377291) (lf 9150548936441364922432) (lf 15772377291) (lf 15772377291)) (node (lf 1657395039200706664) (lf 9002812823478508863496) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624270987) (lf 864780748316999696) (lf 1062970472834891868) (lf 13624270987)) (node (lf 11745452199) (lf 837753099212242968) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509879316) (lf 105012756152332) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528440393833) (lf 9002812825677532119052) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013723795) (lf 105557411659811) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220062870) (lf 981870486714220572) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827035) (lf 122606687027238) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 9002920916466635718676) (lf 2105591) (lf 2105591))) (node (node (lf 972865490711134344) (lf 1080977173353726030) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 680003) (lf 109956800512052) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 1004423676470984774) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 1062970465587003428) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3309923) (lf 1062977062656868408) (lf 1105927)) (node (lf 1368227) (lf 9298086833846011674640) (lf 1368227) (lf 1368227)) (node (lf 14832672909) (lf 9298276015816687157320) (lf 14832672909) (lf 14832672909)) (node (lf 7852679219) (lf 9002902895471056437256) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 878307490654584856) (lf 1140973575) (lf 1140973575)) (node (lf 1466419) (lf 981868287690965016) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 122605478903828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360920) (lf 972888579582279692) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 83418980840614172431630340) (lf 878304194132918326) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959840811) (lf 981880382318608430) (lf 3959840811) (lf 3959840811)) (node (lf 106994141370981130044981282) (lf 1099000915765919782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056893) (lf 91263223513124) (lf 1056893) (lf 1056893))) (node (node (lf 1286173) (lf 1135026965952036954) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 1135024762163740724) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579048063176) (lf 129757339123820) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195187) (lf 972892979373686822) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 1062968272469459012) (lf 7305658333200028598407)) (node (lf 1368201) (lf 7895909108658213191704) (lf 1368201) (lf 1368201)) (node (lf 1974479) (lf 122605479125012) (lf 1974479) (lf 1974479)) (node (lf 68727597867093) (lf 666609714423037964) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 864780749122306076) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 9297942725255005323292) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278219) (lf 1062972117538930708) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 945837291111481364) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838659603) (lf 107214866645050) (lf 5838659603) (lf 5838659603)) (node (lf 3959857181) (lf 900815588623450158) (lf 3959857181) (lf 3959857181)) (node (lf 7315726437) (lf 1004418177570586674) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 882803388063301668) (lf 3195139) (lf 3195139))) (node (node (lf 8117288054694580748428) (lf 9150269686876188377104) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 1080963973643927606) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 9002641686692668473352) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 9002893906963499352106) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 972886383109128242) (lf 1335429)) (node (lf 1826971) (lf 9297942718657935556624) (lf 1826971) (lf 1826971)) (node (lf 15638012041) (lf 9150485886046581620800) (lf 15638012041) (lf 15638012041)) (node (lf 16175194319) (lf 972868788104249352) (lf 16175194319) (lf 16175194319))) (node (node (lf 110511187435657) (lf 13086654499) (lf 8117513259410799607882) (lf 110511187435657)) (node (lf 892971) (lf 981868287690702872) (lf 892971) (lf 892971)) (node (lf 51132995625029) (lf 1004418174752014344) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 8707610877302113878028) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 927848737299611694) (lf 1187977) (lf 1187977)) (node (lf 65424767508531) (lf 7600923335263932383260) (lf 65424767508531) (lf 65424767508531)) (node (lf 6241869853) (lf 120959097602084) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975724) (lf 1098959680723943444) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330428900450345582600) (lf 1135012670153392192) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1581247) (lf 102260219002932) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 1004418178778546244) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 1044943972181000228) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 1044943972181000248) (lf 1409392645)) (node (lf 532513) (lf 7379562399781945344016) (lf 532513) (lf 532513)) (node (lf 1810635) (lf 9150666030031676768320) (lf 1810635) (lf 1810635)) (node (lf 16175194345) (lf 990866690986672136) (lf 16175194345) (lf 16175194345))) (node (node (lf 7453250302387237781643) (lf 107212048072720) (lf 1099008065946943596) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 7896071238244798824472) (lf 16040452263) (lf 16040452263)) (node (lf 1540295949585891398) (lf 1004411577950584844) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 13872528070710259515496) (lf 1062926485121597452) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161436819) (lf 109964249595956) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136309) (lf 8855419025868775440412) (lf 66524279136309) (lf 66524279136309)) (node (lf 23623073824) (lf 1004411579695415334) (lf 23623073824) (lf 23623073824)) (node (lf 2056439) (lf 9002956945263654748180) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 119852807913507) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 1117002666804314164) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 1004418179181199434) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 1099008059235991588) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 8707755023276515573828) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 1134986279256752144) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 981902372551442516) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 9002956938666584981512) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 963859940656201752) (lf 5301723147) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 8855401009271242670104) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 860285395295158292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186392) (lf 1044953870201847820) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 86321931657349) (lf 927848737836482614) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001260109995) (lf 7084369475098456277038) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 945860936517435434) (lf 1876163) (lf 1876163)) (node (lf 1056881) (lf 801734195516096548) (lf 1056881) (lf 1056881))) (node (node (lf 51129237020685) (lf 5756068777307456864272) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486189767) (lf 1117024657037197364) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449960523) (lf 1062977068226936936) (lf 7449960523) (lf 7449960523)) (node (lf 3424567) (lf 1062968270456193062) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271621) (lf 3473785) (lf 9003002007648207601732) (lf 13745036271621)) (node (lf 15570616456) (lf 9297861658262689251352) (lf 15570616456) (lf 15570616456)) (node (lf 1646737) (lf 14967046207) (lf 1646737) (lf 1646737)) (node (lf 68727329169461) (lf 8707529812508821061644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035172900632860393480) (lf 107212853379100) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 29140480991253) (lf 900805692213329948) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626072694859) (lf 122606686879780) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 1098959680723779604) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 981891933633462330) (lf 10268893319) (lf 10268893319)) (node (lf 8389091357) (lf 1080959575597416494) (lf 8389091357) (lf 8389091357)) (node (lf 7852630117) (lf 1099000916571226162) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 1098976173398310948) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489035404) (lf 6715317483540607893520) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13490512069) (lf 7379562422871689527354) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314408036) (lf 7748299118475156291592) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162439) (lf 972892979642122282) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3424585) (lf 9003001993354556440618) (lf 286725)) (node (lf 188431) (lf 702640712344371216) (lf 188431) (lf 188431)) (node (lf 128107668906183) (lf 9298023806540972556346) (lf 128107668906183) (lf 128107668906183)) (node (lf 16980484325) (lf 765686706262540296) (lf 16980484325) (lf 16980484325))) (node (node (lf 9740205138888510980100) (lf 3244411) (lf 972892981521170502) (lf 9740205138888510980100)) (node (lf 129205167055019) (lf 7600842268271616311320) (lf 129205167055019) (lf 129205167055019)) (node (lf 63227757764691) (lf 122604673597448) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434676557187076642734132) (lf 76969572335628) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731956877) (lf 1116999920441557020) (lf 9731956877) (lf 9731956877)) (node (lf 7852204085) (lf 1080949679992504348) (lf 7852204085) (lf 7852204085)) (node (lf 138003542139091) (lf 12818251812) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558109) (lf 8707628896098669903892) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12282159239) (lf 1135014320964337722) (lf 12282159239) (lf 12282159239)) (node (lf 1024065) (lf 9298276001523035996206) (lf 1024065) (lf 1024065)) (node (lf 6778560549) (lf 14967046200) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 129749620293668) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3424597) (lf 1098997068280528946) (lf 1597575)) (node (lf 1826959) (lf 927820693310439440) (lf 1826959) (lf 1826959)) (node (lf 58829174300683) (lf 9298086860234290741312) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040714415) (lf 8560054936911655288840) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033287691) (lf 878285499884830736) (lf 1044953874899468370) (lf 5033287691)) (node (lf 892941) (lf 7379517368183718068248) (lf 892941) (lf 892941)) (node (lf 64327135158293) (lf 105012755988492) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 972870987395973132) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 1116999921649516590) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730988573316399126) (lf 900805693018800156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369885) (lf 129755190755364) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 8117450179329202356244) (lf 1056887) (lf 1056887))) (node (node (lf 119307817394325) (lf 1080973874818842696) (lf 119307817394325) (lf 119307817394325)) (node (lf 11806492703664705568800) (lf 927847081589604404) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257831) (lf 1062957277017636932) (lf 15638257831) (lf 15638257831)) (node (lf 3473689) (lf 118761349333028) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 990907372917112888) (lf 4630814725)) (node (lf 12953329817) (lf 8855301925681393827856) (lf 12953329817) (lf 12953329817)) (node (lf 1810629) (lf 981894675970031688) (lf 1810629) (lf 1810629)) (node (lf 17248952557) (lf 972885280778911752) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537246859) (lf 1135014318145765392) (lf 10537246859) (lf 10537246859)) (node (lf 1433745) (lf 7600959361861928157208) (lf 1433745) (lf 1433745)) (node (lf 135804250415315) (lf 1004423672578670604) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 8560172032700990390284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46731190542357) (lf 119859854393396) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023605) (lf 9298275991627431346204) (lf 66524816023605) (lf 66524816023605)) (node (lf 876647) (lf 122610043371558) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 8560280123490093989908) (lf 2023647) (lf 2023647))) (node (node (lf 12550643867) (lf 138551552344148) (lf 12550643867) (lf 12550643867)) (node (lf 97926681115941660810297348) (lf 1135020364117164084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712016103) (lf 1004423677276291154) (lf 16712016103) (lf 16712016103)) (node (lf 3326247) (lf 8707628905994274553894) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 972892981386952772) (lf 11208302727)) (node (lf 12282355879) (lf 6420169582758764707864) (lf 12282355879) (lf 12282355879)) (node (lf 13893198023) (lf 1117024657037197396) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 8560280116893024223240) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 1135014318682636312) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376620322978) (lf 783712100559470620) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 136354006221000) (lf 1004410478975811604) (lf 136354006221000) (lf 136354006221000)) (node (lf 8255332443) (lf 8707908114877520871436) (lf 8255332443) (lf 8255332443))) (node (node (lf 85771907383428) (lf 1135014320695902262) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998013082) (lf 7379562416274619760686) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892515) (lf 1062972119015325738) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 945849385739436068) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230805) (lf 7084234350616960499728) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489772093634) (lf 864791189650931766) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726091) (lf 630578717038575624) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 118758664765482) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286727) (lf 3260747) (lf 891810587452309554) (lf 286727)) (node (lf 1319063) (lf 9150287701274697891856) (lf 1319063) (lf 1319063)) (node (lf 15638012101) (lf 9298059835337991585850) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 891787497707962376) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268778631) (lf 3359103) (lf 1062968272603676742) (lf 10268778631)) (node (lf 1053937981793255562) (lf 819738698689445912) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438002440724053245970) (lf 860285394489851912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 945832893064970252) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88520417976457) (lf 107214061076526) (lf 88520417976457) (lf 88520417976457)) (node (lf 3557072917) (lf 819740899725983772) (lf 3557072917) (lf 3557072917)) (node (lf 8191345281055680184474) (lf 108864469516324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 972875385979420692) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1253401) (lf 107215269298240) (lf 1253401) (lf 1253401)) (node (lf 8389042205) (lf 100061195714612) (lf 8389042205) (lf 8389042205)) (node (lf 16443613413) (lf 134153237332024) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 945863679390810148) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3473751) (lf 118760409694264) (lf 1597587)) (node (lf 2214830097) (lf 1080943082922737680) (lf 2214830097) (lf 2214830097)) (node (lf 14698537163) (lf 1116998268757901376) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792662171752) (lf 7305712368694143107080) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476770955) (lf 878301992559493136) (lf 9003002015344788996178) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 9150404799263056248856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 860280996711710732) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 9002776796880513089548) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 107214597963828) (lf 10403094675) (lf 10403094675)) (node (lf 855784546461073558) (lf 9298059818845317169180) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139103053766813) (lf 860285396503117862) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 8560181044298291658772) (lf 974959) (lf 974959))) (node (node (lf 7969714099905612644488) (lf 113262784577614) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 565315) (lf 1080969471201902644) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1004413780866187334) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 127557845188644) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 129756868476984) (lf 10000375941)) (node (lf 319523) (lf 9150485859658302554128) (lf 319523) (lf 319523)) (node (lf 1810573) (lf 9150566955237920948296) (lf 1810573) (lf 1810573)) (node (lf 2105585) (lf 972886380290555912) (lf 2105585) (lf 2105585))) (node (node (lf 702640716170477700) (lf 878301993096364056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1974465) (lf 9298059816646293913624) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 1098983321835044876) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 8560181039900245147660) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 83417800140907063963435012) (lf 138549404860468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511308765289750364184) (lf 900815587817979950) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 942187) (lf 1062954526560845862) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 9003056024455457079316) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627467) (lf 1135024766928781398) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 138546787287092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241481) (lf 120960775323711) (lf 15638241481) (lf 15638241481)) (node (lf 3506479) (lf 972885282792177702) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3178869) (lf 9002956971651933814852) (lf 11208417415)) (node (lf 15503646887) (lf 7379400274593406222360) (lf 15503646887) (lf 15503646887)) (node (lf 13893165199) (lf 9298276025712291807322) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 9003056017858387312648) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 878301993364799516) (lf 13892706439) (lf 13892706439)) (node (lf 3825639475) (lf 783712102706954268) (lf 3825639475) (lf 3825639475)) (node (lf 1117012018962432152) (lf 1004418175557320724) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 114248065300118170422165562) (lf 801722100888141844) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 3691192343) (lf 900827140340645946) (lf 3691192343) (lf 3691192343)) (node (lf 4362559517) (lf 8855301942174068244526) (lf 4362559517) (lf 4362559517)) (node (lf 1990819) (lf 1004410480989077554) (lf 1990819) (lf 1990819)) (node (lf 1157563659344281792) (lf 1062942977795899428) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 121506840682637) (lf 7895891089861657165840) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 8855337975369133785142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 972854494452875272) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 972885283060613162) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 7305793456577180106802) (lf 1106053)) (node (lf 1269911) (lf 7084333429808762830864) (lf 1269911) (lf 1269911)) (node (lf 128106595131529) (lf 7600959383852160712768) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449731119) (lf 1098953083654012936) (lf 7449731119) (lf 7449731119))) (node (node (lf 110511187370117) (lf 3506559) (lf 9003002008747719229510) (lf 110511187370117)) (node (lf 2885984269) (lf 927825091356950552) (lf 2885984269) (lf 2885984269)) (node (lf 1089988771729391762) (lf 891817738707189768) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138555110105316) (lf 1062926485121433612) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10805715085) (lf 864786796906020910) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 7379535384781250838556) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 122609640030244) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 118757188370452) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330320810210796666888) (lf 1080971125838446656) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516155) (lf 864793387331960884) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 909834889686761540) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 1062957271447273508) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1098986069003108408) (lf 1409359877)) (node (lf 270361) (lf 9150404794865009737744) (lf 270361) (lf 270361)) (node (lf 14698504331) (lf 9298122889031309770816) (lf 14698504331) (lf 14698504331)) (node (lf 132507192107241) (lf 882780298319167496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476885643) (lf 878307490117713936) (lf 1098999269853921372) (lf 11476885643)) (node (lf 11745452175) (lf 7379562404179991855128) (lf 11745452175) (lf 11745452175)) (node (lf 12544308438262509764628) (lf 122604942196748) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528440295481) (lf 882782497342423052) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161207443) (lf 105564055535668) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1080949679992766492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 882810541465698342) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 972892978165727252) (lf 2105583) (lf 2105583))) (node (node (lf 972865490711117960) (lf 1117005970372755534) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1614019) (lf 963880277192015924) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 1044943978019749958) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 1098999263142838308) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1099008059235991608) (lf 1006706695)) (node (lf 1400995) (lf 981863889644453904) (lf 1400995) (lf 1400995)) (node (lf 15906414733) (lf 981897974504915022) (lf 15906414733) (lf 15906414733)) (node (lf 7986896947) (lf 972888579313844232) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 900827138058944536) (lf 3154255887) (lf 3154255887)) (node (lf 32439284441139) (lf 1080947480969510936) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191327264458147414166) (lf 860278798225293332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284712) (lf 972892977628856332) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 83418980840616371454885892) (lf 864791194952532022) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3959775259) (lf 1080959575597154350) (lf 3959775259) (lf 3959775259)) (node (lf 1892581) (lf 860285396771553322) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 882796790993436708) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237069837) (lf 1117024662070427760) (lf 51129237069837) (lf 51129237069837)) (node (lf 98531217785703672605851654) (lf 1080983764853276724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 134155385634932) (lf 1925227) (lf 1925227)) (node (lf 3277107) (lf 9002956955159259398182) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1098997069488488516) (lf 1122313)) (node (lf 1908903) (lf 8043483061248158040088) (lf 1908903) (lf 1908903)) (node (lf 1695889) (lf 122608834625599) (lf 1695889) (lf 1695889)) (node (lf 68727597867061) (lf 7231790286609372577804) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 878307490923020316) (lf 9346855575561) (lf 9346855575561)) (node (lf 3557187621) (lf 819740897712701468) (lf 3557187621) (lf 3557187621)) (node (lf 51133398278171) (lf 1098983322371915796) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598971) (lf 118757188206612) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659591) (lf 963872585778118714) (lf 5838659591) (lf 5838659591)) (node (lf 8389091381) (lf 9150485876150976970798) (lf 8389091381) (lf 8389091381)) (node (lf 7852597349) (lf 122610043469874) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 891810587452260388) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084564) (lf 9297843639466133225488) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259986953) (lf 1116992771199762486) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 666607514057605128) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 972886382572257322) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 8560181060790966075442) (lf 1597573)) (node (lf 1237135) (lf 819734300642934800) (lf 1237135) (lf 1237135)) (node (lf 128107668906121) (lf 9298059838636526469184) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943823) (lf 6567806576947399835656) (lf 16040943823) (lf 16040943823))) (node (node (lf 13490135177) (lf 107214866432035) (lf 1062968272872112202) (lf 13490135177)) (node (lf 7315218445) (lf 1080947480969248792) (lf 7315218445) (lf 7315218445)) (node (lf 64327672045651) (lf 122610043125768) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 765688906225369100) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 107214061338670) (lf 1319057) (lf 1319057)) (node (lf 65424767508519) (lf 864776895999770652) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398294557) (lf 122610311200804) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975708) (lf 7305793440084505690132) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84122774184073) (lf 1135014321366990912) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564859) (lf 981886979388424244) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 122610043617348) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 1062958370958917668) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 1098987168514752568) (lf 2483134469)) (node (lf 10805813401) (lf 7600923328666862616592) (lf 10805813401) (lf 10805813401)) (node (lf 1941707) (lf 9298239982621621616704) (lf 1941707) (lf 1941707)) (node (lf 1974511) (lf 1044909887320424456) (lf 1974511) (lf 1974511))) (node (node (lf 1155085) (lf 963877532305375248) (lf 8707908158857985982556) (lf 1155085)) (node (lf 96218744414351) (lf 8043645190834743672856) (lf 96218744414351) (lf 96218744414351)) (node (lf 1540278906820018198) (lf 945860934504169484) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 13872528070710259515448) (lf 1098955282677432332) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220629) (lf 113262784528436) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 9150566931048665137180) (lf 35737953558553) (lf 35737953558553)) (node (lf 193522637176864) (lf 1004413778718703654) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056431) (lf 990910675210174484) (lf 2056431) (lf 2056431))) (node (node (lf 6107127827) (lf 119857706909780) (lf 6107127827) (lf 6107127827)) (node (lf 1613893) (lf 1135017065582231604) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 122610043666506) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326245) (lf 765703199876530214) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3178861) (lf 9002902928456405270596) (lf 4764917767)) (node (lf 1368103) (lf 9150566924451595370512) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 1080981565829988436) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 990910674404868104) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723143) (lf 963877532842246168) (lf 5301723143) (lf 5301723143)) (node (lf 102816619585683) (lf 8855419023669752184856) (lf 102816619585683) (lf 102816619585683)) (node (lf 136903762043081) (lf 1004400583371014164) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410180968664) (lf 1062968268711362572) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 702645114753925252) (lf 107214598209590) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 138001260044443) (lf 9150404811357684154414) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 118760074985514) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 93462246801444) (lf 8657969217) (lf 8657969217))) (node (node (lf 6241361941) (lf 6420151563962208682000) (lf 6241361941) (lf 6241361941)) (node (lf 127008023060679) (lf 1135039055815114804) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255266891) (lf 1062977070374420584) (lf 8255266891) (lf 8255266891)) (node (lf 3506487) (lf 7231925411090868355114) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133315338245) (lf 3506553) (lf 8707908145663846449220) (lf 40133315338245)) (node (lf 1400875) (lf 783709901536215064) (lf 1400875) (lf 1400875)) (node (lf 1974417) (lf 860264503768612872) (lf 1974417) (lf 1974417)) (node (lf 112434676557187077582389332) (lf 9002677717688710758412) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1224988445433233416) (lf 963877533110681628) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987412517) (lf 927827290380206108) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033349713947) (lf 105014769303588) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 7231871355800711905300) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 1080966176089964602) (lf 12282175639) (lf 12282175639)) (node (lf 532533) (lf 1116988373153251374) (lf 532533) (lf 532533)) (node (lf 7315693637) (lf 122608700391480) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 107756703383588) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 6862891436130552741904) (lf 270359) (lf 270359)) (node (lf 119310502125765) (lf 7600923351756606799930) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091627) (lf 972858892499451912) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211591) (lf 8117513241818613563434) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p33477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44a482887c10ca641142a9854f014600a42b9855d0ab6448c88787f10ee62024899c42d09e612623e0d133209e164481783af1f0609343bf912920a215cc891910f0fe21dcc42791371d7202c405790411fce17843e0513785423e0a899d1331f05443e1d783c500823ae4056910ea267445c3bfcf830efe44ca3e0c5550b3a09d47e5477f9f06011c1d7824d225241442b987c100963c5c18a910b0ff21dfc3de825c8f833e0c023824d0f8244a482885730abe157401891370ff21dfc3de825d062a0bfc78b8131202144de1d7910b07923c5c2518133208944d611f81b08f831f047c18047226740bc2c89126a263033c0f281eb0451218643a88608f831f047c180671f96093c89490510ae644be188825c8ffb449c7c147c19f06008c02a806920721ff48178591209e1f0414c8fe68ffb1ef43bf87f90f6e1dcc3fe859b076244a482885730aba156c1f983d9078e12e4251849720891f062ac855f00d240e42cd80671f961edc3b987c100aa093c13182a9051d44b63858684a2571ef43bf87f9078944a67c1858f224f0a8c827512387e2448a892c6b103160cca891d123208202ec0588fe71d720a5c7c15123a246449c89287f90efe1ef43f8877310120ebc2b98557014600ac01080191b0a361c1f983f9207238ec1f583ed08ba03ac21585510bc217647f3904f016e163c7c19051023a02840c0825d04520c540d28f16a24f36146c38041008a00ec75c8f171c7644460569110a24b4494828858f223544961d785730792442c25484a31e2e412c8229127224a40e2893c02b0ab600a424c81d1092e155c01080191b0a361c1f584d101d608a40f68166a24b0fcc891d04d0b12446e7c19117209d446640488830fe1445e14c82a51fce02bc75c5113805600641e75111804200640558113221a0282887c3af22163c5c01480191b0a361c1e083c50952010401d904b1d7238ec0f880ab02c244360d2819f0451442e2c18045095e0f22884c66b0e020baa882c4a7024a055a881c6b10316136287cc231041614fc3d78891108143c63dd879f90c61e7a7abc6c70d9a1d3a437c1710d36066c361885f8f52212c43f41698dea14420b1c1690036058a405c0af019d200e20c85d50fff1b2c369874e8f8f0edc20983ce8f8702bc1e5c2b5051d0026097812d0451000600080090896002401d8039222d01fe88c87c0801300ec01c803521f1000606b807f01b203d406883cb0002112c00447778a72189c2384725853a3daa391c29d1ec9002601d8039006e00cc00480031a1a342c779844121e21764215880b0eee1f0c3ff911b22263d5c7c58255077201cc2d890db220607940f580c70f8d00062258000800f1c8c3998724800300ec01c8f952212441401c803b088243c442f880b0eee1f0c404877310de113c7c98f950c9a00dc77980070002200c13182611f1615142a48597062e100c2ea86b31efe0c647ba90d91f321c241838680a1b3096486c5105807200ec7ca9105221309dc7ab5105807600e42af855d0ab21104878885f10161ddc3e180371de6342c6868033000e000440182611f160c5c884827f015e0a4488281c703d608a4873812d00e206140c65109807600e4883c29d1ec1217e004800322111f1e0c282288f071e0c3e348038012001c000859f04c60f5c3e285b7907e200a1e5c0d700fe036401d8039006a00cc0048003000243d474483b7221a3a041e58e990b26443a1e5c039006a00ec74483b721ea15d40048003220e155c21d844707963a3474985d908561c24404880b0ee61ddc42b885f10de1ffc88585fd222616dc745911100e6127c1f68e8f098a3a42886d0f50b3a446c3e087c50ee61dfc42b880322264432890c89110c9447e4418808a23b1dcc3fe511b800e00042ce8262a233220c42b47c991061f2288bc4511f2d440e14e9102a22b00a40b3510f879e10ec1fe8e8d1d161764215859b07ae443c4055107807200d401d8e89076e00cc004800308763a342ec842b10161ddc3ff9113220e3a2a411c18104511dee3bd8822a2270024000859b07ad21663bb8858a22317042a4867e8faf1dec3eb510f8eee1ffa886c03b007200d40198e891d160edc1fe83cf221715cc2c985c11d321aec74351098bb210aa883c3fd079d441601d8039006643d4881c0cf015e112c7b05101876e0f3a87ac03b007200d401990f51d123a5487fc3b7081e0f3a87ec8850f8543ee318878590ce1e144238542a1f33a242248e96a1ef04c40b348118efe204287ace890b1a3a52879c8830f8143c62258f8ca1df04cc0b350ed820a43ae423879990d21e620c2c185031200c2874c187030600c2873c17d02f600c2872c6f503921442871c0d70205438605982b705251a5e09882e88d231a5c2ad8690955f2abc8708349067a2a92870caaf17d60cec5614aaf868e0ce41a28aaea1bf0dcc60050dda05e127482250db87da11cc1f750d98262198c17450d7841e085c0fc50d5847e05fc0da50d38e761ce40f381ed04514346108821903f1433e254849d209143361f983f91c9d432e12a856305c209ca80ad015060e0bbc1818f7ca1931cec39981c706c9405680a82fb06223dca80acf8905ee4052472c345068e2392863c06b00de08a2862c04f02cd37968628de5006a00e47384de5a18a37dc01f8de4a18b00dc01e80431bcd) (ReplayFast.packedGroup 6 0x1e4e3f287928f1f1f943c7477d907e1df2433c86910cd206643488188f9b21a43e6482790f6209a416c87b1059201e43d880690e3222c4444837911620da412c88b1049214644888508f0322443c04835912220d2414c8911051205644888148fb722443ed486390c621c241ec86310791f8643187e08ddf21d4377483b90ea20ea406c87510191e4643a87908f6b220c3da477191061dc240fc883103d1cc644a8730910f2264398485591261cc2429c8970e61214644787308ddf221c377455590a61552427c8510aa91ed642785548f6721542aa420b8f66082a3d8c7b104151ebe3da820a8f031ebc10540158f0200523bec77d00291de63bc80148eeb1dd400a47718ee20052214c3b3085110b61d9842c89230ed424851b984ae46e27e6c23d1f99468e1cf91a2879f0edc1e741698a6a05a28bac39d22e9455e29b9156a327095c8c95179873e45e28b6c0cb22d946261de9188a39b08ec2a051238ec2448a8a2c66d2289442e1d7910aa213096488447c187621f023e3c58d0f8d439629790e485870e8c16144718a7211c2145c25705150a3e12b828e851b095c146450d8a6a143221cc3bb08711a5e12c869686630e84198433587420cd219bc3a1066d124e1de849286d30e7c1b44363873e0d8a1b0c39f06c109ce12a82728523095c14850e184ae4382172c25905c90ba612c82e889370ef424d4495877a12521f6c3b907d9137629b84dc89b714dc26d44d98a6e1362197c3a1065d0cce1d0833285db096417642e784b20b9a175c25905d50a4e12b829287d70ee41f543e787720f9a1f4c3b907d112661de849889ab14dc26a44d78a6e135a1d5c39d0755145629a85148a2314d4288450f8a6a143a289c5350a250fbe1dc83eea3030ef48c0516784ae459a881c5372205221612c8884a24b0e8489251cb8332472642287a590f61e928e3c045078d47168a783c6a387158c3474831909620c23eec87b0fb946ee8dd8682a383071c0f951bf8d0646f61e391bb8ff221ca781c1231fa13bfe77f8f02a3730adc059828ea36f16bc2d386d6a36b17fc301857080cf019c039842087df01cc2d883eea36703b40748030878f0ebc1e351b187421a9c0bf83329f9b1d8429f4f019e02129c2518f249e033cdc2579066892f0ef424b4eff9dfe3c042578fcc9dff129c2518efea35f129c83451ad895e129c835482b8eb246a42428835106e22444458841105614fc0ffc1ff098146ae15381e2a353070437691a7890a140a8d2c2450359468e37b8362a25f030489781e29deb3bd47c78ef309423e4a1e7c04d079d186e29b84e68c33186c30c8570a3430e840bf832ea33f1d6429f86bd233b211443cc87b10f1466e11885250a7d466615a828ca15f3d2c83e84a5215d3f5e39a873d0e353f461d7804502aa453c1e344978cda125a781cf031fae12947e8519799f237342528dac892f04f424b51958842119c1f75193877617cc2b85191809e202a1b2c39f06c9463e10682170359463610a82230359462e8be823f042e07da8c4c1330931461e7d3849d1f21461629b84eaa3070bb40188285039e0d9a8c0c5350a6e124a8bfc5af0b561d3a16dc25305b545f611f81aca2f70ef40998496a2f31bdc1b251779cbe128472c4ef5a2ee3bd424e8ef8a2ef12ac2528fa8a21f1d9488751758ece0eaa8b9c3bd092d45c62cd805d0b82022442d878d907e1e32890c24503691f2e89087caa2df035c158516d848214c48b44367873e0d9a8b5c39f0dee0d9a8b4c1c703f1459e2f980bb052145962bc85c0a2c71894310857087870ebc1e15161884211b41f7508da11a41cc1fb9058a2bf436c210508d87f20fd4846515d9d72065473d515b87f215e41e34b93955e456c8ae8b8b06962e4a8aec33f06862ec28adcaaf15422a3c1a08a92a2b31cf439986dca2af060426c5155841a085c0d75153873e197c3318362a2a315fc1e447f9907e1fe23d0c20d042e06d2325c83f0f4118f6325863d0e9d453e3fd87a38fca1e8a8a6ce5b1cd6128c724514b8ece1c828a4c6130736035c15751478c2617ec31845418eba1502841d1330ec61d3a3e9c3b90a7214dc1f7457d91061f4a0dbc1b70b0a160484141b79f2e15f47cc41b38366083c0db5145827a126a191c3990645021601d83c5010a450e2a987f2a2470e54891514180760f1289fc8910f9544f62a081e310861eb644587aca277091c89cc181036944de3ae861108ca18cc8908814a2671bcc3788570a25f0814080512b8dea14bc3905129847a448c2a091278fd621264258848a24708f41d3511b809e0024018511782fe091c0da510f8c321d3a827c535073e1c043a748858cda04f417441fd8cba15c4351869283f707ec10681fc901315ec12e47c18b3e01841ec4789848a10640da477f810e1dce3dc8553910a1e221e5c3cb209a3e0c2c49126879716d42a9827d1f061dcc2c8904f0abe156414c911707963f9a3b9c5531c763e0c126877f225241442b9912f0aa638ec81783f90efe1dcc82083b30ae644aa36fc6f70e9d1b6e36f87350db51dfe01c8f828ee71dcc21d902e8ee744a41df85b5087e16522a9c77f0aa640bc2c8911a8aa744a482887c10ca641142a9854f0efe028c01485730aba156c887904b0952448c1e087f10ee6202489b8eb9016244cc820510fa21e10f4820510f8efe)) (q (ReplayFast.packedGroup 6 0xd0c95452b186864abe0b7869d064939ee0ef81e11cf54ab60c584dca5571a6c35f52a982de4a82953c1c303e54a9609d813704514a8e0fc9169038a0a42950c759244308dc910529f873e071c114529d838e0d9a94dc1c9086a144a5e2c08117892a868658aa0a533099c16151ed838a03ac8f65297a4da405294ac0af25214a4e92e83c4a52317a414752258a564892947c1c722f14a3619c8a36a517198c3495289835209f2901c43703a6480c1b34a3190a228c2943d0eb02014a163d88100a50708ec90bd21702054a0602480cea2a305c48a88542a4f749ec0e682e4a4ff016c132527d8102066a93dc88505ce19ac28852798e7a442419952778096028293ac183065d222606b9131111149ce23192719032211a937c86b0c6149b609882e4a4d7062c26d52698302136a933c3bd0776143a21bc43703a2144a932c02302bd489e3a9822f0bf6030489e4817a44e205a931c7af1039498603b8102a4bf013c067484f90b2213a920c46508c6166c920842ca4bb170492dc8590fe549361cf924ca4a7012c8a380308fcf1e943f382aea47f16b41f651ef8dea47ba919c1a902c548a62ac85690d25480e147828b0be6480a90ac6e106cd44ae4168844a2531bdc5f0c27f06cd2f762c58692906f20dc4214bcd81b204025ded21d078d1f5e41488410a851de63eb877897631f2c3184b098386071401842e185c22c2412080cb177a2ec4929923e978b05bc0cd4b09961248cc5dec2cd05c12e860e481f896b319848bd4aa186520ba23d8c7990f6128c643286309107071c8b542e185c248a451882e108ea2f1411d888312961d841678bb0929708ec2a1488381b22104423913f0f32492414d810085c32d645ee875d146208ec90a888322522f845e68bb105c202fc4a5823f1542486c5de8473178a03644a6d2170201252e28b8a31047648541d180bf019a031c22880070a8608ec4a6894b108e1e6408080d101b20db45e28ba10a72071c8bc81f7045243a486c42e197ba1d745ac888322522f845e68517146208ec90a912b041a08fc3f58bb1129a252c891836d17262e84133916b050e0b82895c8830a2e496c90a4bcda42a090c3b3925d08a244ac5e6525d8a2e496e0fc81c9179906762a191c90339220e5ac8bdd0eba28c411d9215129a252c8e688470f320b145d8925311060e1c1b68be11742071c8bc916b056e0ae415a828705c202fc2208451020243b400380d900ee198c5e2827d08e2162c2d2857085c31bdc0e3917921ae45a411f8b93066a0b8439a86af0e42181c2b852598b261a4a5accbdd0eba28c411d8b5924af150c922c61301ae2104423913f0f32219c8a492450201495639a873d0e41494e298838717c14946354874ea49f185c231524d8df60d94925c6670e9d492630b8282a48f090c8b45245853e18c2921c5c110b21ee2920c8110f6548fe8b4836d174148f62f88292a4771bfc1b3523981ae040290ad215161148de3a282c2a46b1d5429f521594624854919c3851761485611782cf058a2f745ac875d0182035c3099215227a04045d085f70bf61e645f088470dee473428b914a82d305a44429178a46322141b2522f8bd20a32916c5932201208e29b8822a45705740ad8030a4530b245ac5227905a130a5ecc08102052f365ec85191799489637a9223839247ba910c5432392066a90fc0c124291e5e3d28796a43b1efc3fd521b810248660829217a1d6150a90ac0d7050204048a49213a27e1e52908c21f0359483e8748334a41b0384232520b8bf644f2904c7010a29481e1e9869f02f2130a902c17f0665478630891e0a407074c28952019d4e0a9480151ff81a203ea8fec2df065d47ee0bf8334a3f310bc28751f782e2066a8fac1c90a2547ce3088462a3e316c41f651ef885e144a8f2d1e508c547b621980bca3d710bc31ac1d30e02144a317c6350e5218ba8f4c28105051fae3f591e79092150a8f2c42308b5478e42487cea3c3036423151df8f32040a3c2c75d0c221e1431951dd90ce18ca8edc6f50a25476630883d308c91ea63d487eaa3af06f437191a6a3ab14fc8e9c84910d544c68988102a3a320543ca51cf8c2e0ac28dfc77b0fed466610f81b4a32b47348c1d0eb020545c61e2916f8ff21eca8adc851108145463c08840a28f018c0328228a1db43b48e651418416214a89ec1010c6244c63ce886ca25f160c8df51298a462f32887c0d90205436e09e866d05d5226600b802302cd225e12c9182912b08bc8974893809e44c2448c3bb232920ae34d882a911f0fdc8b84789846244f2042c3af0109027604e878891171d6429f48898ea6451a441c395225121ee01d915a90eb1bcc887486984aa4662425c39b22dd20fe1d7915090130ebc8a047c3849a20221d3c2570f850abe1ca83a685070e6c157425184a20a0a41cc23921c50f661d883d8864b0e641924265849e0992131c24f04c50986127826085630e6c15842ab87360aaa215c3b308550c9e1cc832685670e6c15942ad87360ab212ec24d04b90b7612982dc8fdf0ee486d43c5875e0f121e0c3af07810f261d783c8891f0ed424743d787620f5a246c3b509191ebe3f787ae8fdb1fbc3f647d18fde1f423d5c7ef0f551e763f7879c8417212c105481b9096206a3f2c84b10711e6e425879a8f53212c3d440158fca00523dfc7e50f7d) (q (ReplayFast.packedGroup 6 0x1ec14b8d63a64a358a687cc85007236dc1e24c8580f609d49908d0f190a00d46535321a642343c999933e9a1f4ce4687933f8896342a99ec40d22014ce699c8ca71a4e4cf414f8cfea67b4c9403d533b992601746c953399a1e1124685533799260fdc6c94d21802e4402687d2f71a4215e403d92ef04ea325c1e287f310b21fec3c787f1223a343c642805d0b3632ac98b83d90d66063c25c84eb1a3136de97b807b25de0fe41fa8db6a66b0c2c18a8ce0a43b097490e83c4a667011c01d8c84a6632f8c1a18c1ca65f15a4149532d8da21752995c03b078e450c04353298c821752993c03b0ff61fcc3c7885901120d0c8b24c9787e60fe464b5325873e0e841d192e9851a4ba4145532387f24592990c27500f54c7e0958770a63b0e7c1d0813105d94c6e0899319809606a420d80a090bf05c4955885f03314b4696887cb10953c0e2578f02a61b011c986825ca62f017404453158d760b82989c5690d1d4c3e983930f1a060bbc683530f85ee4c3a988c01700460592987d3071a5e0a546ab530d8f722164655530b977a0972984d2ff04b94bce02e819501114bc61cf83a3260e340c6bd92f30ac20a649784c8f84ea323a979c39f07420e8c139802105324bca983c39f07420e8c17382e50ac64c1601182729b570e7c1d08dab19f635b2981c0af0525323613a8c8ca603158413952ff87ee1ef43fc8808a5fb0bdc3e152fb873e0e8c2f980bb05254be64188852909f213c2e052f784ee01ea97ac64b02ad479e2f0842a8fbf479c3ef52438af6490c3e152f38516355a978c28d1aad34de09182fd1a6d4bbe1d083a325db16c40398272a5d7010c18481951a6d4ba62b0802104e54b9e1d1839d0c924b9608c82d2a5c71acc27852e1898a4b7e03483eca5bb02a42f0842ca5b7164c20883cea5af1eec4318680a58f0e7c1d0813d0cda0bb23e3c0510f8d43c61d1839d1aa719341694d33873e0e8c69d4d2f873e0e8c9174cfb8cc60b9a03dccfb25be34bc03d82f11a65353e0f890c49a9b1c643484d498cc21c6434a4d4195f62be41b88b0a9a7702bc1454d3782aa43c43e147cd87ee166c02e83d880f734cc03d87cd1a6e34ec1708d411a9a09f435d809f1aa6164c1e74d418442084c6a0809f082606d26a2c04302aa43c412e4d3b9a76174c6a0c58d0442084c96d4d3b8e761d2436b86dd19af195c13e4cab87e6166c8b247cd8f9a335c023858704ba1ef4325807b031e4b740aa84ab1a92053c0ed844f195532261d1839d05a51f36023858704ba1edc2be807b1a664b7c697839d1a8a4a243e68d530da2162c17086930d2219443308d4102560b6c1a08ba9093a352438c82a31a9d1f3603d92df1a5e161c023825d0f6e1ef43fc87bb1a8a06a4644928910c615f40c78d330caa1f341f883f51a7619342d292c70d66138c34183ed094612a400b80231a823524877852d09294b1e2d282e10baa156c32a839d151e350409584a305b60d045d44a8f898a45ea3e6c0470b0e0f1c96384a300aa01746a08d3b0f63131420386e98b4a0fb206dc27b0db901ee69983a1073a2e4c03d80db0da2351218ec13302c90c6e54e851b1545036e1d0839d1a662e4c03d80db0d664b7c697873b0e92353436e827d0af61f0c3db87bd0f7215f43258859063a0c6c66b46578b260d6620a83ce86374b7403b83a1073a2e4c359839f07260e8c08e835915262a3c5488a7f13c2053c18d80d70472040c0dd87b086b30e7c1c983a1074606440c98359067e2e245a482db143e1524374865701ae040c2de87950c261d7c4284359873e0e4c1d1839d169a2e5c51180d702061e5489f878106b20aaa398cb8d152a0cfc5d2431d8096059401182d91a6e0c7420bc11d01410c761f8840922ca166c69d42d98096164c20a910081b71cec3a480330072011c6448d370b26440420b84150db901ee1d0839d1a662e4c39d87490db21b5c03d8033008e1f1c69b407b9a66354c1d0839d17261cec3a486d725c64b8466b85d30ba24b7c69786550b0a1acc12e87b70f76218c341868100f64b5c0258d3702ca128c0998d4080f734cc96f8d2f049a0e7c1d0839d191201ec5c48371171501ee1cf839307460e7418e833f169a24e45cb8ba5175e0b64372807b0c261d4c39887710f9a036c15852e387420e745c992df1a5e19542c286b3073e2a4c548827b191200e412e87bb10c60dc434052e187420e745c992df1a5e19542c286b3008609743dd88630d0612bc2568d37088e352296fc39f07420e7417382e5110a49b433181211a82335c6a984a7062a010c2c2825d0f7a1eec325886302aa4b7c0c786b3172634ca96fc39f07420b9c32886630d06354a96ec39f0742048409182e51a5d4b6e88092d725b301440d652d78b1a0f3a96ac66123114b4e875894aa5a3184c31852cf872e1b9442852cd95fa2efc1be8b98a59708f411d8a3ea49719ac92552c98d361af2930c5b524c21082927c0e1249d49ce11d80d924e6150a417c0cb048207e240cc0d9105e20a440c884108ca1ca44a552c7807216141858089258b1dcc12e52c380b600ec044914307854b060b88759257f08dc95ec1990f4a21142a1451183a61c0428852bb81c6039401852b98eaa146c29f52b78ec2252a5e6c23b17990c9634f817906494ad60b8869b09814ace3088630a23702bc12b911aa553) (ReplayFast.packedGroup 6 0x319297ec5350a724bee05d85f308714bde09892f58cc60baa978c7050a65037e01080ce81bb037406f8770a4df14d493752e78a6e14d48f852ad82620592937cad50a3a29ca924c0e1249147763028480a37f1144390514f8812442a896c2311bc332cc29f4791a29e05423c5c7910f151fa63f482ae9a9b1d748e68cb3a3a618ca3f4d1dd0fd121766628ccb225a15e442e8ca5008a4b9c1e387f310b23784359804525ce0f1c3fd878f0f46461430d818f196633441898fd1013e00340448c809967163c34886930e3219843318cc7198232cc0ef812505f2055a42ecccb255a46fc9778cc1225a15e4978926f0f1e1fec42e83c71bc212743598d4d198d4bc689685790a6e13ac3598de110b61fe41e252ada5de3304665912d0af214dc66891bf09460f1c3fd87f30f1e216493792ad1bc14bbe29b8535258d4b9e25784a519a23304972c66123014b1e0998494a55b1acc27551f1877a451265ed1f1197949be29b8539031e06a46409317011232f402d91f187de32b28dfc047195144b629b853907e20fe41f98c81197a442e03483e89bc315e429b8539195632f41f78cad0b3a17041f883f907d201a46404ddd9676372e28d8b349b6f1c040e983669b5701cc8f84da58a4619d44458d9ba33a1afa6cbc7690db91b7e3b286de9b2715e4240862b0782363e92d85be9b174a948b94d7b80c2098a64bc0a5192d35e614b8e289ae716941f54d6d8ad20a426b4c6f50a19359615a92909ac313c46a487690e9d35760e485149a9313c435284e89a57166c1fb805d07ad34762ec842a9a2b0fdc8474d078dee1c72681c59d24fd33ee87e877499ef1e8c0aa4ced8d624ab2672c03f007237aa66ed1bf0791336e12e826521fa1ee2669c587196b011c12e4cb18afa1eda657c47505a5324e1d1839d0c9a4b92290c587008e148263fc12b0cb612422edc71906ab163c34a40a790e6029c109821b06aa32c40f982f700f6176c18c8cb490df0a541518caf1a5e33321aac873014e0d5414a8d331ab10d561cf886f18fe337417b8b9d06aa324a63fc39f073a0c3c5ce836d175121be4378c7e99730fe40444c7f99ba12ac2278d7890df01ec1cf83a1073a0bdc14a8c93094a12bc2558c7f063221ba63fcc7f0546362a63fcc7f1ad235746b0858f1a91324e6998cda90e7029c4398d06990b22043f682ae90e7340c177807b06320e7c1d0839d10df2e241b68b8a8f07156498945db873e0e841ce8b8917160dbc57b420b8f061fea053c0a70416329c963839f07420b9493682e70242198c2ed47e5880617522edcd2b1a2a342c669821304360c4c3f285db1a4e116468e81f70e1a077c58547e58e861cec38e84590e3d176e2578045073e0e74189870b1ada2e8c5d9887306de4bd216ac19507f23f42105c0a70416160c685420b814e0e7c1d08cfb1a55029e16a80a70b0e16146d540a7814e35942ed92c70fca1294257820b1b951f9602387e5062a09743de87f922151f960238521073e0e8418482e70cc6363a2edd2c7073e0e8467d8ced008e33dc99a84a30a43321412e43938b124ca2105c39f074233ea053cd650bb64b1c16a8da51b3633940218d7321e235ec649825d0ca6129c09283b500f6093c1c987b70f7a1eec40f864b10c6123c248910502aa1a0c342869b02e21b8c29081bd045a1d44361886f10fe016c3f2820b0ee2029c2824c9381ea010c65c8c9300f535ee16a8daa992709743de878d1af604446494d7b80b606540414d73862a36aa6b6c4a70ca644b26b2c39f074249b26b1c07b1a1f097c13e4ce18c9a1752647c05b0111176e1cf83a124da176c963839f0742323c6768ce10946343a670c39f07423384687ccfb19ed33869638ced0ca64cd402387c30f76218c34186bb19c1323e2ed8047191e1f0c3de87f92216343a6abc01b0046105a687c0470f864b1c1cf83a11a1e33ec6e54d0f8f7a1fe4664c4a50791323e1cf83a107460c5417282e7005215a43318293199e35a414c92e71bc132163de87f90791176e16a839f0742176c9368dab062a33922edd2c71b360ed465c807b0b3a093c1cf83a107460b9493682e700523394328856900860a4c3e18d590f6e1ed42ed85e11b4e11146cb4c7f873e0e8c2f4930288c30464644407b80f64c1c2308c7f00f632c422892f088c331fc6428461191e4bec6b182971aad323e63f807b260e35ca230cc8518fe11846b182a51af5118605283b31aca3214647803900ee31fc664857b049a01ec97783930bee4c3c3e187b70f7a1ee488e878d0ff221646878d6d1b264cec99b92c70b360f641eb93170ee2021c2df85c11b3605d43088461046604a43ab820b24dd35966428c7f0892112c6b18d7b054a32c26b1d30700f5323e03d9307191d325e27a842c991f31fc647807a991b0fdc98b4c7f98fe321403d9325191a325c14b82a50892359264bc07b264a3214657829908923332646c44b18ff01ec64b8d6318fe01ec9928c85052e32326b1cc85192e01ec9928d63199215ec6ee8d0e9ac732e414b8d58992f01ec13a8d631b6e01ec6428cc90af64bbc64b83c51bbb1fec3df8d63190a4bf46644db780f64c946428d59053211446d34c7f84ea31fa6b1c07b04ea321401c803f008e324c2258c7e99934bdc6648d6308a237726b1cc8525ee01ec14c8d6299934bdc6648c8525ee)))) (q (q (ReplayFast.packedGroup 6 0x153e15282971acd13de21f800c885304c40af442587f220221ebc1d525e10ece0ea853283af36e41f78d50801b003415382a11a5105ce1fc9326801b113400640f98bd20a4202fc59d0b36005667e83ef1a21004e11e8761055e449c7e6400d817e20fc29b8215043a14e400a800d19e633ac63a81f519f20ecc05285770026339c02084a907921fc43fd87f321e6447c3c7879310b233c40ec805f085a15442ee85df03ae33a41f7848d19b2320c02d83f901f21dc48b2808904ca05cc35a86bb0d721c340cc41d799f233cc67380bf042a08740fa805f19f233cc67384a907e602fc10a821d03ea14d459a8c4708fa030452b405f83b212a42bb804107921fdc43187f1223a0ecc63a85370a6a13d427c8cef077a451466f82530caa075c35a86b90f6a17742128853106210a425e84c107e6017c1eb44298a6e14e428e8b3083b314dc29c859d0b3633641f78ce883af195434182f519c5004e67c883f002633c2094cc630a3a2ce2009c577025233bc329849f081a075c674859b0025075e29b853907ce165c009c0130892176467a41298a6e14d48c084950ab603de00d933c80af1ce43a384ba801b203400a800d00ae4bbc62e8dd70e821ce429a8dc5093e13d4224871b0e12375202bcc5d1b7d00364068015107e4904977877b075e15e4020800d00ae36f46e0849d0ca60f243f880f70f6a093468940f78a6e14e42ce859b1a7e0fbc6d74057808220fc2bc83af25de14dc29c80a503ae31ec6e6812909520fe443d80570fe21fec3f9911d21e6447c3c7879310b210b421580f909f203dc6d883ef1a86167402d8d0304c64b0c2e085bf0d3a184c0b786b9268d03de2cd805d08be03da0ebc041093a325c88c83c8825320fc2bc92ef0a6e373464e84a9035212341e48db10fe6216420d84ef01871acc655400d901a0054920877b107e4bbc2a3800d1b7a373405285d90bba177c6e480c30e0e3272061c0410af212a41e487f310b21fec3c787f1223a4bbc63d853907f2030c07a8649090210046d8805d01ef0f642e080890d6a1ae497c92b4818712a402b80410af20f243fd879301f20fe43f9885918f6030c0eb932326561ad435c80592281015e1fc857900ae03da006c54f101a0054920877b008220fc2bc849d07921fc43fd911d103e1e4c2148c791b821ecc64d83f909ee1244008800d024e04a433f861501f2076407bc0f726550766931846281f301040ec80f9018519fe29a85391a561e2c62144f787f231e40208579093a0f243f988590fe243cc88e85470a6e14e437584f70cfe34ac6d783ef1a7e016c68182632586170499585bf0d3a184c0b786b901ee03e48a0467f98f219fa3c5c4011b5d19fe30a86eb008215e424e83c90fee218c2a7851b0cfe1ad435c885110a621043c582010a851ece00a870724811e2e40d84628e1b1eac4434707883606a439c85370e8e1c32246c5370a72453a214c80d002a49043bd8041107e15e424e83c90fe2207c2a785470e7214dc3a380a509ea1234248800d085234b43838ca30352106c386c6d709dd1c1e3f988590ff61efc3c780410af20fe499187c30b7e1e2c04487570692217a214c54f002a2034920877b093a010441f857907921fc440f84f5092204a424681750242003488f80a508521fdc43187fb0f261c1c3d9870d0cfd1ece2bc83c90ff61e3c35d87b3031e32e464847b38d721aec359853709de11f41f88535258227c406c823b0a8602244208c730f011c1e052853700ee012c0d487b30cfe1c1c0af81d50186203e06c92828f671acc20d84ee8ef720fc6cc8dad26921aec6bf401389ea0ecc64b880f10221dec3d9801309214d3629b85390b3a166c9a5cd3907de36523c5c1d901f21e2c06153499b5a4bbc6ce849f09ea1ce43a386d718c549069208d9e98c714d4631534789f613e48a052418e8e005439c86d5101a20fc6eb92410d76361a9a2cc9f268701742cd83f30af214e46c980f526554d0629b85391a8e0fbc6d953398a6e14e46aa83ef1b7549066eb87410e7214d42548c630a361c7c6354c7d823a120262ec7390e8e103425dc6d70c3500569a08015097620361508d1e897712ec406849d1379315e29b81a9083613a24dec2a11a19203697289bc897712ec972880d09ea26f61508d16902717a4304480d817e085410e853503f2078459a48018eba43ea32cd1d30c6112ee1508d12802b20fc2c9805122020fc4224840d08220ff423e847b1b7e4b941d980a51ba2371425d8dd5193e36cc2ec803500ba166c64b8659102620041ec84892686005232cc80d267112ee05285370a6a14e427a8c57137a317452b8c6104760364308875d1b660ecc25d8c7d1baa150c2ba85d910822054428865924814d0e1268d1aa6834b9405f8215043a14d46798ceb03ea33bc27a934326822cd29a1c1e119e54d0624e8ce719e24cfe2c98359231a4cca63fc4f518fd4cee09882eaa673176464b82a51a2d1e2e3c58086a66f1ebc426853ca66b01842cf83d6a66714dc20684e89a4746743614ccba39614fa41fcccb1a45000e2ec88210ef620343fb842d000620fa665c2a319951c263848c64a643164c6efc0512679332e9908ccb08a2377a994c0bf042a087429a813f03ba07d427a84a116694c861508d22a61f158c17453078dae139a67bccf70ff54c0e29a8b3b0a3a) (ReplayFast.packedGroup 6 0x30c3868cfd02a215ec00a8d551a6a1aec9868d39082a09f20a8c1511aaa0c2c69a415184461d1c69a833505e20b62061c0f7002a153469c83f303b215e41e387f310b2109c6a3815101863f420a8c0f7002a153469c83f303b215e41e384270ff61e8c2cc838b02a1166607b80150a9a34e41f981d90af20f1c3f988591a8e030e0c780c32309153609f8d47267e351c39c85370e8e16d420693068a9714dc29a9181092a156c00d9100884f14dc29a81250246350c8f88d3083b3011c67e40f781ee152c21381d9061235fc9728351894a360a0ecc42725ca152c07b80150a9a07646ce84a11b460d446cf41d9a5ca010c2bd84a503b237122a6c42725ca152c2bd80150a6e16642528dc5261a1acc2a645998a96010c2bd80f71b3e09742de86b30b3116f63dc88590af6017c29c85c10b7a0fc43158c7c8b3314dc2a6c4eb013e139a213c54b01ee109c6d683151b5a1ce43a385b50dae4c546bf44278a96010c2bd80f7027e005402f85370a6a14e425791971bae0ef48a28495230235f409080290ca215a417e84391b824c3435984eb09ce109c04f8ca2884f15ec12683b100ba09743db911d0ee21ed42138d2a8a9703dc2a58d0d095e34b22a5c54b25ca345a0eccd83027e32748c681d88a9703dc2528d0c86a30d442ba848f889a36a21a8cc95006e04fc8c68d7f03b346140ca86b3111d03de07b855b2302164c223835081ef111c09f81d901ee4cfc1a8c3511bb6129c6e34351895a12846e640f783b214dc29a80f7092907660ec92e51ba212b46eb41d99ba212846e2414f8e7214dc3a3918d18d9015e972813f09424cfc6e2401580ae14dc29c801480af16d40a7870d00ae4bbc0ec434f8bae17643848d3e80af0ed40a785b5001a317402b844b06a1015e0a78057069e31cc01c857b10f61fec3df848f04b9126e08c919086a314dc29c934a80af16d40068c5d0e1a14dc29c92ef03b2015c1f783511b2a12742278db486a316d4006844b18b9015e2da870d25de076469e83512672128c9a08d3907fe015a1a8c5b50e1a4bbc0ec800d18ba013c1a88d39093a113c6a543519a7a164c88083ff2681053e29b85392682053c24d81d9094e1294250933906a20fbc69c83ff0b26151669083e8893714dc29a92e5092a460499c80230ac612b425787d306a336d46ca845508a631741528db8829f126c092812306a20764336814e89370d3c63992eb18c5123e1818c62869f0d3c64c43518a6e14d40908125093607621a7c40510b9053e29b8539029d0b6686c8d3080bf166c2ce805f18c5037609f933e80bf0374181805e85ab14dc29c83ff07cd064e3fa88610bf903762cd859d01ba4d020a7cd7107de34c206ec59d0b36318c2a2814f25ce03746398193027e46340ec82d526664d3216ac125094a0b520ecc5370a72350c1f78db08327064c2ce859b18c60374639814f0a8a1d0439c85b5001a1c3462e805f05b204c486c804f0072063c18b816704ba07c43dd87e1069e1acc34884f70e41064e2ce859b01ba31cc2da8193001a317402f803918ea015a0ebc4a31b61064e39c87470b6a1b5c06e81558a6e04fc8c684ea81bb05540a7859b03ae07642ce8c630b6a10549a692e70b3612346d8864b06a2049463b85990a8a15242a5854d09760fc41e38fd10fe21fec0c98191103e1e8c248848f02ae130c0de88330f5e037429c8bc0897714dc2744155829e4b9c2cd848d1b62075c0ec864b06a204942a285b5031e05543cf87f7082a0f249a64415882a1ce43a386570975192e2cd859d094a129c9a686572671075e0d482d8829f075c0ec814f06a3010c02f414f80be075c0ec859d0b36318c2a285970a6e14e412e87bd0f1a053c1f7848d1916065463d414f8b3a166c631854504ba1eec3f087bd0c961edc2be81d718f207642a48d7102460b7465c8c73032a053c8c286b306de0d4265cc59d0b36326613a8d3c98f307643a3859b0e7216d40c7918d091a35c404f805f1a6e186c36b92e50cae36c4252934c83af088c3a383330b3a166c2a285970b6a04fc006805f18ba0b640c781a918e600e412e87bd0f1a31ec69e81d719320fe463c4c998a720224045805501ea09cc164848083af16742cd85970b6a04fc02f818f035231cc01c8c7b1a7a003462e83f10112015413982b51ab60a6422881d698f714dc29c83e70fa60fc402a808898e714dc29c8c9907de322a16cc59d0b3616d409f805f001a317429b8c7309d231d40238039269a0ffc16c8c9898eb0fc42a2825d0f7a1fe463a8c7988964d3263ac545078931ce2da87390a6e1d1c636c6d709d5318e29b85391b020fbc69a4c5d8a6e14e465e4c43831e059259cc131166b013c0b24b31808e4c2a03fc5c100fe098a02fc5370a72017a443c0af051d217e97783031b05217629b85392215203624e8d9e8f670c0c3d9480587de09f23d9c2f71ad51e4e3c7880489ef003422884f68f17011c90e470d801a3294386845119e91dee02383c48e1b0a8c66a47098a6a14e405884388e0f33bc8f88cde8dd718541e046b987e6367a35ac23b21d919fe0d491848b7f0ba41b445518aa22d1227bc85d089232ea006c00d087e16fc27b800d25fa0a7c6804615a4b645922eec035111d16fe27b8d2883af14dc29c859d0b36075a2a7c02902bd13de00692fd09ee153a2a8c51d18d9)) (q (ReplayFast.packedGroup 6 0x4ac269ad08d1a6936961c58b209b470fe41fb8f8a81074b140414d9b808e0f226ccc44b0b2936563ae862d0a85364e3b092209b1f074c0e584989b1b062c19a4d89804602826bdd07507e6423a6b8d0091fe60fcc7fd4d679dce37cc1fb8ed09ab739b483f83f5213135462cf8d7a9a97212440d853b0a86145c10091e49a8f3cc41fb8f4c946f398c83a83f5211d1f6e51a833d14450c963ed832493c728dc6a389e1067a278a6a3c3430692287a51bca3705c20cec4fa4d439a860b845c88343153d350e6a18349067a2ab26a1cbf906762b8269fcac1069230f269ecfb91c2a0fe47cb4d398eb233ca1b4c1d306d1022e8a1808a98f331e41394d378cee366c2a14c638d3a318a69ace61219a391a698ce551cde0fcc7264323846e1a740b787590a8621143d287dd10f20c8c0cc83010d7d34ae79485fd1e9d34a63ac8d23846e150a06fc01701bd340e7bf8d031c151f063e285b70f81326e00c8c9a9a43385c1fa8fa09a2738447c883f51f35340e1fa8f80806f00dc7064d01828a4af267ec3f707f24172377c6ed22b51556377855499eb00a40674cf39a46150a672c2670669337e13391fa99af1a743614cc980763322205c40b00d235ca664c087197b450c4044cb9a33a150a656c1c706c918b642388670c590b061608628993700840504c9980d20faa16ec65502460b72645cd8f078931ee09180f698f300841474c77816e0a3a0cec237033931d611b915098e708cc90d448b893a122a1a7c519069d31b60228cc898c71d446d24c5d8c264b4262bc57926192a860378aa0978b08cc5e24bd18e02480a3dfc5a10f7d1536118854c888b08ec2224bbd82224a0216cc04305b1030e2bc80c28dbf0e7c36f494580820f2246fc51f23ad1dee2c3877a8d73061c35c48dd808e339243dc52d2535218629591ee90bf14b4911485d875e21ea41ec53521c910962bc8424907700240b34833809606a40b248218d6249aa40fc5a10b461d3a191c69d0645203629f927108c91fd6845908709ea42123f0c5650aba17523ebc07107d11f4e10b820f03e91efe2f185890ae11e7e2d483ea8e1301b411446b984da0cd233fc67f1e1e0bdc77b467f861e0be47bc464b82ca07d22fec4a9095e3d1a2ebd24b05d516f611a81988b3309541dc85b12265153628e853e8a53237446f8570891713d463f852910762082243c48709162ea40a28aba891705340a38a92890f29b457d8149163d116630f8570888b035c94391cc884f17ec3a98630882b0364308846487b302bc14843b184860eaa1a7d1a9106e14f20ecc23b257105463ac92aa81ef195416d40dd8eb208dc3eb92b481870fcc8e3400f801e030c97280dd198a371422385b5001a3744994843b1b7d037622580c3802a0f442da800f01ba03dc006870d25de030c0a88275084105466628dc50d72017c29c844f1ba220349a18d930226327a07bc0f704ea030a07bc0dd001e00541e885b5084203dc0079345002903766cf800f81ba003c6868151054232ea0abc6630d1d054600780dd02a211446d44151801e03741518d0c81bb03742c985b51bbe1c32007c1d902a2003c00a85790b6a055c00683b119520d3c02383032611055e00a83f30af203dc0228125078e1fec3d187bf05b232a41828156876316d462b870c869f00541f985790b6a3204643800d007a0b6407b8bbc83b3003c68482a1196d055e0ed815682a3003c9728cc11b0616d4006803d002a0fcc2bc80f7078e1fec3df803d069d003e00a83f30af24b94007815101ee01141e387fb0f7e07641a7cd1705b30c2412e41d9801e4b946c141518af214dc2da870d25de345c023885f04ba4c3497f86b3193a06a4275400f802a16d4007815109ee34a46c6830305b105460078045002a0fcc2bc80f7078e1fcc42c87f7107a1fec3df87a300be170435983b1088a163c1a781510cc61a3c3828719061e07621d8c01507e615e402280f7078e1fec3df8d2904ba0c246c641d99a26347c0ec84f50a510d3e092815704ba11640ec42d987e615e429b85b50e1a13dc694804704ba4c343de86b30f1a13ac0c781a9262e32820ecc1df1a3d054617c830f1a09003e00a83f30af2017c29c85b5001e05443868045078e1fec3c787bf03b2342408c8d9308364bcc64341d9861e09720a8c3f30af2054459881d90076315c64341d987e615e402f83c70ff61fcc3c788590b821acc8c28c57031e4c5c643415187e615e402f81511a120f043fd87f30f1e21642e0834918ae321c01d931682a317dc1f9857900be1d0439c804705b20f1c3f988590b821acc3908690801f00542da80f7093a1c340a8800f03b20b641818d8885b3013c0f890f70f6507660278d091a3e07c40b382ef026234120a8c03b008e321c68f81a903e2058a007c3f30af20ec402f853502a2076488e82d90f6a003c1ec848512890b6629b8535090e122c5e841d98fe20f120a8c5790bae17643848d13261a097435992ff0cfe326a061c0150762017c11187470b6a030c006870d195a33f4977824d0af6350c0a882d9082a0cd486c8d310cb6109c69c81d909ee09746a887b7069e1ed2213c5b50186351c386800d195a4bbc6a182d919ae10566aa84a3093e34e422a8d4a85b30b642da80c30e1a33f40a8857b002a105469c83f303b24c2a20ac5b519ae351a16ccd470b6a) (q (ReplayFast.packedGroup 6 0x18229e1c66109254f062b185d4a1bf437c1bf836d1739437e86f8ba89e9f3d3c84052838ace4a0a9dfd3bf174a0e1c5df53bf86fe0e3460f53bd8aae15843044cdb868a0cfc66d512d87b244b414853bb8bca18229bac75726e94ee613a81ac819308f406441598b96170c8994153801e20fa002c159000a054a896c0b703f142ee3ae912ca12342ec1fb9090a65b168499653b78eba1d5461f4aa1826a2a82415c51910550b062f682c0a74b161c9d253898bee4e22906c61724191f0e01c87c29f031bd47c04d8d8d62363243dc6fd10f5457e9b3915ea2c34d9c8b05383a70636e28e4c2a51ebd3d8611b91c89d433a84152829f1ec13a8675082991d114e667dc93991dcd3a0e153829d05463a0a3cfc0690f3d3a962d086289d1f2c7c28e8c2a9cbb46f47528e5d05363a3c2518e989d4b0a8414a8ea509463aba3c5c5870f154ec62538ec2a75f3a0414d8f52a37b46f49d74f4fa16212947a751bd852a0a8475046878b06011425791bd0d0d480690093b08cb31d7432c8db4a3ab1d748ea86308b5733b427542c18b560b029dac2a11d594ece7c38ebd052e3fa29cdd3b3273548069008f69053e3a429d9c29f054a381a9d8d0031dbe0a5c7d84df18b5211b43144ded9bda0fcc6f8509b87f20fd484d51e78152479a9d7cf6105363a229d6c2a1052a3a6a9d5c2951bd139767b88f6109463d9a6c5c4a9093a39723a6c74d0e96362a9d4c5831f753c567898f1d09463c527e8c125094a3f429d3c4a3225d4e962bf85791f7141fe2bd85810b0e41fa9d1c03b225d41269d184af094a41229d1d037094e40b29d0c7f1223e10b29cfc6530d09446688c842aa73b13c4273818109b94e6e6f482991bcd2aa61a08aa8a7330a5c8044d799be635e470a477f80b61dfa900c29924014e5e77b81951f051dfe01c877f04b94e567cb82951fe54e4e87381b48117202401d808aa72341d485e84a321514e3e02284af225d04f6336813ca71b010c6fc538b8b0209729c4c57f036d4e1e1a08012a70b17b431453838eba32ca6f0c75d1bc14e0620c827ca6ff44fc924537d89c244e29bdc1ad036606042734be586862f929bcd2a509294dde1409248a6eb36e42dd8cb2a6e716ec31953719e72128c79342af8ebe0aba9b7cdb523a7474c3174ecf87ea3b3a9b6c25504f94dae11b88008fd71d84064c7eb2245031606280c921d1488e8d1922322f14da614b8faca6cf0ee41db842082af163c0ab4d378eb234da9b2c51722d132e63ac8cb902a14d8e10b821f017a439a9b0c4dd13214d7e86d8cec84cb0184132535d87b613729adc37506ee2c921f0c3e109b94d665d9833d17d9300e3718c02a6af08f42a1535590e21c3a679c7590d3633ca9a5d34b156d04f609e8498a6a7390c1fa9036a6a34d449a98a490692279a9a9c345068e27d29a8c2e114460d2c4f04b49868e0d045a4528d86722d7a3edd28d0fb62922946d28d068e0d0450f528da51a0b829a7c04901414d3633b867b14b94d2e1a48ba4962f0ddc58b4b0f9d9a0fdc76e47cd961e1f329a4c0e10565413681c904d07e640ba9a3c4f1079546a65d58b97175a46a45d453458cc60ba2072c0e500e94d0e02e805b1fa54d0611e8231046e29b299ed0711cbe0fd48455339977e146c5dc532b97260f2a994c38f1881311e28e8525188d47be2c591ee9a7f34fc5d753278b520f9a97fc55725fd4c8e0128021002e09b48748074a0bb19ec82e8adaa61b3e6c70883f71f5d31161a58c448d8b135436248e5a61a2394170834b11994c3649d899b06922352985c36b07020e0c58c530986960d1c54a5307868e2fc28b0d1610b52108297fc5590c514bf61c08383168d4be683e90c107e6425a979d09307ea41e2978c0ad015608a26d7c017003203ca261c69b07a636bc26152eb8bda0a3a968c0b704514b16252885ca5830fe46f752b980420faa377c6ef0a9943e628e81bd21f14ac61a18b48a53717b41464b0f828a05245874ccb8eaa332a938c3d30a8649c49065283804a0faa935c09b02fe4482931c5630ad218a292dc34505c14906945833298ef0d8c63b8364a447073c147522188021372665c2370292148c665521d8bc6182290dc25504b20cc2901c5ed110d47be2d085d488b3188c22c51e58ea219d435f51d78a4a051c29e91c9a392065a680c26900e9335e0b782370676340243bc5bb19ad0c961928876a397013c0b051c78e6e1d142e984e50db9465e0c0809b09c6448226ac3bd077213528a8c259077a19b42b84cd78682335a8a7c3011ef1451611b81472396466a7cec6ed0382140a393cf9d07ea3e52362c18509b51b0636287270d81450e1e8880ca283072424c511d81e608a2876c23114014396059828ea19b45cc28a509998aa313433d8bbea11b05240a38ae6902f03840bc8816a0bb19d433b8a989f9b19f4170481787a61a7c40b4f8b890633b27c0c52f23e93cc63ac85429cdf062c19b4e6182f2130272ace611caa2c1a730c145028e2f2a72ac149166d1f3657b8147171d1e4e02e87cd0f26021a6efc7370e8a1b5a6edc7c11aa137463aa85230a7d205e40b84649b9312142604dc7846e3652325c029038a192a6dfc16f24411dd62a987749b7b144c28681cd22e51ea63ac8dbc8b7b1ea42de4dbd846e1f7a6dcc75d0a8536d63ae853a9b5f081c23247df8fbe) (ReplayFast.packedGroup 6 0x7249335465876e0ee483c8e4928c30fdc82d494d91fa0dae4a6836b038e25d410c9461117a51941bd89c6a8cb08ec91b85f70c0a270c3ae90fb07720eec305861108e226baa30c36b038e25d41b682cd131d25361b581c712ea25341b6898e929b02fc1b581c712ea046445e894d0596247c140921308ea26ba909cbcd242649224a6c36b0432046445e946113861d7411d80bf129951861dc83bb01ae0364a30436b86d625023bbc0f10eed518e4af8ced137551864d78777123d0dae1b5838d138d517e164828e86d715b42ae836b0d26001ca2f845128c5517e2ae856d06d61a4c01782eb20290dae2b6802f003e517c174928f12ea51840b281f704860daaa30d20906d70dac4c7545f8ec615b401786a728c20bac37b929d0e42518c94a8cdf005e007c0b2945ea8c700bc00f916903f608fc0b25461805e007c8d8816503ee083c764545f8d4e1d8c0fd802f0e3e1c84a2f81f7041e0cd4764826725ea4a5494e545f842e071c97a8ec8a8bb19a4249545b847e4a7a928d45b06224942a2dd45b1dfa0bec777545b85f20c4c7be5459846e08f4560545782fe0cd42d686b125bd515688681f4a8a71d8c27486dca8a302e421c544f8b5a1a9496f479f8c3a1e7a2f2c5e30bca1d3a88ed2f1223951367a28ef705fe3c3aa25ce5514f2053454f54438ec61b72a1ed43d28860cfc19d8baea8933e447d384a51ded4e963308498a0ff1d1439b86dc9f2f41fc9d28f970aea3e52a23c6890d1615c2a22cfaf0d763ecaa11c76b2845510e54f833915812d7e19d8b5ea88308fc9e881b0a87f1d9c683543d97222ab41a28be8a8773d0c25790bc9daf3b5c2518ee0a8730a3c14585f106c950de2b08438a86b15e42ce8c8a957729cc55d4b318b0e2cc2a19d0db224947160c086a509c613628d4c83523513cc611d8f30800b47140024e6f8d6239ba30ac3f90c2a1092a18c247279150be2d8912504e550b60108019082d50ae05d85f3051d4d969fb8498a6bf1564670535b8ac6156c2ea530b8b261a52928c30f05ee3c42904c76b2411374e9af91249abf15642b486949a833504985935b162934665d9836d1745330e68c92511ba60e8c9b28cc3252a0a546af536585423462928cd1924a2357c69982a51985494614c8d18a25b09ec0da51218a6e49425e8d24b05d92b6e80a82e095ab435c868823f253e44b2082c04b224103fe07f820102092ad61cc816f0f5d209629f84b7104a210a282c53f106e1412539d365059a27b456d8a7301820b14544844520922ad428b851d17a22b52a14c6f72295474e2ab85630d292b6e56d942715b144f68e991cc95b7509456d875104860b3416782c513da2b5c89e8a88a6cb0b3c56b513d8c2617ec06b823b06f644f4922853f156a02fc9b254278ed60ec2a12c24322e94b4614580b325a1508e35386dca4af184c659c75d19664f9a90fc75d24ad4126117921e9e2b412478a4ead827a33b232dc485256904ae095865a994f171c2e6857090df21bc6534e979d2e0a5475654218ace157c2ea541f854e3a1a9d4c579275150768179045094a3c5aa0dc5610ab217529e7c257279d50661529126a82f17446cb4ec98d4e0cca750c6a723f5369e58481f29ab3027c0d94cfb9d423fcc7cb82971d91098e67d82629a17342c15182951b4e34bc6ac541582224d3aa09c009009620ec0b281e72219449e7a19075094a42a240bc617102d01fe030807e9a3f1b442734cc7998e347a87fc05121fd376608c925e998f0a841518cc708a23762811c5890c861822786d0231e22128c7865023895e129481142afa7ce449c157541181ae4a12a07c5a507cd07360e881cca81b164c346540b847e13c2a03c1d30dfa125ca03540983a6501e3808364a413091c1d541cd839a00c237ec1d324111be637c86fd0ae1501602891008a9f00642a746a98b461aa42b8463b8c761d3a970c40925c1500e2049401809606a405053ff83e2497a087c0ad25e24434087934ea24304cc018465b8cb60b6a046c08d22414ff62ec842c82e7167402d87f102e643cc93f50bb8c22149485d53dd89c64f72863c6890d161162709c3a10d4e1d3a2e5c0731c25170e2e585c30ae13fb635286d69c43431c1394e0f9fda3fc41fb8e208e4f383c6d187269c2716c41f54e0f9c2638341f98e0ea7f71ab426d53f9a4960b9a84cd0990cea2ed433b8c4a9f9b3f344e389db0cf625427e6c675138a19dc4a046758cea3f329fbc6690cca1d3a7c7c49f1f1d3ea62518fa8a7eb12a42578ef8a39f197c32e874e9b0f03848e74d859b0e361411440c98ec203229f9c84912954fc639786c2a7df16242ea53ed8d461a842b847e784720cfc3f38bc4a36b1da48da86a10d121b5a9f5d04520a2128c81753e98d4e337a93ec23324f94f9e3ae894a990b1d641a38c8502a14f963b1871aa7c71d5c4a58845108e21e443386bd0e5e18ca9f0d01120a20bfc7c153df89a201c41f653dd8d4a136a9edc58d22014f661f3932727af16b43a753d5903e17529e9d15503e94d4e2c89100a07f4d4c81f50b1893a12a485853d182ba056c1d191b30452071491553cf84aa0b0a680c08f1a0148de1dd83b708b50cde91b8336a79b01b41f453cb8fa606c23e5c6130c621f2c15853738eae4dca9e4c17f03594f1e83c84a120d54f162c585d50ac62f72989c58f2626))))) (q (q (q (ReplayFast.packedGroup 6 0xef40de851d0a7a210440a920d0f020f4c0b5899108fe13744cb86a500f9214e23b80fc906f03f441b831f133e01e442985c112d5214e03c891901c2185c18f899f01fa11fca3c89970bee1d741408bb105051706015856b09ff0a3c44144fd81fa11f44c444658a56519207ec07905a601e448c88b701ae0c7c4cf839b07720ef43b288df09fe145c298852b11ee264c11781bd0b8211d423d898d131205d44208847109220543c0879908ca118c0b583d3132214dc26e86990e7a1d14849899b0eb2214c27e80c1076e0ef407e83f51d85170618f899f003e00ac27f8531019d13fe4c7831f133e181446f8079123222dc06b839b07720ef4a329237132611d423d823b0a3226344c484ff11ee14f40de8841102a1e0492a846502d60f4c9b044ff817e22dc18f899f00f22464015856b051e220c909828112d5135611d8100863f24eca3e847f09fe13543aa831e89ff24ec94384d589aa23dc28b851b0b810c7e45b823b0a7e21143d2884d108251fc40a88b7047601e448c80d70eaa135447b8da10736009c2b2801f07720ef446f852d10a2264c23a847b24c226344c4899b08c649c44c88ced238a09cc4ac88d501422f1455a8081063e13fc70d547f927651f62fd8996a50f17dc3aa8079123248dc05f947d250e22daa3ec4d5019623da49dc93b131d499ea3e88529277135447b947f24ce264c28d87551b4214ec4218871127551fe3aa8da10a2e263ca3f893b8e1e19f449d547f8a2e1d54446c88d28fb212429d528781ae475e11d92870a7d36861dd83bd0dca368226ac8df09aa266c3a8926100f224641cd83bb077a08c4293853f1082212442992cf1b41237e03c89190c26185c4cb8475131920de23b898c89ab0eec1de84d50dfa0df44b544d5931e149c11881d50e0a00bc1db801f07720ef44c98533106e264467686a5238a256426a88d502c205bc26f81471e5a3c9c4c483f523ad20de29382310eaa237c41b853ea8f713a46a484dc80f30b1c03c5479876e0eec06594778a62116aa3ac23b23a94d9e2e9936691c3238437e88d0934b0eec1de896f0dfa2692a39c69910a151c62fb8630a8df22bc67688bea8db1d6429d546b8eb21d744eb52b391b24acc47154698476200203cc2c500f1519e4778ced11fd4eae9d58de6a8cb0eec1de8d68a66f184440052f989be1a9426a526187720ef434e869b12b233b44c850939c261a944ac899102f24cda450c23b0a7a1f7e423879917991706933899289130a9c5e641758a2e14f203cc2c900f101f69ba899a80f3265c381898d116e0aa484984810eba08ec03b861111420eb41db83bb07e205d435985d326ce137c272854321f649cc4c888d5131e211442088470bee01e403e8827102a1e644338415179a18cc1ea80bf014a15d42e0861508b6215c28b877102821224259417587e21d7411d861111420eb44cd87df031e42cc4c8869b0a8649cc4228841108e20b440a8799082a2f3402e80a5006a02243c3898f0ee205d424484c0a1670ee41de818109c2135a3efc99b07e21d7411d861101b20edc1dc83bd11aa34a44208847102a1e6443384150c66498427584b919da376c3ef8958a12722dc4cb8703131a0364831c23b0206416e3cc884727cd396e29692668e07189c3814da192d61b8c37e899290330f4c40c92068e070ee41dd80f108e1190610b820f03ed0b2e4a6864105960fc42b6855d1b421c0c72d905b0d1a139c850505b876e0ee41de909320c6453482d85d128ca128c1fa9088a0b70edc1dc905aa0c7174483150a1876e0ef483e5063876e0ee497c906303521b6a831c3b7077a418c83484a71e4d424e2b6855d0d29418e1dc83bd200a0fcc84484a51e59401685684a51e8d396e1f8856d0aba0edc1dc83bd09d24294845907109460fcc85b90b30ba21a32381cda105960ee41de8ced20c61da435284d509ba085c107822121ae07dc72d90d924ce331c2b6802b0ad618fc3a7870328be0d8230ec3b9077618742384e5b876e0ee48028e5b0ba24be2802d0050c9a519272dc02707720ef4251908907ea4c6c72d506385960fc42b6855d076e0ef4346906309e241f68529071094642da831c56d0aba1a341dc83bd076e060426b90631f9a42ba831c56d0aba1a341db83b9077a06a48a68fcd20b7425c1fa907c9b4319246d05005877a0edc834802f20fa129c4198f269b430b2c3b287210dee00ac2b582910e4b36843928fb49b430a5415190048597499c1db83bb0a4614644ea87650c0a116c39080bf019611d437b88c1136625f41b689930596248c14092128c8325341dd83bd0c82148c28c890b1ad2240a320c94d28ce0edc1dc83bd1b4211d447c8641214a422c99e84a507a63cfc47f819f09ad19064a68da108fe22a411d853d108e1e644209467004e0ee41de86412112129479693191ca20fe432690928c8311d447c80d904760edc1dc83bb077a0fcc1fa83d301fa23fc05f8ced08b623bc3208399215a51a48504da1929a11fc454823b0a7a2104a3383b707720eec1de907120d2416c8318da128d211d447c546987e20ee41dd83bd07a6117c47f8ced09c623bc483939d0eb21a7439e88510a1a13f44815467805e007c0b0847f11920fc401383b7003e22a4050808128ce51a472484a51c0151a6250849d1bf1519e1db83bd1bfa396c2558e44a4cf) (ReplayFast.packedGroup 6 0x1a6c34e852919da233a4d1c02b0ad60e1c03c828f00fa0dec1c8893311da267e94e87330761266e3a28470932f026c8d249938c2e49c24c8c73523f506fe46289b701ae06fa470c3bb077a23824c7c3b9077a257467689b093130ee41de946e92d71d641dc83bd0d7e054445bc69d116d25861dc83bd122233b4490494587720ef434d869d28cd235e1b08363041a1ccc1d545b7800600ac2db48d5a6aa210a447c23f03e6215e10b81b081cf039c23848118ebe18ca3fac91d08e6246a3f0c09f26cd1f7e381891e8fab3e247f582971d7d176e4bc86fd139117662ec82a1052a3a9a2ecce9105363da22dbcbbd2401160610e874e892324bc6768942825715b42ae869280230edc008812b1f0640bc2c380470921152676b8ec4825700440958f83000600ac1508eb902224ffa095c011077a0edc0958003283a09ec7c183b7205e0ee48268b3082570bdc0954491876e0eec1de902f208a410482590dd19ba31fa095cf8300230bbc0088003092204ac13a8548825712440088003077209ec09587b710ae334c7cd8cab1f5d04ae1dc83bd21e615f4132812b210d1246001831904ea124413d8fda8a930ef47ac8fd50b0e04ac6588cb48023000c1db8549063200422a4c3b7077a419c1dc9059000604ac3ea90fd04ca004227ac6a706610f2618c83c9025512461db83b91eb23f3c62b8fd2885b01e448f43c98faa43f41324317838e0d8216cc7df27cd096e2b6855d0d2a2562054c3bd2089004613a8fce800715b401783b70772096c69a827700060c5c00890391fa60c64174901c8023000c18b83b70772096c69a82770ada00bc00883f5205e3f3c18c82e9203100461db83b904b634d4001831704ee15b40178e3b1c3a0c641748e308007000c1dc83b704b634d4054864d04ee1f84015856b07760ef40088a3705b20fd483090671b3e3f3c226826520e21f1427a881125ba3fbc14782910572408c37e86f70ec6384c4b042d98772096c1db8011146e000c69a8d1304ee15b41de8e471cb238742db858704ca1f143fc83c9093a128c99e85db1cc9004600183b70772096c69a8d1304ee00bc1de85810022391c72c8e3b1c3a16dc13282a50f8a43cc6f787f90f6e0f2416c849d1bfe353c99e4011876e00e41fa902f1f9e099487987b706064e2a001c3b70772096c69a8d1304ee393c82c8fd30b0e223c84782a51d9a113c1dc83bb210a17641db905900760ef4843908b0fea127400183c90fe243cc88f927f085a15240088490911f0ee47e983bd210e0edc82c83bb210a1134228908b1d9a12744a287f121e6447c93f8547192d1dee2cd86148b3f1d74060878885f705cc212425b81520edc1dc893d05f641647238f9100721dec12d902f11ae0d141a3888f20e60edc13b859f205d1dee1db893d0ada00bc4ad82e920320bfc17e82d720ee3c944c4896e85f702a449e856d005e1dec46a895b05d23de416b896f1ef20bec33f89891f65235605483b90ef63e6c4b585b7127a3e0c46b83450b3e0d1c13b88d51f5d235e054807900fa0b3c16688d71171263635394168ef702a449e877b059e26323bdc0a9127a1dec1bf80788ef702a42db896b0ef624f446b88b9059a26361bf807c91af02a448d89a701ea0b4c88b88d70466487a3bdc56d005e007c1dc82e9131a40744c7877b18864c5a3bdc78f0ff61dea4c7c3bd20423c3c25289a0931b0bdc49e49898ada00bc2ae801f0d2a4a3c0b3496b9c2238ec1de8e59015224f42b6802f07720bc471882e905d633b41a989a3134a12144d045b78076011c708459f868a0ce41a388d712b63a844d644fb89462cc2126c57f1011082e3098611136e06fe381892682db32f404441278e7a1ccc36c40a993120ee41db84210c9a0fc4015856b0ba609dc105828f0b6e02a47f7829705323b14228907481530fc44c485b707760ef43bd87f1223e02a472c8e251cae397c27a92dc81531dec3fd878f0fe2447c87980470f1609341d683b9077a4d0c04380890466167c14b829909f602a48f392dd02da1dc406c8dcf214a06fc093928489f70eec84f84511da905b6119911f075a0ef405491e725ba1dc406c84f509f605b46e192848b3f3f9c7fb8fc5067609962cf82648b6f0edc1dd83bd1f4e3e447d18fad1c22461c7b484f500760f0c05485e12741082e1f883b707720ef4154896b0b6e3e6c7c88f591c22461c6a8803b04160f0a2dbc07905520ee41db84210b6a0fc41dd898d20b240bc8308fcf1c8e01846a880390f8a43cc2db878d0f6e4cd4044845f068a0d2c9c58dc713ad26363bd878b008e1fc43fd90f30f1e263c6a88fcb131a38724c7ce4f207226369a18345011125ae1db83b9211641c47d6896b1fb126261dc83b707e200ac2b5844f089a480414782b50552262483a8fdd211e25ac7d8498987e20edc1dc82a31f363e447ac8e110afe20241058d5092d73544105877a92b30edc1de893b9e0241dc7a284a52155246636b88f78e7a1c7246fc23906da0e1446f9239125a245444188e891bf0edc1dc8035054e0a6c7f990091ff623562bc888e90a708e4429810301a21872429c83910a522de4b38ced139d214e887891c906f0e641cd891089fb0fc407e8481063f0b3c03e40fd859a01f618f899f00fa11944c9407d80f22464429898d01c2185c41b88f7046213f407e839b0772)) (q (ReplayFast.packedGroup 6 0x1eba1bec2cb06de082c0df83bb1f0211dc8b6947908fe25d44be896f130225cc2fb946b0a3236d42dd86110c590b2e2db836f037e0b2c45c853118850b2e0ea836f0a620b2c1b7802b0ad6120438184ff06f904ae37b812a8b6f0dbc015856b0b7e139c2ed860528be16da2edc5db10571c0c24045db8056007c067856b051e17622dfc5db005615ac1dc83bb077a33b40c084dd0e8a1cf441584810e0611c41be8219051e15b401785be90570ee41de85db0302137439e873506de18141b7812b82561c721bec20b037e25bc4c088b306fa24522edc027003e13c463f442d87760ef42ed436f885a268c1b747518d3a0cf48f2442d871a0dbe7e6836f041606fc1dd83bd130e1bf44ea851928da211443c896b12a20d1c51b807c86fb16ec92b436f841606fc1dd83bd06de25d44e386fd0ea22704371842d10560df44d7482b885a271c1de83bb041625d437e89c10dc606fc3a8836f0a3651b442088510c2e247c03c8383128110b61ca839b08591f7e2b6802f05d24a3a3d7c3b9077a25e467689548eeb1cf438f46ef9292184449f437d8e0611dc23a891f117a270c9f3861322b5082e1bd820b06fa242c3ba81bf116e271c1cb87590f5e275428c946d108221443ef89b90e061bbc49647df8c2e24b41b680788f5f082c1be8e5b12151dd61dd83bd0dc21bb46ae89d486fb082c1be837512a11bbe30b8613137211d44ec420b88ca082a2e0c77501110dbe0df83b9077a2282105c1bf04160dbc3ac84751366170423f88c08b83252c420913f06da01e49bb892289234eb49d7436f841611d424887af08f623f44d0836f09f9124630283530ada1574015856b07720ef428c84910a6211ec14885c1273a1a4c7eb45c1a0023eb414c90b4892314640df882b0eb211d4376839707720ef4248894511f223fc67688ef270e01e4474861724cd1246248836f00f112460df8375105611d448781bf0eb20e5c2e0898f0c2e124437745c18eb20e5c34e86ef0c2e24fa105c20b06da01f4a12894907162412105d46b041627042e089b30e0611dc49189cf118117062e0913f0c220db403c892301c247a22e0c611108221948cd93e712062304a389478897f1214730420ba8d606fc25f85c108ee082c3088613135e2474415851900f24e1c4c7420ba8d606fc1dc83bd04161f7c450c69b0d3a518a3efc3970dde23f43d7c53106d5082ea3584bf0b821bb41cb85190a762104428869907720ef423e820a8d6f210429d45c18dda0e5c0df88bd105614644c4869d0b822144420946c8b83184430988bb0e0622aa25fc1c10dda0e5c0df823b27ce210425f869b069e170225fd3e7108206fc1dc83bd097e26ec676895f0d3a170642886110c261f7c4d744bfa7ce210428c84bf0b821a7442886110c2626c438189208b834f9c420823b0fea21446a686b7055e273c03c8960897f4f9c426884104760ee41de84bf0fea214434c84dd02d61ebc06b80d90b811fd630886130b83263c3818960897f4f9c420823b0d3a21443088613097e01e41a082ae897f1a7411d87f50b76467c33d890e88bf1c0c2e0420ba73a076608e8002837f07644eb81bf124e082c4e788c4841706fc493845f108e219c420913f03b2275c105946b08ee26dc25b8630837f117c0ec946b13ae082c42388670c6207644eb80790bf6276c25f8531037d12fe1c28906896f0a74924445f938a117c4e9851903b251ac29d41bf938a117c4e9851903b251ac29d81bf108e219c2fb81d913ae082ca358630837f271422f89d30a3207644eb83b70776116c05f80cb1b6a2314423823b0f3204045e681be88bf117c72d890688bf11944ed83bd07761bf41be898283b30eec1de81d90dfa11944c189db08be14b41be890688bf076423289db138a148c2b6855d0d1a0ef41dd83b90a1a117c85041d988ea26dc25f8079124e185c1cd89d3096e276c371875503b2271428c856d0aba1a3485083b9077a11ec29d939d28e6210225fc4b7070e276a25bc1d9138a274c28c8475136e0edc1dd860508b611fc05f88a1118907662b6855d03b214c434989c507322564302876507720ef438e845f8e7a11ec9ce4399805e007c0b341d9938a274c28c8475136e15b42ae868d13b614cc371847f118a0e640ec89cd108a2104242882d106a140c10184bf07a611ec4d6439987720ef467689650dc6271428c88c503b221144208827106a0e6428181b908be2564227847b281607ca22fc9c5027e19d425a439983b2211c3cc884310e22114413884107321b8c3aa89c50a32117c3aa8475136e271425b84a309121c3a25bc13f138a19d425b445f88ea26dc4e283b707720eec1de895919ba129c252906520be117c23d88510d324e7266ec9c512b211d44db83b707720eec1de8cdd08f64e7434c885108be3c842518f3499bb0edc1dc8f3309463c7a65ece491ca20fcc733495b92b6020445746c18d7e1b0434e89c8996b509403e4c439e62211c3cc823b076e0eec65a891b2472273c05f8c43134d32d66558078996308f46424cab86fe24f264bc7590a9931fe050800291cb50944724c578eb2153442187ad046214740de830503c5310e302845a916f0ee41de869b116d28de16789d9074a01e449682cd118e273e11d921e9393256c2dd896289230ee41de869b0d3a12424d2c56d0aba15ac2b283b9077a) (q (ReplayFast.packedGroup 6 0x826013802b0ad60a4c00f818f014225544ad88af1222082447780cf050203046f442098aba15aca128967059e18244b182810bf638a2101c33f068a24ba0ccc799108e4ada0b0c161067e0d140cc892e837f43ac41c419982c20d140cc88ad08ee22b4163893f07720ef46768943115a08d44878761132611f449e4199833205841a28235037e080c22e82c912921bbc3af820910d618cc2da825b00ee485a12dc26704f9082642493e6840706fc0cc8161068a243c3b083bd07761bf41dc8ced128605c44a38203037a23b4104924927e61f3a104c27f11060822105c8471295080e11a83950f020766420894a837f06640b08345037e0ef41dc8ced046a0e544878943127e05c43b081d903721e04420935683b31d840428203043e05dc12f820b03b21f3a105c2ab04fe45ac104c38712a1080e1dc83bb08e2182c39f82030f9e2f8414142038c3a25243af81d990924d5a0dfc703127d06660b0834503321c0c0df80d9127d06fe0b0834503320b1c4564199837e243c0cc88ac837f035c487419981c211dc49f4161810a01e403e876b02560ec40b083ab049223f40df819903b20e4446341d981ae0e4449641bf810a1dac1d5820f0ada1574353817704ee1a5436b419980f201f409580850ed60ec40b088fd106e257c0b783bd07761bf41c889d521f20b3c3ae89d882ef1a9c19a4161831e04ac042807d0ed60ef42b6855d07721a540bb8ced0d4e1b5c017801f02c2096c04285d309d105de2b6812b0aba1a54017818f003e058403c8027076e15941de82e904e63bfc0bb833b063223b478681471e1505de2b6802f05d204ac2ae8695031e007c0b0896711de24bc33e81471e220bc477e4085837e02140cc8177069607620bbc3bd0776066437e8203010a08dc0df8759041223f44a281771116211443c86bf0cf623b2104c20306de0824298894c841306641b7928f010a063c2b6802f0aba007c1dc83bd0d26059417485ab12b106661018085046e06fc1b7820b12ea23cc104846512fa146444588450f4a0b2c0cc814912650b2e042836f037e0d2c65a4203837e1d64042836f0416080c4ba919b08ca21144be882d041245141a1865b0f5d0826042820b02de05c43d74203870a07661b7812b80fa1d9c03c86f7005615ac1d5820d01530a3c1b34085825611f41b7846502560fc410581bf005615ac1dc83bb077a0214298836b0412227c4be88b311a2076414887590a3208ec859909d21123ffc44589790bc22114420869b105a20d426082030a061b9c054420986de0214298802b0ad6220c147807904120b2c47280128597331c015856b06de220c14781c70dee0e7c2b6855d047e1f7c56a81f702fe1a4c449871f057e2642104c36f010a14c4015856b11060a3c03c823d06d61194095820b037e146447090b3085a251c33d8c84810b0dbc232808502ee270428e88fc82ef14642928902810b0dbc23281bf010a05dc3ac888b233608ec4544177837e270464b88fc810b0dbc04288fd11b6078c03e8381128102160bb808506de1194242890306de119410588e1128e0e0403e81e3848e45d20bbc84510f204ac10581e3216610b40bb89ba83c706fc3ac856d0aba15ac2b283b9077a08220bbc12b216622fc47f81bd02ee08ec42187ad0182078a0ecc36f08ca04ac105897512fa234424290b312f102a6054867b126502a643c8827037e0eb40544085908a21e40df856d0aba15ac2b283b9077a02143ac81d9041314a44d28ced119e082435f833d1199082646d81bf0cf623320ecc1bf0256021442290b3137623fc0ec867b128507664dd8827096a05de0a6894281531af425a84b10b3615e40229170810b06fc1b784650eb20214481820b06de1194422882d037e1a6c26088a51382082410384bd10822054413812b0e0a0eb423d847313a226cc30891f307aa21442ef80a9096a05344a340a98ce219e42aa4085837e1d64422882d0d3613041018841106a04ac017801f077a140428185df0dce0764165837d095e021435d80a90832059c79d40a9877a000c20e90a6810b12bc0df8679108a20b434d84c102ee12f443c86c30b3602a409583f1075a0ef420d83991e7237f42278085084a39e43f887b50182226a1e0c03b02d90df641384b3027e0ef41db9067037e19bc095841920d61aec78a42cb908220d4422882d037e1a6c26082030a061b9c28085df097a211c3cc887902560fc41db83bd117a23f4165906908e611344d7848920d90b2e45181bf0eb21a6c1b78705075a160c1e087f10fee447c3da88630b360f5434286c30856029462b41d9908220d4422882d037e1a6c26082030a061b9c28085df0eb212f443c812b07e20eb435e859b03b2228c165857922de0f02165c56d0aba0edc1de869320dd07660df869b108a21e43ac882d097a1af42cd8841106a130410185030dce14042ef8827075a12d425880450af20f143f887b51136053444e412b85960df40ec83b9077a4e741b7812b08fe13c4122917507720ef42738ced0e6a1a641b78605037e1d6437b807d26ae211443c84c30cde13f6226871e89871b0426186bc825711fc1dc83bd03b24e7439a812a89870d044e4412b82560dba23fc47706de119410581bf11e625f44b78973192e2114420882d10f2205427e847f05a2260223fc20b037e1d6430888770986) (ReplayFast.packedGroup 6 0x12fc1b6847f097e0dcc49b44bf84b2095c18b91a308fe12fc4b4447f859e0ef418b942508fd12fe1bf8930897b0d2c06444b3849245d223fc25b05520b4a1dec25904ae0c5c8d183bc8857095c9da8f6e8773184c3ae8bb122910c5e23f83b904b2095c1c3839108560c5c47a447f8772096412b899d06da0e144c2831712111196253850288bf08f411b88d28773117c232856f04b2157c12b901507721a3a232c25904ae1194399836306f624c2232c3b1072223aa22fc45f0ade09642af868f202a253a1ccc331065e1cd41cc445f84b2095c1dcc76b075608341b083b885af090c5d0425b84b60b1c16b43bd877a0dcc1c588f0877b24c41bc88ea87730ee4498837b129d0ee61c6837313090c7e0c093dc85af117c12d82d7063e0ee41b688b0863f08f46dc88470eba096c1dc83bd10ce1e6412a8611221e18cc03b85b504f90b5e22f825b063e0b1445a898b05ae184411d875d04ae36e487d88470bee1e6490080bf17990b5e12d831f05921204162845f116a262c16b84651332174c12a841b04f91196308823b0eba095c694927321f6211c21185f70bf61e644ce8bcd017e030490088f5081a51da16bc25b058a096412a88d3013e0b5c4cc84652342255a16bc25505ad119612d82c508ca0cf449b446584b60b14469809f063e262c30880d904761d741f8825504ae09f42da8cf30c6644dc4358ddb0f363d547df82971799117e12d82c9058a0ee41dd43bd863e0ef2216c42d1202146447d442d8a3a14944df442b933a0dec4b443bd86da25c21ddc99506da25fa1dcc25904ae0d841b182190e7e4f3a18fc0f10c4e4f3a12dc25b122e0dfc48642d78ba609f212dc25b12260dcc486425b84b2095c46b41bf8c420b0a0ccc00302b218f20c9c1bf256d05e61b2836102c317c4443412b8d921b3c3a741138a8e064a082d31b022644440328063112503f631c8645239d021625584a5208d01fe35185b280fb01140928791078d01e60098ba4805f000c37d86ff0b85009e001821f01d603bc0da8105036100463af87e880070ee40138003115a01e40018011139e243a001c08500060dfc03f400380060dfc03e801100f2232c4e782cd114d000e008837f00f201f411b8db9108244fc3ae8003040e05bc0b887f512c20a0c14e90fa8007004411b8db900064af40a482cd002222f4922891e803f0fdc815401180220dfc07e4011802200bc095801f01020b44456412b81fa007c0b0800306fe24bc0b78d9281fb0c7c017c16112c6007c0088003004e230c1198081178a1e9c3cc90e3124a1c0c88789b4804f0b341dd401f877201f4167825b11c5004600889a7059e03f2008c16100060214359856d005e007c00882e92021007e04284e5004e0584001856d005e007c1748165077a258c4e589c311c625240bc81490332332c4ec812b1e120b5c4c043bd859e0eee03e83b9800603221d6d1e30a79066600189c3029216f4891416182c2066416883ad000608e43f54199833205821bece3907e638fa101c3f507f240f20b0c08500fa1dac353816107320cca0b0c07d010a1dac167816102560ec44ec8391120905862b6837c80ff482403e402b8d3e12fa001c20300060e1c101837f12a1000e0158161040601fc0018085077a0ee447188c3238a0b1c11e8761139624944c9838506da26d4482845f13010ee601582d104060eb61bf88ac8057080c0b0802b03330dfc4a4402b810a1744164802b0ad60a3c3028203010a1c1400186b30332237c42941998332080a0b0c3ad02c10ede2388480875b03d43158203074a01fc1f8882b05a505863158203047a0db41bf838502c20b1c015856b051e24cc44188ec82c300ac2b58161116613fc4544203810a01f4904820284b748240424203863e000c471807d059a229c03c88cb04062344824837b119250944734203863e000c471807d010a0b3445380791196035c309876b02560ec4473922711910586381807f000602141de88a71176230c8e293e91b7222fc457912b240d01fe03f847d00fe0b3407eccab00f901fe03f88b9195601e403e891b059e273c4d3407f810a01fc27287e080ff000c453847b11c61d749f388470f32219c4e788cb0e06236424492b28007000c10180fc804f4be40424003804e09d40b080850ada00bc12d802702c200ac2b5829104ea09ec00183f1010a1acc2b6802f076e0ee417683ad002240647bc90251f923f8c80e85870f16167403f8281067625521d6c0030836009e04280030ba60eb4013856507760f56139827c87770eb40b08079067e0db44aa43ad8406021403e876b02c215b401782eb1d920e6610783aa840705841a2836d1265000e0b083b9077a080c03c833f0732000c4ad439980f208d4381839912ba22bc06c819902050e66042856d005e099c12d437d805e0baa1b7d39b1af10dae39f871e85970fe47fc420387720ef4101800399da009c00f818f014213a4001425b85d613d2104c76b0ed20b4a101c02b02c215ac1498027003e063c050856d005e0edc2b283b905da09cc101807d04120b2c45988b911560a0412d836b06323f041fa8fc286d70edc1dc8fe107ea3f7a165c161040601f4104833b121e0584101807d04120cec013856504e600bc2b682ed003e063c05082cb010224f2165c02b0ad60a4c12d82811265096e70f83191c31)))) (q (q (ReplayFast.packedGroup 6 0x15c2238cc68ee31dcc3b843c78d6649741e347718072323a216c57918d90bde21682f71b220c44684474b801a115465b440780520a4217bc42d05ee35ac11187470e96054c12f833521b2101a3a5c58b085a0bdc6b582270446085410e885325150bde21682f71a111d0600b92648dd7328c6d683f51b7510b6375874104461d1c0a9858b0e961b4420f924108591d2e3a382230e960cd43a0827702a51d2e2168cf10612346a3a0c4070e8e088c12f8335085a1bae18183071a5912360258166885b43643d982ef1a0910461808f02880f101c187830319c5101e684830519a90fa664f83f51b3d0ef629b8539281d04a629b8539080e503a051c6530caa345c9738d0480fb284428d8a0a80af04a444d841102a6097c02b9289113610440a9825f0e8e015c09488a50a6a20ac21685170e961d0439c8537231a123404f85b309ce1a14300872080af01f444d841102a6097c3a38223066a015c41588ab1146058c19d87cd0e1901f62088129107e017c1de80570a6e35fc2bc807d09d613a435983f10dd501f61de8d7f113610440a9883f00ae063c03e8c9107f24b0a03ec18f082220fc1de8d7f0af20ebc44d92e51b0604a40a9824f00ae20ac24681a91b021c341f980c300c20114092807d0fe21dc40ee80a3177a32da094c89b077a1044454815304be1d1c1118335107e015c1138537042a087429c8d9f1b0a04a445581b1011e027c86c83e91aee346c6d982f107e62cc2094c8650252015c45348a9844e088c10a821d1b3e361417d8c9e90cb104439c87470db9104644d882b044e088c10a821d04f6104436881b51156058c456441184f60ef402b82270446085410e812910ca06d44558d9f1b0a346c1a485208253015c4158128877b088c1de8215082222a40d788ab044e0874456cc9f19e206546c248ab80ae20ac93748a9a5b6226a453c3491145104644d859300a2440420888a7077a088c10a81b4914f20ac0b143bd877a226a449c6570b26088c29b821522024b642744057913614dc02b84a1114e224c45484131a3d22a62c990ff19e1224e44d88a700ae1284006889308963312453c057093a128444d882b19ce367c0b181a910ca343c0a9486590ee226a02bc89b25ca20ac02b8d9d095633bc6e281631b0606a464e886505f720fc17d815280af226c972859300ae33bc0289101081e112c0068cc080af015c44dc7390e82145c452889b0e35229641588a7114a4c0a453c5190a6a14942918b409137229c45688a925de22ac256889a915733e425588aa915b127c24e88ab889236b2454cdcd095211246ce48a79056145c3a08739114a1c7c98148a5905614d42938dca914720ac29a8bc90a3a2c02450c0d90c22482a44dc89b19e1227e0219242883f088c10a86d1230a186c20f81ac913b160c8dd8d9a91371c3467c849f095233bc67384130a95225e32886530caa46046ba489382a6164c1ac8d0e90ef1b4443b4865a5de219443bc4190c35219636887c71b9a12a46ce48538da23612415c82b10a6148c28c8739042a14d45ed837f075630ea429c21510561ce4429851b179e0dfc1d58c3090a714d4632838d179120de52b852314c120ae28b8215043a07e43a08739237d206e164828a902304fc00647f582e24afa00ac05b00ba0052323c6530caa36749738d6e8c77191c31d47eb8c02181c31047e99d0e3afc17f8eb08fc31a9436c47df9eba0a7c7bd47c1853e3ef23dfc23b197118ce3ae86328e07035c38147b582de05c434f47af8b161a523cdc5890c111c26038870882d3074c0b447938ae207d23c8c23f231e07ca3afc0ef00611d6e3308d8f22f114160de82310a091c0e11d91948b4f509416945678ace169c2d286f980ea00c2377c61726911b9e6e985cb1b191b06371851b10a2210491a46bd8466020489893728d53014418e469f8f8209922d4c5a927ad1a3e13b82c283ff1a6c28c848503fe222a001c00328811a1600194468cf3000c653467180061be232dc0030d51073600181cc8c8b000c6d3463980062c220acc00302b118b600191b48c43000c9f6461d80064f4230cc003241d177e00190c68bb7000c9c940c5800603122e1c00326c516fe001932288b3000c22c45bd80061efa2dbc003257516ae001922a8b3b000c88d45818006458a2b8c00324a515be00186188adb000c44b456b8006420a0fec00303f9159600191328abb000c87445558006439a0c2c003030900c600180308a8f000c2b845298b764b22280c299054a3a6a27fce81053e3d4a27ccfc7052e3a721e1c0410785130e10d85808983184c40844bf80e650ba157c23d055d03b60768d008923162c996448b8ec24d5a23fc587275102360be808c88571d849db43bda6424cfa1ddc0030552096c8d943238eb621da190c3f70f250c5e1a48322805b0c841b9825b050211fc07a83bd04aa095c0658e83092210ac23b847d087e112494191bd005a0a842c38ea3023a4eac1fa877e805b0ef418b8531105e07240ea87050ade096401682571eba3d947b5848b09323d9a190c25b0776184c23f83bd04b2095c18b91a3073609540658531105e3a0c24881c908ee11f43ae897b12e225b431880e110d6219440d913f249e47649248977052a0a6c7378e851d26254c27c832114610eee23f825904ae0c5c8d184bf059a0eea25fc2d108ff) (ReplayFast.packedGroup 6 0x107e0028bd0821f00140874413800a504a208c00526f10fa600285d687af00149ea43bd800a18721d9c00525e10ebe00293f6868700148e742fb800a4f6217bc0051c410b6e0028e1285ab001441d4265800a4432114c005103d089e002863c8447001436f421d800a358210ac0052495075e002929e82e700142ce4155800a4a920a9c0050ae1053e002924c825300148a34121800a21d207bc00522fd036e002856a818700147ab40a3800a200a004c00500110186002874e80bf00141144057847e4f2a00ac6210db1003e7bc83191eb1003600282550e221c54300917f0a8d001600680570e0e14e429b800f000a0fc4885801505ee1ce43a3870d107e01141f984e90c36063c36b92e51b6212940928cf70859015e383800507e2003c29b81a909d1003600283f1001e14e43268c7c800b005400782f7044e088c10a821d000a028c202841d1b6620fc02f857900c237140068fd1094a030c3f887f321e6216402b81531b0a45941a1826480af036c6eb400d80ae331c006844f1989036e00a84a30af2030c3fd87f70f46218c06d4061800a003c051841d107e10146d9801500ee0bdc97292ef25ce375c6788d77095e030c03086550fe24e3c2be92a918f5028e002841b001d0016002853709ce028c68d40db802a12bc02282f700ae331c29a910507ae4e7a030c01525ca4b9c6eb83e91aed001606d818f0d66005400782f700ae331c39c874702aa1b640d4800500c23f442bf8583089a378a030c01505ee33e425186530f8604a2002c00f01b61d1c39c81550db206a436b818f0d6614e429b910b002a0ebc17b8535000a4b9c24a8493024200a4328856904f210e40eb8cf919c633a40a78cd919d61f0c129831900c2329407b804102e5075e29c8537001e442c00a83af05ee01149c78dbb1b2235f46aa8dc10f86094c18c806119a20b6c0b9c0a50ef1001600a82f700ae331c29a8dcd19de160c3438045095e1c141d9800482ab036c3598015001e1ce43a38155107e1b7402f857903521c34022929282ab4b9417b85370a6a1b446e28bb7177212145da40db801e1ce43a384bb01b504a66528041225d00563b987c3137a32ea007c00f193e003c0aa8c950252151400a415582aa003c02b8cc70a6e115427391851902104c408918c82ab04a4007801502aa107c368813f09ee0a8c650415582aa1acc094800f05ee1ce43a38ca30dae104c64a817325de4b9c6418897271d05ce0078ca3025232740b9865309f5055629b84e90d6604a40078015231a4bbc64e81550da21f1c6518c9502e6194c20841558d6604a4007801505ee1ce43a3883f0dae017c4499243008e3252094c00f0a6e0fc4094870702aa139c8c686d1027e00343e18c808253003c64f83f10e7214dc3a3812905aa152c9ce84e90dae1f1c8c64129801e328c1f8801505ee14dc64a812925de32740b984e70ca61acc44e412987e2088c29b8215035a13a2007c2fb07e21c1c007801500720bdc02b8cc70e7214dc3a384e709d21acc36b918d02524bbc3e386eb0b0a09743dd8863077a1a0434181d70e16123a0ebc3f503ad0ef6323865307ea36c217dc01501470bdc3c58057198e1dcc227844d19760a946d4400f802a0bdc3b9800f077a1e2c6cf400f80ae331c227800f01461dcc09f887705f6003465d40a380ae331c1118215035a055422380a2883f085411181ad002a0bdc20f9185107e1c34359805f113d055629b83f109d20ef2051c01505ee1e2c00a800f1b3e339c20f81950ee1005668d8c87001e088c10a8155002a04fc0ca81ad26661acc17b8d0d0e9620fc09486d11a2234b41fa80a3271d00560aa86b3190e0bdc66a80150c2a20fc09486d10f8e34446968d0d0146128c1fa93a282ab1d1c3e6883f0252055466a92ef08324e723e6c2230a6e085430a81ad09d51856643800f00be16d402b8cc7027e003465484551a1a185417d86bb1a591f0e02b844f198d1d2e17b8d0d0af20fe47e88d1725ca4b9c69683e91a091c1e68d8057198e113c2268cc5054a37522a2c2f70f150ef664f8057198e0ef441f83f9088e367a1dec773077913ee6438c950823011c2a2414f8a6e14d438340159a2e4bbc66a400f844e088c10a821d082204fc0d6800f07e20052007c2150446104409f81ad044e0874007801589763612007c2150446104409f81ad05ee089c29b821d0a6a36142068d7f001e107c6c891850d660052007c13f107e003c0a744119a12324401c8227044614dc10a821d19c6361420884e709d60fc40c7874b1afe13ec6c887710252360498b82f70aa61ee4669477185ee20fc0a987710f851d2e6718057198e1f1c3a544fba5de360c1f882f709f5104667192ef1b0600e417b86b308221b4409487c71b2236046bf865307ea4e9a208c03905ee015c663883f001a017c65b924308aa0fe46bf43e98b0610421e3c41909dd0d462e4854682e7328c64e84a3192900569c786510ca6124c6c1400f842a088c0d6800f00be4b9429b80450af2005464e8c9f094a13a427583f1078d00560228215044606b402f8537002a0fe40b984eb0d66459442d878d0ff2022442e819506a105ce1138223042a08746c28dc502e64b121dec3f1077a0fa23d9c5630d250fa61f48db28a8b0bdc64a912f19450ffe5d583d3174d0b5629b853905aa0ffc2ab85448ee7)) (q (ReplayFast.packedGroup 6 0x42c02f48ff91fe01824e0c7650e41250631089410e2201824dfc34317b926f613f937e93771bd403049b98e7e1c8207bc07b01ed26de01681f903f6012c31c49b5839a143a4d9ce9305363daa4d8c2a1052a3aa24d7cf8305423ae24d6c35d245d269e4ad8afb070e2c2a4d2c37915f5268e1b6838515f12686204807e913704a444d499d808a39c24ccc6ad0b650f7e35683de932b40049b48eda93233f9475b82971efd263e1cf805e93030a8c4c04987930e38524c5c04f05a9020e01c80828e8f1d1c6238b2e931314645a04987852a38a227cc4f91eb5261614c82a51d551b7636b86570db9260e151829d1c0d260614e8f6c92ff218c0e3895c92fb3a5c14d82a11edd1dc63b88e9092f7155c8e1494d929a176a4bcc295200525de14a8fe892eb15540188009036125ce2f8828c92e340d475b829f1fc925be2f880608e9f1d3c7d8496d85423af24b5ce95053e3db24b4cc0f06da307a4b3c90705960a7c45e46538742062c329912492cb4ecc4b2829f2391259674382991d3d25864b08d4089870d7c26149638ac20a3a4b0c38507220de4603495f851a0a2c2b092b892bb257460f837b17f925761c3836d181d25664ac8acd154e0d0455b495b86fe0e2c1c68b24831b1a940c64959a6620cfc1a58bf092af3114563492f80a24d4a3e6c7cd125e0d245af492f925e2a2a267c4cf00c125562fa854692a7084c11081ac92a302dc148494f8b1224ca4a6c04f03651b0e3ab86c292932d5c5c88bc3102e2f4a2c3d08d14ce053453f45838b06161c9c48fbc928f24ec5394945868e0ce4589494396462bec19e8b0c8aa31544293851b16791bfe3a287370db11bee37d86ff0cf1250631086d4927f216464d493d9af642e249bc6bb1fe124ce27d8608926346dc36b86a704e524be19e8a8086d31c041b4492d8d763dc207ec58f01fa1a52493c76b0b39249630386010d5d20665ae881916d9248e1d7917292433954a258ad6923f155c17b491d88020fbca1991029237030458345e58ed61792002c00507d9245e01480f2922b4c141744911a64a084448849139b7a124a488d0e50ac20bda487c6af00c1241e4838ded07f23b3a486c56322e5242e731907507f242e2484c76305b5241e7608ec707ee37aa482c9051f2612b47cc4905895612bc7db48cd919a430a481c4ab0c75240631d84af215d23fe89086ad0a8d23f634e833d1a6d0bf6a2682fd229e3eca47dc4f11fda13a21efc3df0b6523e65878dee88f311e41f748f597c630749578ab6906f20dc28c851b14b923ce11b89e691e3058c12382d4915b22b473148efa2ba37ba476c4e90ec63fb2475cecb0d763b1a252c4a5095e3b62474c3af11cf05548b948e59cee39fc2518e7891c730b456b833f17e9238647084ab095a40da470d031095e414a46fc4a91e31236e25784ad20e123662b583ea91af235c7948e0307ea3cba46bc8d707f20fcc6fd48d79bf20fdc78f46af8d5e1aac2a345ef8bde0182468cf611a45233ea1d9074919b12bc256907a8a6b08fc29a48cb9f5e3e441f98f9a919338447d783f91f21231e5f1833d183923161c88ac489a701c426948c3816603ca460cd8d09dd22fe11f81f2917b356c67e8e4b07e6394a165ce0f117a0b2c71148bd87e60fd471348bb988e2c9a45cc6210dad22de0608b1a916b06840d3805e91673b749608ec4916302bc0bc828a915f224c30448ad832a3d0a455c25f00f6017c2ae82f691531d8c38e48a7843208440fb48a58e7a1ccc36b4863914a218c58d48a5870e0e1459748a383de07a402f489f913e0e1c1c28b3a913f30c41c88b1e913b1cfc248871e9137063402f4897847e208a449c62101b521de024934f2502155425d48758e2a0d0a432ca0307222942431c391183d21762bc8c8a90b7498c2de4859834606ac02f485396ce2a141a58b76907f17443b49159131a03dc139483b9b2e1b6c2c7862090573a5435d8e98903f18e402f4811826200c2401c115020e017a3ffc7ff100627840a689dc9007051c0a489fa8fff27b45148145140d1fde2b2871a8fe7155489a47cd85c24ac453f47c786820b823e1c18509b90c26184830d1f651eee612833f17e5168e0bb83350b4617523d1c18509ad1e4e10a82e88e971d2c3c98ed1052e3fea3c9c299054a3a8a21cc5ef0871142e28584c28ef319c42894773a1b618d48f8477185461d3e1508ede85fb513418a82fd204d1d2e7458f9f053e3d8a3a3c5270a362ca20e7c1cf0e73072c018470d8db21a8417444d389a648fa384d42b1b6d1c1e35986750a4642da375c21124211b7e1d0817f00bd074601481d122121452071c0eb01c61202343c3a3030208fc1de8823035a025431c468387760b0a340c2b528551956037806b00bd194e1ad805e8c8f00a40b2463d83ca017a31dc63b0c7a3cf42548f228c7b127424f8f2a8c774dc47a5461d8dee1c7a30dc5d31ae5185605b805e8bcb1a9c36b45d7848647022d4c58f06aa357c32e865f0a8a18222cec6a509be1b722bed3971c21089e34685710cba197c1134571a7821a32002c0050e1115ae00285a88a9700143c94545800a18ea082c005020903f600280fc833300140cc412b800a04aa29cc00527f114de002911c8a6b0014a2a44fb800a179227bc00526c912ee002945a80070014001448f800a1ffa216c00525a1) (q (ReplayFast.packedGroup 6 0xa4a6c7c03b008a37da6c5c0ef04e536166b987409b071c546c0c5ef0d2535fe6d5910325d935f68bd92c70ac61de26bdc89f12c234cc31d4c0f843208440f94b17a59a303c58b8b2e981f0e3c1ba8c0e93b34bf44ec4d79974220026bbc7590eaa1d746384ccf999e01823afc0eb0ebd35d627d8df100c10dae39b836a8eeb1cd43ba499987c626626b9c1ed03ce017a323c0190c8d333e07b8628899f462428384cf1ac132fe65f84a3199d35be1708d6b953212f45d44d5d8cd64a726aac6f528b915ee23f85850af642021efc73f07bd34566aa8d151ab935861d7917a9ab742c46ad4ac7958e41f26aecf8f1f31356e835849f210135567db8fa91f2535068609079094642b2688cd8b1c8a127c7264bc9979e146c5e44ac7958e12a46884ac7958e41da69bc5190a462f6a68dc23f1a3534ce6db813d06c60d843348d8e9a6307242874d2d887e0eda695c0c91751347e0fc81c50b55346e0fd91692675345e6db927a9a2b12a424e8faa9a270e6ca0847498e7a1d143a488fe931f263c1744d11893e419a687c56b0a8d34368f18d869a1316ac8be4d0585c22a5c1a58ba69a032d345b88349150533f6895802a99f33d3c8d68f3b09463ca220fcd312136417c1fb9080880f17c41ae8407083d19c6338851499e732a48be4bf799f233cc1a3833917ed05b601d805b02d923969ac8c40894b12944724cf999e62f9c19e8c2e894b12949d88eca99ef43ac7984cf5949e28941a38a3c99e70b845d48341171d33c605988b499df159438e46af8d5e47ea5c6c55522f9231e4638b8c8c2b02cc30a4b8d85c22e341a08ba499d7006c67a4ca9819a031c2aa4ad9834223161d9925e86fb0df46548a6c86fb0e14462420395b22aec1a38a98803f007c101837c91c338ec470902e91b313a446c84dc99d322f416582990e4d30ee0f98960939b1a8c61d47318e62273455b833b17c5339e0fb844f03e50f761ee83e309d122de45b8a3c99c7020411d91831a4532a61c38a7c930f1a8c65449839306261a66ed42b08b5336611d923499ab363427449d199aa4c244e882e091c30fd481c48df91c23c4c46f8f1c92df34cc4b783d893d3293c1a589e899ab4d2c60e401fa066007c71b4cd18c9a09f2665cac5069231021e2c37b070e2ffa089c3c502262172663c23b04622772641d0310f163e124bbcc8312ed33167ba82f51f313306660830b05ea3822660ce3505e2385a37cd00d1efe0bfc81b40bd817a170c37c4cbba326053c8b345ad8b9616b265bc13505d12ee602882d486232ee4188476d848e1db41d54cb584ae2fca655c213044206d2654c73d0d422552653c211233132963b193bc994716940024c0d981a0db460e4ca19f663eb424f8fa6993f035c8c1450b8a16017a64ec2290a8d1f5e35783348b5b36341f387d70b5a0cd264bd2910bb1323e3138c8e98771a941f6497998760a8c4bc4c3b98763ec264ad0b91a2a398a648ce1107ee3e6a647c0f1058511e623c84209917083c8ba4c878d5e0cc2642d11305211f0674c87c11ee1320e14e82a31ebd320631a813c98db17b42f880c29007472c2a7812f025a200c92f497792ee3e1a4b6cc6d12da3e1a63fce8718fb0a6c7af4c7b80a24f6a636c2a3283d315e4338bf0988b50943484355950a0d52621c2b925d530ee14e8f6897e71b3436380db06861eba5f8c5fb0c5d2f463098800978b04e41b34bb986060c1c7d943119f060c448284989826a0baa124c2490ed60eaa3b9c7090ee51ce61b18365050a1ce2092c5250a462622091c123024a40825dbcf251e6e127479f4bb185423b9a542c56915091dc60098c188e9f1d3c153877092fb3a0c4be4ba18c2618445764a73826a15b2487c7150e22243a4e4c21714e5240e75684ea830b061426c840909b904d609a89c887bf0f7c2b249018012059231dc9010c7612b44814b6d8b1e13ec388860896bf03245d244398e261bd421c845a938719b4676450b8a16270a5a0c63521b52c9e9a28663131f04e409a898f05cd2a063b186d68bfb34ac2fe8a8095932b245da8145164d2cf6342853293771d9c4dd45efa4c60d0a2f5c5eb0bdd2cee1a5925a966300b406d4b2987220e145d94b138d16036a01fc047007d2c3e39b84708bfb34ac2fe84ab21812c263b188b895f31d8c38f490f8742243a56acedb03b63cfa566c35b265e0bb24cec041133900fe01f80431ced2b1e24e90aa92831d8c4a04aa78c264daa542c55b0c112a0684084ad20f129ce10781f2801b181c00645058a3a1412082c41b0209009e1088026821f02ac0874645805a19121dec23f0779268e1bf89a292230afc488485b8c6e216a347c6270d1d14a63ab852894bb060c8fe461d8ece1872076c17d01d9295e04c809304c700b401840f784be03da127c24f04c5043e010810e946f08fc9e94a31861e0c4478e4a0ba0e241dc2568f2492ab00b44aa49db8eb21d5462043338666486c2ae49d9a6522c8a481c4a1120641ba336c66d1b1e436a4ebc32f066a09643574619a43618624eac349185d274e1a3834515b127461a28acc918f231c19c9306939b1cc419c8345154d272e34286d8939304e402f49c7805a16da377cae70dde2bfa4aac56f12a90a4e05b8292920342bc48091af0c7527160c284c500e9270e0aa84f691ab1d5446a853e82371a94a21410b8236) (ReplayFast.packedGroup 6 0x1ec02f897d09ce112416382cd05a222641f582cb13860f544638be516bd270e4e191248a23144421e8514885309140d6817d26f6254c8c793c9058e0b444be802d194a16242e386cb0da613ec4578477089a10a2652c27d117724c465282f68ee322ec3b84d838d220b442c784771b0535b605b835b1ada26226fec74909b932de09a8cb69bf747ec39a83aa97f30d6c6c449a792b6269a58dc37f07162c6a5c8c339068e2fe23e3c7c7172137e6a1b83e69bef37544094def935e176446385e91baa408c69a4ded87aa1a5a6f4c8c716bd32de65b92630ce1378e1b78cfb07ea1d2a165c72705960a5c4834ddd803e1c9c185841e87d701cc2d8847d08ee0faa6e5cdab0586323c9934dc78e7a1ccc5b641ed83da26926e2c7270542241a48fc91f04f936864b5836f07ee1d2a1eac5630ab617541ea4d9f9b5609f25a3c387070a2d1a648c57b1922367c7d74c9199220bfc71883f72039367e17f9024930b0a9c74a496ba73225ac4c293989b371d0c38e499980be04d44cc4793847a1e4a3b9d1f10ee6436a594c7550a85269e59489a6920b241477948f3898a18ea3c9c23b11e519c633887929a1f13ec6874d6b815603ca554caa91571356e250902c999f13ec6674d41a06e0bfc8064d379dc23acc17f8e909a3703dc1394d1786762fb223cc47919a131be6d082e0857f0afc461483b9ab63502321c64310752f264dd8be5202a0e7c10a4acd8ba61b6a4e2cd37179126ce189933b20291eee4d987ba91431d4c45049bba52e0c4a4ccc0b71599264606391ec8c47188c4cc4959873a26ea488c21912211a3e078868e923b103c63d481184b2204248bc017138923d64ac88f490ef00b443b48f1923a16b244ec737113922ae12a88aa844f162c113482b873a23c23eac4510fa904960928ddc8fab11242268c6f02d2091c8ba8a8507561ccc04f84e107e211cc20c843f1b7a091c8ba8a85277a0b1413e87d517ca09cc17080211aca26423eac24722ea2a141d58735073a50c49028d1b122e00646b28d6b1b8e345c33d882b0fa9345e4d8838b1bb920ae181882a98df11340b4809f07e2100420c8c6e98ff2c041c28ba898df31fc6cd82d30eea337c01680ed18de0b4c13e9015056a221468b89b11cba0dfc7474c7f98fe366e169827d056a35ae4c882e098ff2a146e28be498df462c86b83bc9683310c6e74b3fa45e187440943518b120d423d4cc6f168e146c59f4429a5fe35aa0b4c45108e611340b485f718fe0b142ec9291245e006430e924708522d043d44c7f88a211cc0b485f718fe367c9a081630626366a6cfc45108e611340b485f703f6191c07c916904560c446cdcd9f135d31fe22881690bb1301e201807488530c4c214901497cb0c4c34b901493670d2c5f24991980e1e2c63f8990936326c44d94d6b86d6487263fc2a111d5301e4158c7e962b18e40fc43df85a60f6e13582c282d311241ef816902c507b61c589a306e62c520b4c45107be07b4298942521ae1dd460383db09d6191c07c8169251e04f49104c8388364e02603c1ed0a62509460383f107b6320a603c1ed07be14c486b8775202a04c41698ce5252e31f4142841914ae359413e4b41872237a216bc37f06e60e3460341ed87be058c228844d21ae07b454283df07e2106c2008419087e09f427586471aca2d0464183b105ae1cd46cd4c8385c22e4c6b58c83132212a43ea4b4189d62d0489241ed87be07b40b14dc78716371a637c5270a3a31ba6e3cb43141e273c5794bc58bce1e6a0f6c3df202a2a1434b931d03da4cec0988bc50ede13ac41986b1129e37125e2c2c5133e4a5492343db8836372a0f6c13102c613ac0b281e703da14b46dd818b00be0f6c6d743df88920f7a3d4cb0715fe331c99b43e185d22f1417343df9bc6113427582c506260b8401683e10bee00b46e3840108320de41c88de90c0e18741ef8dd304be1ea21f0c1fb284a0334320824307622a140fb87350386072431c849907c10f7e1ce860106d61d9c1ef4deba66e2d426f4cb5b17be273c5194dc7960e371c5734de389d611341698dbb17260c4c17088df1ad5367e1708d9f266e34125a0cb4109d531f60988c7c9bb7433c81b4c7d8d2e3574172492d854231f2415c82b053624b47b64dd78eee0b4a6eac5e9244648ba6e7c40700c137360648c2e9b9710646e24dc78c26331c40047898f1208148eb4cc7846e331a09cc2e905ce04e48b54dc584fa370e13382d2934b268c4d28b969b834cec34b817f097536ee1338d8c9b4f369c1704313862628c61818307060a3bf2189ca311f120c4c7784903812e024401847498e6a1d221edc4eb07b6240a6dac23b144536ce20184709b6308ec8764d119a224532033c06704e536b613b8d8c9b5309bc19a4da79a020d2c53f4da195f60d2c5344d9f975e0d2c54f4d89826a0b924ecc9d905c12a1e3088613150d320664090da946f3cfc85b84a721491e8e51b90d100e915ee8488e648a1704cc3d144c98036362223fc57b08fe3e642bb8f94898f1324263850a8ce30e7c17241cd839a19c26cec41303e5366e8c484dc9b270fcc717465b8cb649a2036c06d01e50f5e388871507ad347e39691d4968333b45a089028f532e243d48a90946f00b468f8a3687bf0f7c47f4d918eb21afa48bc89905aa245c0b344cf875e133a149c1f922d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ab40b29275265532fe04785aa995b067c1de4c9d9e2e3d147a086db262918de3b2858b0e2217fc31b8875193932ae0de91a6992f2624175802901e52c4e12f807b04aa2c4a0c6c2db03192ee640a91e096bf211c10391de8d7b035c30986bc9663097c6c64ad599ee13524cecc970e9d0cc690d83310cc6151a14cce731cfa0a64738403f807e26724e5c7630fd618044e547c38d4a1f0a2b8c58b0ae1271e86e904a93731cdc4dc4997890211c44a4c6e91b3d057e02780530196057a48fd2ff1b01247687580fe9127162444993ee9167023c3d045b784ae15542db48af82ba056c12b80310c7233c22dbc291051e0eec25d458387823b2a269c75f09010c067f785211ed10b7618082dc88ff14c40fd40f380c603ca214c8b305422322208d16708b50fb6278922109d50fae13f897c87cf14c400343a1968250e2190c28f051617c465642458be20a3a112d0d722d210b2110ce7b15a907363978d38817b155c2ad8914815308dc11e8a92813b272421689c903ad026e02984f080ab1d2c4b5832106dd014e1f380530136015411082d119560274072405380a6032c0298055043609140fc844d07ce01541d0839f013626ec05e9197048a014c10d81f9195601ec12f8c83088e342c28b85b50152056c3a1873b07460e74168871d08ee14b424a90df12ba32fc153936f129102f604d805500a6086c655807b04be320c11280a902b6057416881cd017a25f21f3c09b1ac60152072c6d1278902f6a1083930b4a02f2054c0550442265a02ac05301960152046c5ab036101561f38055015209dc8cb802d08fa014c046815d048a026c58a90d701ca11dca0743e7811a04340298d73034211343a740a988fa023402a891d021a014c1668277048a026c16382d126b637048d080a900a60b44a0d802d02b605741228b1521ae0a4c0108567072625f2054cd7303ce06040d08ca31bde1d3a046c09b0151015604d8119011a014c054847d00aa43543d082c7123d0236054805308fa0154a02855b02ba056c2af85b71b8215642238355125e068445a84bb038a072480a8007138a0a444d8405588fa091402a83e707d602340da913907da134c688842887d7014c054815d02b60f9c08688b5038a22ba1f3c05507ce1e8402990d5048a0b1c13e82f70aae158c21485af1a290f9e02980a902ba056c0d089c700aa11f4163810d116a09f40e492d507ce1a446c184e724aa13721f3c05303920b4436486cf08ee17bc1f3845b0bd651421f3c00d0b51015602a926b058e0f9c976827c87cf02a416682c700aa49ac23e82d1011a1b6c6f68d35118e4f845af405580a602a4122847d08ee04340d0805509761b9c27182c7059a10b44dd83eb1bd1015602980a902ba056c0d089c708fa091427388a5021a22d40e281c9284e2be4208802d00a6342425d8477031e03d402a8df907ce116a02ac0550b7e11fc4dd858321bd271e4e38d7281531e44029c0a900a6330a054c11d02322ee423b80a9005a162c02982c70e9e360c2d4885b0b8e1b1c59840a980a60b3412282c7036a05fc3d081b3194e0b5400c80a9202a35949488361134902a66c486970cd615a40544d65a87225f248fc245123e50125dcc053048a06d40bf87a10366329c5dc898b04fa0b1c16682f70aae158c2d78d1504fa4bb42108d35118e26ba68ac6db28861a52688d44323a531362b583ec8d8746743614aa18c262a82029c09b00a52a86118937492a73ab489240538232014a2c1cd11010634520dbc583036d22be13e825500e600c21aac59328090b0657e83851749014e160841906aa095c08680530bd234bc23b88af06be0732457c3550582014c2f484771a5e106412b824526f60d7e2c482d1058e171c42d88ae80a704341aa82c10832014c0e68245058e0d7c1cf828b0f67006488a435f834222d421680b706be310c24741cd85a2506c163828d051e0e7c05b88b480a70b0420c8355048a4dec36886cb0da60b3423b8245035a05f49bd818102f6254c0868aa1088e10f40298257048a0b4416385cd0b8e1ecc0e68533270a036a550c007134d22ee81880851e310b061aa827d264a0b1c086824505a211f41608d65004202dc36f882305ee139c2b193bd001a22ea160c2d104fa11dc160847d264a09145508c4d025625cc1af86f70dbe474c17b4c4da64a4dec0d088b5085a0d6c1af922918ed2a8613e9325048a31346ff88a511522a8429981a1116a074c2164dffa64a4dec27381a1116a10b41ad865306be31dc44c9300989b4c94a15845b17724dec4528aa1a79206b48c792e915420d92604c25f00f64f248c782f696db0dbc67d83f912d5239e6c68ea109cd1ece473926312451c06604837b18990d5623e83548853155c3d9435588520b1c16682d112fa00b41aa8700817b10fc05e43558b1e0d5444c87150e222db4368827d01ee1b2412f868500f613ea5b6c4e725161a4c89283d48e030b44122918f12a64dec36786c916da0d9c0f643eb84fa0fac16545118e021442356c6f51b7910a623e82cd12fa1ab421485c70b1211344d38ca5805a159457c43e785a24ef423b83e688531ab413e8429058e0b3444c89310ec6269a356c97d08520b3416884e7194a09dc9f7935b1b1a1ab42d293bd273a10fc22681332312476c0e982ed202a2692652c42903420434122827d04be) (ReplayFast.packedGroup 6 0x16b441047738c2a0a3a362cb5f2541153e016823f16290a4e02890ee84531d5c3a98c54818b047416382930d8a17a41478029004248bc062829304ae375417490cb0ac609f44e5847d26b503166a284b304ae35143038d37042e083c062844d03f208a46a286071a6e1134224818b0526014c16385e9051e48bc6ea87730a9e1bdc563831315f235ba69bc5e904ae0b1c147922f1baa00840148d370fad351614986c58d8a204a149c2c7052534c6400943c852734c41498d39859a269a69bd0cb0a8e09bc1744d31889a34c491782290dee2be2698c47d013534663a4862109dd0a4e16382410bd24a54226829290eb34bc43a866305723752114c58f0bd2095c68c90231a5e1c4438a82290a8e198c1638dd49a330b1c2c788131a324a2c6fb4d1984ae1d8c2f487110d0a03dc08e827c99ff21cc14d8cfe8f170c0c3c54d119d2a0a6c7b64d0b8c0e159447f4d098bc618a244fc1fb113d34063ac8761183933de96984d499e3456483f85f499df3bf467782a31ea1028e2b280a299df114473f82a11df932fe21e8776865f36ac64793cd1b95094e129931e830f061c19749318ed224c2251c4a31bb6414a251ccbf208e128c8184cbfa19e127c8164c0983e2001a4a7c6750c6d240e92a89b901b5217639a873d0e8a2652230c11921e2217423d846090bb01ec12f804f198609f40d481110992059231bc2e1172a0d045d945d58a8e09bc35743d78b1e18dc1eb40fd8b124ef407e85d48e1b08fc01688bf254e240c8aa436185ae34641bd8387172d00fe13d81b2805f08fc017803f0362223c144c02d195100be1cf81c705120994017823f007e056c0ae827901564342144c289007e43541b04289847e0e7c0e3803f02b6057413c802f015e0a249514279805a054c2ed402f82b600fc0e3802d241209e401783610ba207c40ae815b038e0e7c11f802d07760a146ce85da8ba3014c1694361838e31f41b0427982ba056c01f81c7073e08fc029802d1d42435436f865507761d7c461827922b24a72017c769005e0d9429bd0d90e1900be017915889770b4c094c2b504f903f636986cb129d00fe0e3839f005a00fc65f823f038e339a01fc4e5038e0e7c11f8053007e06a40d0815b02ba22d41dd848119a212042e88769038e0e7c32a82bf126214dc44180fd12f900fe272805309021da40e3839f047e12ec2268447089e14c401f885919a204a41648c088253474c8db403f8dd6071c11f84e500a61204271839f221604a416488c30ba218ac677896b0e9633ec2cd803f10b933be4b5874b07e633ea25dc4e500a612040e3823f005a07d40638ca909761bac16480f2997f056c0ae8300995b0ae47524c9d9c860bfc7154941a0fe25024d0c73f13424562644c67911492c3e4cd880295b3084410f81b093ab00a400c82850d05274e20085ca86b316441ac49b59efa26d41508eb4936b3df415189b49337069c4cd49b780a6056c67549b588a240a24cdc05315b102e605c893e932f23fc626499580c204ac91481fc93231004278434b9b4e34041a383451515080e101834b13a627521a5c2e106962ea247bc0071ae6434c6cd4805805a1d8c2e385cd19dd1d3630993828ae71a2433c45678e6a23da2afcb971b6a2eb41a78baa8a9708640e18566879713ac1e545138dee1c8227bc2e1185e052456144d784d616ca249c26905a510a611082d284bb1c6c12e82ba86031d7c45a428b85220a2c2b085ed0746036a15dc8a50e35097637986f10cf1088615d827c80cf161418592d704b9009e2a588050d8a11342c7858900ce11442c882c5004e0c041888163044210a2180cc9b1339048e26d84d70e6a1cf428984f6804f0b1432486c5191216242ab8247004e09f488b8492804f091c16286490d8a3224402858f0b121b6c228855b04ea02540478997004e37ec4c84027848e37ec32488050d8a10fc3038481089a163c2c4806708a216442af81232522155401889750362009c0988ac7136a26541808837024a030469b4123831e156c2b9802901c60ba4238874524d21d3438081670796511417e8c9d024635124cbc2470902157c2ab92df08de208c4ba80b70bb10c061e594450602148414b8ec493232f9417048058c0e1924362858f0b121b6c2ad859100ce113421f880502d2027c89d81b312c218d48c48ac7113d201623985910b12264404f880508412646324858f0b121b6c362816891e30cac1394701a2e62b1a362c2cd0a9510a62148afc8a97019c30389a680cf16442c7858900ce014c2a5847708fa1b6c08e827d0b9634d44e883ca8a970b3403344938f420bda033c649132e1144226843f00ce0b149238559051a090c1ce855f092611cc4c886c50992152c0fd8219009602841d88069161d1b1665f80568927090c2408093136d03be11d90e280cf19244cb942508a21134923843f04860e742c785890b2215642ab827d058a21a40778481084223c403340ef8ab611cc4c88cad059603bc24981c90a2634c40fa87330e7e3582249c493158e1c02077c55f0aae2084139801701de266c3624cad9b5635fc86d84be932f19242c4858f0b2210fc16986db195a09f415e82690576099c67b855f19e2265a67bc27d04ce09a436d855f0aae457c678c687265532b632482d3089a114413a81fb0abe33c40478cac99e3012c2c785890db6)) (q (ReplayFast.packedGroup 6 0x2d4e017836095df00b400b802102fa33343f940eb805a05740cf881e811b08fc016821f00c603ac0464a89805a0254047881e943300b42378069103d21be2aa805e8feb28044378a228b3b2d8c544859d170236245b5459d9b362dac5558a1916c62a242ce8b7503364f9c5c7419b810208cc42288470f4a1e640cd82070ba916765bf8d9b16d61dac5b18a8916fa369c5778b53028a174c3fa859d16f5369e5bf8d9b284e2daa5bec75d08f62df26cec04912992d8e5bf8b6324122daa5b1cb7f06da0e14577802f16c5360e225842096ff2dfc5c08aab05a52e065a9838d17020e2ca128aee971f0b3c5be4b7f859e2dfc5b580c9068e2d4a555c2c71b052a665c78aab06722a625c7c345067e2e3a6c1cd831b370dfc5a94d89868a2d4a6c2c5fb23a9360e16682c716d5360601683d68b6749542d98cac9aff3254152930c9aeb0af41694d7385e20c2c4da4d0b85320a7c1528eec999318941694a379c0a33246f946258c4a0f6a250c2751a15127e2508a3719de127c79b4d0ba3f6028203dc07b1a1532b603d8cac9adb01ec6bf485d80f62172480c07b120109e603d8278927f01ec49f494180f6250207ec07b01f9240e03d8902814701ec05143d780f60f5a587c07b161d02e603d80b88c2b01ec30a499580f626524cbc07b132d042e03d810a824701ec0914c9780f6325a112c07b0449027603d809c912701ec44943a180f60e82626c07b1899247e03d891e999f01ec66748af80f622ba1afc07b06bd2fe603d8bf89a5f01ec6b64cb780f632da4c5c07b1315349e03d8d889a1f01ec687499980f626625a0c07b168133fe03d8dce898f01ec2634cdd80f63612267c07b099d333603d8d72998701ec6ba48a380f6228a46cc07b11b1101e03d8406922f01ec48b492380f6248a4c4c07b1311328e03d8ca2996b01ec65a4c6d80f631b209ac07b026924ce03d8932995f01ec6e345eb80f617aa2f7c07b0bdd23fe03d88fe913701ec44d497580f625d2002c07b000922d603d88b490b301ec42c489780f6225a41fc07b107d195603d86548b5301ec2d4422780f6089a006c07b001915ae03d856a8a8b01ec2a2419980f60662095c07b025514e603d85388a6b01ec29a44fb80f613ea247c07b091d10b603d842c882701ec20943e980f60fa21d9c07b07650d0e03d834285f701ec17d42f780f60bda16ac07b05a9208e03d882284cb01ec132421d80f6087210ac07b0429055603d815482a701ec0a940db80f6036a061c07b0185002603d800880c301ec030405f80f6017a649c2b71b5d23a603d88e8987710bc3bb45078a0e116a608cc3b0252357c443411580f609cc17b811501bd0f161e28c1106da309a632c0d919ed2ede5db941d032a45da61dc07b04ae1a4463686cd0cf20d0c15c8886824b049428e85250a4e31925ecc05d078112a625584a8875f01ec93183ae963734ec66e441187b21042589c44b1b4117561198bd88ba3174454041398272468a2e8c07b0d161d8c029802d2886139427185d10baa018406d86f70de601fc90482d3065e0a444a890e1127e09f22eacb1b28851746a2184e500a600b42ea8b13241209ac2e84b1b89ca014c01685d58bbe1202090d209163601ec64986a718762a0434591b10cc600b409085d49927324c90483609927482401789a6987709dc7504c07847e4ee258dcea100a6370a180c07b02b605740f3830095530ae46fb41cda6ea16ec0e6481f80f608fc40f400382fe000a4dfc23f0c8921ce03d85890d9a1b1c2e384fb0d0a24ca3b9c07b137d12a62548cee85832c6c160474388ee32ba39dc73b05420a9c7de473b9d320a8c775471b981e402c14d8eea8da301ec3b9441d86060bbc1828eee879f023c0d6438995460e245344395872a0e6c5b543a38b7a377a1cfc63f1be1084ea228f82814f023c04a81ce81371074603407b84260e8c1cf8873014e026c03d825f04fa0f3c2ac828d009a4d4c4be42138896029a04dc21319861b4404d4213814e324c61d8aa90e861cec224871b042530ee22380a6955321cc63d80a68f771eec5548ad090e7029c2068cc28d3b1a746c8421b8352086a437c375147115e6047809500610e762bc929284374c4498c40a7814e34bc1ce821a88c32e4c02987da873b0a8467f40a7814e0a9c1508d26814f21cc05384610546333210dcd8110dd084e1cf821304360e7461d409b8832026c8784d8188c2029a6bfc58f0c8615bc0954d6f9ade0a8c14a8f069adf3bec14e8eec83c335bc9ca41db83b639f40f08f48999307747344c0f853a0a9c75741db83be076c77144ad88b611d497d41f3848607ca250ca37095a128485548db9416236c25590b680b7016c1fc8cc8813b303c04e4d6f8546441a6b2c2372705358e6f382a71c2935860dc916a995b151c2b284fb0e4114be094828e876b14bc09e402580420092129c3b504a532ae2f68cac933711844cd451f8a3e32aa203c733080d04162308104821f1184087417388c205ca15fc06b057d35162f491b8818b0b440624d37809e033c31ec1eb08c218f25f9c23d2682014c6d848d99a9223623d1c23f0f4529ce1d18a72822715d408949178b162fca21cc7110871009601289168d831d5436048c588c22312203c73f080d200e23088028e7300b439c4cb58b1632d2487c58f121d2c5634293e49397) (q (ReplayFast.packedGroup 6 0x3654a1e410982be045c0848008815302a408c82d108ee32ac2ec40a982320b342d082d10c1616d40298477195609dc05482c71a12259466a8b7c822b11dc1af40a9859a014c168849104ee4d040548313202a191c6218cd518f904165df85fb177503ce48e8f30802f005c16784750c9a045408280f3134e00b40638ca9114d03ce22582c9089e11d423d864d022a18fc079810505a2326c940821d22b217d2079c7690c920b4405783cb059203cc58d816110ee071c16d8023268a50e208ac115002f005c66841158c92112c326844f08ea110423d8595059218fc3b482d10dae1b6c353898701562c6c1e580f310ee071c0118671287101be0358d6a802f1934327847b05a200b413a806f0db616c447d80170042037c1d98b8c80df112c16782750c920b24326840b08f60b4401681051822045469a898d107e005c010806f00d6037c69b8b8d0e6225da08ac64d020a09d416482d1005a1b2426389030766463c67991d30229240e326847b0d92131c08282c905a2087406f91d304e5131e167863f059211ec23a840b0c9e0b4435c81211ad613a410e8ced0496131a453c2d1059203cc544421d8c9e18fc32680c7019a00b427884e911f6087420587c3020a05841678d3306c1102e23d84750b960b44668840b1b12442c2718d97289e3342417cdf30546379a3adc06308e11b7e64d88db24ee018c69b469380724e32293c23f26f501f603e85270a3a2982325c9a70beb4a741b0432d865a017a2f5c26907790ece0d081a7076600b44cd8d3700d616aa2c0c06b133115be11d8c9f1e6115964b68977079702bc94043378d161a242c0890885cf04f43ad42858d1e459c3bb4185991e1d0a0c1ca7b14da0d1c53441658ba62f7205ec1070cc60cdc05e90db05d60b9c0b285310ab200a40c1829124aa0fb44bc41658cc602f417581c325ee08fc29881f682171bdc29889c0817b071c37b8883066e164c2c58559020e198c12c94250ade059405e82750bd60a142b282e9110a2e4c00d84c90796042c0c245658aae29746c68a5722e613ac2b2934713a2080c46582a3224d17ae441888708fd02f6a12812904fa0b4c05e8765065614be31f806082cb04c40b28647009614ba2b7c23f23721b7c593454f81ae33da19bc1072515026e38c87150e22163c09680610a8a11440fd809b0cc64bdc138924722da0b4a04dc107025a026c38c845103f6435c2b785eb0a9e0cda2f5c02d0b1e1c4438a87190cc213c48bd8d0f27f632b22a7c1070e221c5409682c700c2151423b891e866f1c4438a812d0a8a0cdc2a7456f8e221c5409680610a8a163c23e854f04e2198433183368a9f0ec416943378e221c5409680610b1e1514554928f0e32114486890d70136041c15e8337058a2e4c22483ed138e437a04dc4510e221c5409680610a8a144c31382bd0e3200b486890d703f6236402991dd0122026c13e451380a6169a1efcb4f144a273c5dd412d8cba163c34981078d16041c388802d025a17fc3108544825b1d8c0838711025a00b4135c7eb00c104b6083802d0e221c64344868b0ec609c42ef85a704e2014c12080cb08fe20bc86b826b2622072423e812d13390f6e016856e87b3005c010802304f24c42138c2a904b61602135c0190c95066615c929a820f1d8c08385310a25041e083847f020e00b4344868b0ec6042c0cc805302ba09ac38980610b0215bc2d3426b805a240c2a7808f0b8e09c413e41998216041ca128763005a1a2c323828b0a6226e4390890321a206641aa847d08f60f7a0ccc43907b61d0a085c53124a9041e016868b0ec606640f892550e42240c37981e50d121a2c083857304ea041468a89a10ba2042a083c1eb009e15cc082827d0ba209ac48081070b4d06660cc8119284a00b43458277020a0b4c135895483330f64a12802d114e0464344868b0ec609f4363819905a615cc2c086f30bd617d2453c3d9022200b4345896f0a6226e445382c30b4e15cc082496f805a25ba1ecc02d0d160f644b7c56112ab14c44814641a31619045ba494f8a2625ba2dbc23f0c2a16da498c811066507d611f81f50fa608644a7425d8ec6097246dc06524ed23660ae881e9127180430285a5112520ce0b484f0875f05fc40f412d80a60b4446c83af2311042e988804b10660284096810a9037282c46d84a91e7d16c616489308acb295c96f410590361c4c168802d0d1615948ac86890ade16c4082841b01564a0432088a7151209d46c4807e8b631a2c016881b0aca3344137868b0ed2192401686890ade206c389844b0dee1cf44b7856519a216c44aa94250dea11ec06680c712ee366c0f592d503ca19543e185ab28a5366e8c58ce90e612556324847b059e33a4160481b8d161a243b4802d0ade01843518649103611044aa481b8c921da4057844f0a26206a6b6c7111ad9151e2c583430a8d36262028069269d1f962c585a50fc902ae05580ad127d35c620d885909e115ae2c787150c0215ac2a34d2189c6058a601c89702ba1d7a5c7ccaf243a04ac98949978b1e1c543008711132d086e08e821a817302d405c4797810217543cb819697031b946014b7f8be2123a4c4c1d713112666037826d13312df602982d1270650f25bdcd211f312dd64538a8896d7071c0fb494f9512463a45fc94f17ed1c3645f81c50e192d8e15182951ae1) (ReplayFast.packedGroup 6 0x223a053c0a707aa223a0bdc4c3012a014c0bd880b08a225e20bdc76d00a61204261808f012a091c016854712ea10cc1d5873709f605ec2e1882b036105ee16282470c2a02dc0c080050ac205ec14645e38e9e172601085d88a8f1db402982c5048e087c56c80e3118a267227dc05304ca25d2261c0a7048e0eac39b876d00a600b465381b522760b140be83b70dd209944a6899c84cb099424043b7848e44ec39b8d9f194e06cc0298d3500a212042ed8265886611c2053c24707561ccc0f1802d162e0b140bd83b7036206d404a808f014e09941b28367016620421dbc24707561cdc399876d00a6085c10f836728560eda0bdc4c3048e0eac39987351b5647ec27d821702f60d94987800489f70b1412383ab0e6600b40d881b5014e4b7c13283670ac24392261c24707561ccc39a802d22ae060489c84db04ea029ca2b923087ab05740ad876d005a0f54047819f11b2038c01843d5858a091c1d58735098648240f186912132056c3b680530f420f643b283d5136a0bbc1ef43d587aa0ba21ebc9371fe90cc6303802d0e2a11cc21f833107ae1164238821107550f5e22886890cba198443a939d0bb10cc621f8dd682d30cc41eb81e30ece00b416285d30b92216c0b486010a8d0cc61eb85890b6a45d4108820f03c650943b3802d04ee174c2e481690cde13ec3a285e30b7a0cc4330866302c64d7427587650cfe278c6a193e305c113ee6d985e70a8d0f5e8ba8211005a113427d887307ad13ee016836b112634b2006c3430019131e38884c68987445c13a91fa81f313ec8dc861501f20ae4261805e85d700a44ea82ea8fa750f41638d310c22184c5d0838516d105360a68ac88f6313c43b2477582c6121c24843e98e6a1cf43a2929d07d11d963fe84511d723e0c14b80211fcd021645d80851ab51ce661d8480808b32747054043808e363a01bc045008600da38fc56126bd1b2e11d8bdf17762d5c54f8b2901ae43ac2ea45a38e3e1ce46a987390da61b2c3268449081e112c2c683ab04ee0834107897d0b46444c1d047398892112c4be858d081e00b415c848f0c0617c4642471f858e103c054848f0892112c2c69101003209144be47178fa645f214ccd0b05323bec14b8f068daf12e45ac46718c2a2d0209dc13b22810b961728d5d05d1196e6bb85428c5b32bc38a83430ad5182604f87a08c0b0b4c13b81be8c071bec24745ff99d6202c34145018a0213e22fac0eb137d16c61ae82908a6b0fcca1a44918a6a39d477882a509223c6a29ac4510a69168632680e48a6b3c6c1518ef0898f1c540304491852e0084782445f84862daa1a8c63b06a2206a1f5c0410076011c6f3414d8922053453743518f62131401189230da6139a199c349184909663b089da84ab05c46e4411780562eb208ac33306a218040838607022a00b458494250ba61d8c3f586d904ee17dc30287930b6a171c06d860b19aa045a08ac3510c0e1804199810704aa0454584425586a218142fb8333284a095412c825b08be13d45e8943c86a314c4199825d820e00b412e4333a84a0d4429883eb019a031c06584c724aa509406680c70196131c016855d0a6218641998da904ee370c05e87651b321fda263c02d0c0a24946e1861887d70fac1a844039afe23e21f5c531284a04b486b81fb066a3394323899d09e211f423d8dc2825b4954096877487471c4c38b8060830f09b40c34351a84a2e4a171c62d0bfe180c2b18d6d1611072e2da811d003d06961f592488127083442b4027892e3634442402180424a4405b80c50c920b4c2f4828d01262a14304879b0b1e009c0d281cb18ee0eac45282471065072e3998364834b4a4405b8029018a0b4c6a289ad034a1dac1d487d51066208c27341a5818a095c1d5824710660ba41d182da81274a4405b80c50c920b4c2f4828d0ece131c8bc40218c9217a40628257056a16c40138609004209f42d085d306a221d40b485b1056a008413e80270b42100c12b85e90cb61abc6ac87a10c9218241a888750ba6114421f844d058a11246be8ac717ee26ba010c5b1004e10fc32485e90c120ad422682b9058a11246a280c504ae09ec4a080210dee275404981cb0d5e023c04a8975006206948ee87770e72265c171881b17ca2fdc69541cb812619242f485b1004e182416282b9089a10fc228844904ae03148ee877700d2265c93b881b062611fc63f4093856a0ae43248d45058a11342d88027087e17a4304825704f6250401089d5018a295c04f80990126072c52e81690dee3514062809b10ea45e41258a72804317a4013860908a2031412b80f912a200a4010809f02d232bc38a809b121e23fc125889a804303e401085e912a2031412b8c9b0a6a09948ee8777132e0c4c4d245b1856a113432485b1087e17a4304858f277a320c2d08129018a1144162844909021ddc03492e1280218ec44f45b1856a320c2d081290c0e168432482b91a8a10fc2f480c504ae47743bb8069132e2c2406285e904ae20cc6b880a712a1168615c80c50bd2095c8118893087e1ddc8ee44c78dee192406285e904ae131c16982b900c2113438f858f03f9131e37b84fd0756083c2f482570b1e198c00687d7058a4a440149344829b051c0a68a948923051c0a48afc8817401c77282971f6d018e0d4806300ca337210eccbf0901057e5bf8678822f)))) (q (q (ReplayFast.packedGroup 6 0x9e21decd0d12950a962fb82a50f810a7e7698ee91bea01742ba840d0b050a2e5148a5b068e290213cc6910e16303a134c1c500e6064c075802500ea04fc02988c70fb62fdc11d8259043a19d42918dd1104a210442383bf227e1e6421081a101ca1ea406b84d500a61f6c06b825f053e0aaa10ec63711ca0ce41a38bfa838b03ac10e407381d601d411f81c526fa01ca0e2c1c5016203ac13481a10ec909a611f8401036907160588401016203ac86a8bf707fa02c4075807508f203ac0588075047e1e841ec9161194e0094348815b0ede23a45638d4f089a152415393908163064c07584e721aa02c20c9c0eb00ea0fc40c9807384fa36ac0c0807283270fc407580250d2201d40c994050ab6071427390d50af61d9434b8c91117d07161f88193280a15642ab815d26a603ac03a827d047e060489c8187076609a417b81c5038e21d2134c18102b600b413689530b5649e42968436832703ac03a827d07e20094348823f0326007c20f8ddd09ce22fc1368dd319da22bc699407382b6057401680730b961d7c46c419387e244e439b40eb8352027c029802d011e13ec2d5819f077a08fc30a82d30c924802058c8c70ec900960ad815d047e014c016802500ee06a404f808f033e16ac07583bd0c2a02d4068875f11063e0405887650fb62fdc3d481930476040c3cc88471e6214f428c8c388163023c13a809f00a612848d086ab192d0096016802502fe087413680b111b1087603a827c8163014c0ad815d0776009486a80ed02b6057401688e709ce09b431c88af1806220c373402580ea02c410e827d09ce06840c392ed04d208640f381c9025a4e7496a8025000d09a697681a1047e00b445a865505ee16ac2ab85610ac602d46fe8f8123110876058807502b6057411f87a107b244e43b288c717ee252469a940526a6112c1aa85310ab6325447c9173054a3282058c07500a602c40d0827d01da061e01685ea81db11ec16940b188f608fc0da8ca70f420f649be807502ba014c01682d302521894654802d2402170c221889080eb056c0ae823f00a616d43268075013e174c07690d504ee1e8413c80b1284a354c3b287db0eb632cc9f3860b108e1a0c433862f0bee1d3a058c075047e027c07681b502b605743d082790b9e19340c3821d01622f14900421d82ba00b465485c2830f08fc3d0815b02ba09e405788130e9d03b620c807481cb00b407683bc80eb01d4326815b047e014c01680e50902300c1808ca3043a023416940e580ea0574326815b047e014c01680e51952134c02f40e581ca01d40ae93db0c9a056c11f8053005a061c22d84810ebe10cc43741878c9a00b42c480fd0f36204c2f385c32259039603a815d0c9a056c11f827704f6144c1dd88b510460f6428986e902ba014c10e802d0fee0a2a03ac64d02ba08fc01682170432079c31c8a89030e09dc0da807501ca22744498006830f086410b8a89038a057411f802d0bb606a40ae84d1038e07940d0815b06c2509c1c9871f0b6e25f2012c23f00a600b40ae8217151207142ed86390392071c497815b0cda04ec24a81870ac619a433284e3004a13141c9825f04d215142fb8d2d06d6257400f842b0fb61ea462e875a85af4a7416b43cf958e24bc24f400d8e2a00321d9c053076505f60be83ce89a3085c2a54137826e1342341c0190d0502f604d80bc808f011c34947a38432229a288c2190fd10a2e86b87a280f7180403d425784ae0a2a0c6c18d00c1074e0e98510916335cc6a0454b838a152a15dc7630575229e1068bf88fd3083469743e985ca0fa435c449d8fd23d1c794849d1e751fa69e384ab20091346268890d27bd0fae3f48d7307d63a6244fd1d11799226e15c82910de60182447c75512950a661b78965032a0a6243bc2c504e521d61488da0905f20bc1508d628d0700a4057868290b72cec57283471545215e1878490907f0c341858efa90670c4c3fed20905c11fde06387f3047e07944db8278855b184c15647d787a2105456947c79a7e2cec54f834715c11db68d086ab26751d6e3ad876c8f531ea45a4928d05c11ea65ae8b4d067a2dc23b6cbe9175e0cf461e475b97221f1a365c6cb145d1436287850d042e49e23a3ca7b068a2c8a39bcdab1a690fae17a8e84806b0fac46e8e0d006a3a22135c76304d5169e093861922b1067e0cf88da82cf059c0cf8a8885c700b417185a68cff09ec6ef465d8aae158c3518d148c33171c48b459b80a6058c1208900873b166c1ce45f58d921b3c49945f180c2456465a86d88b631a9c30c4555898600844b644c3925a3a7c14a8e8688d7163c5c7419b8336252a1eac5f10b610ede688829505423aaa10fc5510e8e16ec3d44031805a464405781e503d6204401888b1056e00220bdc1a90836012c0318416811b091c046809319ce05ea053c0a717623ee2053c2a3130902363b680530902091c1d587370986029c0da804b043e151c0bd808d0be9087e12380a7036a012c3b68053090200b42358433011e25d2053c76d00a61204016821f0aaa10cc053421f89860f540bd40a78302087c3b680530902091c1d5873708e2085c651819f0986029c01683b689871db40298481048e0eac39b802d0882130c654817a8987091c2618053036a043c2a384fb19d600c22a3c0690eb513ee06385aa898700646ce43d582ba) (ReplayFast.packedGroup 6 0x3d42408c2d0b6a09ec1de8b1f047e00940d9918f26f6138c651802f24ae0a142ce43bd87162ea21ddc64d183230b43ae83bb18e6030458f43bb831e193461685b50eba066c08a8c3117e221ac424888e87730d0c34a43b39602146458243af804a43da149c6a9004a0a4a0e7c1cf06cd0e560648b66843f087c1db43698bd21b421a7c06918990cd60f686f7134d0cbe1628b4e864b041c016853115f20c0637986f1191105f6012823f02fa1e4404a864485ef1d8c402891885c7041c32686490a620aea159c34909210a9609f80bf03f502ee05980bb08e10a7e1a48764851706ac30a857884f304441e5426984d2364c719426987ea0fe480f4265804a06ca12ac64d0b16095413285710d8e1b3449942658c9a3604016887284ab19342e993130e2a1dcc32685d308fa4c4c0b482d3013600b42de82b922a607b210ec44108e107e660f82c5139e2de2031c0632801023e01681a303560254047842d039e230c42c41f78c221d7493941f5a80206a43a041e98ed63fb20f3cd430ec902860508547090107462e5827c838b014c1668b92836b14b48f5419380ee03ca0c3c7cd13c6273c6a14167858a16720aec5870b39056e012823f03ed04ee28f872b04a903b608387630a621b543f58fd681d71a444da40e5804a038e11f864103d2339a058c02503e9015e012805680eb0a6c15383b8805300a4285406b9ae60fac3e082f50fbd009601282c502ba00b403587f700d6009403a823f011a027c30490d504fa07e49768447084101ae0d4807504fa02c4012823f07561cd40d0942500d61a44167805307664bb40718697219210b44be93bd0faa0bdc09d939c81c700941d981a1284a0b3c11f8569150a1b444be40b1847e00941d58735284a0b3c8fd86b9240a0ecc457899f26762a144be40738eda0cd2035d209004b056c012807500d602c411f805302ba41fc1dd816722721e841ec8129005a176c32e82c900e61fbc2108d83088e07e2039c32f04c901ae071823f00ea0094039865d005e1b6c97b91b100d6014c0768d5f005a0a3413e808f09f625f2071c23f00ea0094039865d005e1b6c97b91b100d6014c0768d5f005a09f4321809f011e067c2d580e311b102d63938303003d01ce0d081a900a601d401280ed00e600bc11f8121085a26ec13e85a9076625f2039c025005e01d4029807301ca02d427284e301d603b60838a8105c6159a075c15b02ba00b45e78bb317462d6c5df8bd50ec208f44c9834f178e2f6c3af81c9116902d6012802f00ea02d2072c025005e01d405880b58db6041c1b040b180ea06a40d0818704f901ce3828b53004901ae17b88b304e5009603981c503ce02c40d080e501da02d4012825f00a601ac5d48a231b6a2d3433a85231ba2035c46a88410dc21cb437186e5227e2eb45cb82b303922f82035c0c9047a1d6412f815b02ba014c016834101d608643af806b1186064c14586750a460dc446a92151441064e0c9859d077a2f020c9c23d0cea148c1b88dd111aa2104370872d227e4a744258b4a81d706840ae823f005a207c0eb826d06e22e22012c0b5004a03b43ac80730162068407281c504be056c0ae8053005a2ecc21b875f0192207c136821c816b0094076875900e602c40d080e5038a079c12f819301d6056c0ae823f00a600b4134937d016a0dfc6188a4b16e630dc33d87bf26b209b41d7875f077a309a05ac0ed0cee08fc0758053004a064c0e2825f03ce02c403981a101ca09a49be875907060a7c29181b514861a6c05a8a350fb60c943a840b580a6285c1cd815b02ba00b413683af0c7216ac457875f016a28fc30b81d10e1e21c442a41d18dc21b8c3728a4504f228e20dac23f01d6014c0128193038a097c0f380b100e6068407280ed04d24df41c1829f0a4619dc3ac869102b6057409f802d0476336446a88450e561b8441388790d7e12d41778483136a06d417283e9253a0ebc2d58b81016a074214fc0ed0eb201cc05881a101ca07140c980eb02b6057411f8053005a0a7c1ca859d185229045fb869b047609b41d786390b5622bc3af80b518423cc430b884110a21b0496786e11856300413cd0cd21960da2134d09904f209a41c18c1884f30dfc60f42698a460e0c51e8b6719b208ec42088d5227e1cb442540ed8326009417080ed183a0e0c62a41b5847e160445740ed80e602c40d080e500a603b2058c07301d601d40ae823f00a600b40da9139016210843fb843b08f612ec2e141e784d21d940e2827904d201cc0c980eb004a1a4411f81e701920a7e0298a41175230bc60c823b0cee4df465c8c2883cf068407283b30bee08fc029802d0cea148c82981e70602333432a88c30e3509e6134819301d6009411f805304f20a7c60f8c311766292c9be867b047632e461b429f84d2032213cc269004a03246204269838a097c039819301d60094348807502b60574029802d031e09a486a826704da0ecc1d7875f04f210cc12c82a5086e110c62a8307053d110e1a3867b053e307a152c27900a600b40ad815d04d2071413683af0ebe099c12f802504b20a9462d8a65077a2e1a152c053004a071412f826904ce03ac86a802d02b6057413683af0ebe09e412c8437086622bc1d986910cf60a9221bcbc714660ef45ad4433979e31ac1a38c3084f30714134826d01d6435445783b3004a)) (q (ReplayFast.packedGroup 6 0x30c0b193110c8e014440882c50642267422b8978818701f41898023058a030c22b844108aa001c21a84950c6a2712061c2c5059e1d3c2c88453167e176203ec247011a053c162809f004a329c415898b00322672011c07d059a0b3c01181632622191c1d882c50e6a030c498804f1339030e3238163018604cc4428b3506421762061c18727d501f63b2893b00fa233c518802305c2053c16682cf058a060c2da827702d2030a0c1c2a3042505a60138398829f3564046407d889a206a011c6db002b0b1412682492412174c007864d0b9a0a14189816905ee171c3b583ab042208341159427005a16d424080230ad200540a7807d051a221ca15860308b6182c28b8de10d9501f6016897d0882113c10e87250ef2182c03e8cb30aa1053e12682490ba6193400782850b9a1dac011856902d20eac1068df1029e0a340c14023849a09242e9864d09021734007828502d21dac1d58211005a19e422c843108e2008c0af818392fa113c0c140238ed61f8414c9173004609820b4c5d30ed60eac1088249050a003c126802d02d224cc54280fd0d4a0a648b9802304c2120214cc93b02cd0a16904942702c5098637f86d9002a2734218847084ab0ae467f424d8b46079e22584490e9d06fe2f981be83070d440b340c38f9a278c92b8d42810f021c57d8a69067e2bda043c03f14da0ce4535403f868a0cec586403998de060c1a48746801f079c207825507e209ec061864d0fca162c13b83e90eca09849a180391f223e6c7d8857f001e15f41e0400f9eb24a2c7bc800f05de0f2434f86d71f4d00e60f383f107d209ec12a840f0eca193406182770fca098401c9343050a1ef43c6808701ea00fc6a9827b07d2095412682619cc60a8c708424d87d209dc3b281e707e2103c1268f590f163f3a126c58b0186193413b87e507d24d0c154876503ce0fc412a840f251609843e290f30ff21edc1428f91049a3ec2142c3030072334c9c5907484c309846a883192039079e061864d278904be34685690cbe198c63b403f807e030c32682cd058a0fa43b2812f03ce278c4e787cc825f162c0618277005a4a2c9148c868187193414c812f050a030a14cc5c70d8e1b3401f83e9053217c43238c42853309541f48978818700b430c80c304ee09ec2e982550b16120422c81850cc2059c1ec844f05310f661f48bb708960a62142c02d18da19e4330857304f630441f485c70d9a1b1c2f882b90186174c12a803f05a6310c0b380190c8e4f6c2be941911dd04be06185c704f6174c12a8119015232d414c40c38b8e1b1c01f858b0b6a0a1416682c707b2030c9a0837d09a2234c5368abb02ca149409744d1870a0dfc53440c3807e174c14282cd0b6a0b1c1ec810709a22b14469837b15661bec05480c289a3041c11e83870e9a2a321eccac1070a29e4083838715c50a1601685c70ba61b1c01f858b090205941ec828515c61d0c1c8942714f10a162e984810d9a00fc14284d104560eac3c944d18b6a00fc1ec874d13bd0a162e98481050a0f662e386c70d9a0fa434786270be10a162c586c70b8e00b40b2803f1aa6273c5468391284e299a0b2c5df01b504be5438de0807f0fa401f84fb0c9a162c09781650b4a0fa4670827b0366009414291c511322522142c3e90b16059409785a519c209ec0d98ca700a600b43308b590cf244ec636860482cb0fa401f812f00a60a14326816507b247ba0b2c12f050a09dc016858b09a21abc86c816489a31c7c37980c282cb0a1413d864d07d21e840978053011a0592142c27b07d21e84097864d04ee15c475082850e7e095486c8365033225f2142c64d0ae21b341a187ae82cb45e424082850e8504be2e98691025e0b14326876702ca11cc2f7412f89a6174c26880250b1604bc945917903d913ee012848d936e4312097c4d1004a0fa43d0812f0919134e2e9869089a30fa46ac44c18d1209c406d44a192f2221c3a7449592f234ec3a744359f5a0a8c85a43e988321682042c085092100de01b8ef287b300b42b986190c3e12020ddc701158e04cc40d4159805a05640614167a84e06ec9048cc702de1d744a5924502cd0ace19d84908377509c503838b1451049e37f86d9024e09ac7eb416f87b20b142508c6903c62b5c26082b3092a2cdc1f48a59018208bc2ce81bb01ae48e41e587950f32312489f88470f2e10d40b7884b16622fd20ddc1e315ae317c0b88495166e0fa452c80c1045e167468981bb037a304c6308709280d13062508c690982078c56b44c1892a3952159c4a118d2319c24a8bcb0982078c15944c186fe30b2159cad702c624841594495892a31a4250c38d179512561928495284a30b224acc6701920d1c5e54479804a1c32221c531086f009432044358ec60fa452c823b005a1ca4305853f0a9a145c63086f500c209ac35186a10d4a2c5421a86ac886708ec6918b5f11a10eb61d6924887d7058c490849087d30b341eccc2d06fe2f2a1e5c5d3124d0eee012917c80232aac02983bb0c9a16d40088ad7098221ac1dec8490915004655583bb0c9a16d411a83bd1892184c008834517690ef61dd864d077a316411a8aab00a61d84064899311c636b462f43bd877608d455585b50e990eee32685b5185a0eec520805315562aec3098d648777193461685b504760eec239878518410eee1dd8abb0c9a) (q (ReplayFast.packedGroup 6 0x46e6c6818b004a301a08cc0250e2d043665e92f307f25182084c0250a4d03d6204806109960d3a065c2bd199d031627587648153246c517409b883a124418782f91ee5017e68f88d4807f2eb47ce8b96803b0fb426c4011823e043406280530136045423b847d007e0b3400882d1058e00740f6833501521d8c17b8689025613a402f8cb7027217b491140a9870a00e200ec0c500a6026c08a847708fa00fc1668011003a047419a837f0582032c59d8763015222a4007824c81970e1453440a98ec6046c00787e080ab13bc3b2403f818a0b34029803f15260154054838b14d902a629880cb03f50156029803f02120b341688ac108ee2ae4308847d156e1d740628011003a04740b1853122da352c22d916710d618cc2da8b6c807f0b3402982d1046e00fc5d7875d00aa2bec5d48163090e348c42187ad0a4a0b441668baf0eba007408e847d08ee2e945d3861121764cdc2da91ab11ae08148a14055818a0464029811500220074298916d0152116a01fc0c5007e14c4008803f018a097402a403f80aa03143b18011059a00fc28b80e7866a1c8201fc0e700aa00fc11b80c5059a00442a08841227e0cd41c5802d115224242ef8337163a076c25b8ae881cf0b341688da5018a01543b182cd00220b440838d0706e6301202ac2cd05a2015461e8d29108244fc06280e708ee0b341688c2322da30149bb82c716dd039e16682d11b49015601f8237018a0b340298db9108a1e9407383f100aa03d408a8349007211dc0a2819702e213c44e58c3481eb039c02a82370eba0b3402981cd09ee0672073c2cd00a611f423b89d1182e071411b93371b72016e420913f096d015623b83f1046e00fc166801d023a014c02a80c30b5a18449c185b509e234d202ac2371b72210440a82cd039a3094308938307ee48341638b70807f08dc06282cd0022007402982d1007e2abc073875d1b7221143ee847d08ee01543089337270617e407a831719ae36fc60e8b2300b6072c8b680cb12e20b1c4af40f597d607345f1405b80a603d41fc805b11e9039e61e831717d100fe062803f018a1d8c166801100a61dd412081071a0e04640868d270986494408387631a0e066400488f70c8e4c442b3818d113648f201fc2cd00a604541c5803e818b026c69c80c508ee0b34168842b01ce0b3402982d108fa032c0aa943d1582306ca2c8c231a460b1c4208b6f227e038430b899305622cc46194155859a004400e80530bf6055455c8611084e352c4354155846e0b3416381da81cf0b34008801d023a014c1688bb3187e2b1423e847701960cec2158c1f184e0b1c5f68d230c222dcc2d688411aca44fc2da924904fe259a062cd390136007408e82d1018a0cfc1a28235070e2f7c5ca847d08ee032c2d68bbf178e184499b8d65054e16d448340c580a60dfc1c38aa28153459c261409b802204644b64011823e0744166809b002216a445280c5021a0b44542847708fa014c36d84e900be263c1b183608137004408e936d0c02181c23b81d10ec6004408f810d0232031423e85f700a6250445c84e90136017c13084c28023074400884770c0200b41af4011889a003c16680c5003a014c00881631af50046168843f023e04340fe91f5002205545428498802311f4054843f050a039c0e881fd091e003c16683cf00210a1608c81d100a607ec23b93110c3507f62c482d12775074616682c703a211f402984f10eca17dc16887c704060d2c0fe8bd1046e08f45628ac3089a1c1a0fec1d108fa014c2788765003a045422681631035074623e805309e21d9400e811d05a21a442c793c50e221c54914802d096607f44e882c7198634d20e2c2c70729061e12f82ac810f4cdc1e2407d8a12141a00ec01d00a204342cd405580a60b443dd8c23184a073460b401d83ce112c224847708fa047402980f51bca021c1f484e9097200740e88054803b021c00e81e708fa014c27886cf245a00642c98c43077100760f3847d00a613c43678d49245a007400c859300fa112c3448e8304ae1bdc4ca827125d5021e223844b089207ec0038d3880bf16b40c589c300bd01f603e844b089211f4029808389e21d3a03ec07d050a111c225844908ee11f408e8053038a1b6c1668355030e41fc8ac81150ec6046c48482fb0e62020c04341c5851a071402983cd021a047c4808186851b0a14223843b08ee11f4029811509d209842d68dd30c6a254a130c053059a4d0416887d2838b11f4a028187838a061a0edcbd1266e2da20e2c44b088e07ea0c3c477030e0b34029934105a20b1c6bc8b45070e2c820c3c447089611240ed40839ace28dc13081dd1a8d01f616685b5050a112c224847708fa047402980f5038a503c007827700fa061c1e38597217a423c7318fb126863f742c290f50616020c3bf8cdb07fd01f60e2800f050a111c225844908fa047402993db18f613a400e88ad00fa07ec029837c838b163423e80a90b6a0a14223844b00a60b446d681c5287a171c352862f0eba21ac4248d2327b631ec00e80db03f60df2142c44b089225b2130d0bf07ee4252126cd3522b20bea124c4f90a0213fa109c0810865077e012811482cf0b340b341878b1a33820c1c3af255905a60ef83b2829f2a7c0be8b0682670d1c56841279f763e641f98fa081870ccc682407d8ec6049a011c07d0046) (ReplayFast.packedGroup 6 0x500a031c01100c50f7e00883de860300b41804029805a00a2076c02d01d907d600881f4814300440504565802221922afc02d0fed09ae016826a8abb00b42d3455b802217fa2abc0110c091546016862c86630044198454f80221ce22a6c0111aa5043e008810e80df004403740bd802202f20afc02d02bd152e0088d2c8a9300443fa4547802235d22a2c02d0b6502ae00880aa8a8300b42b545358022324a28fc02d103d000e01680028a1700b45c6407b805a01ea284c02d1a31141e0088d368a0300b442e44ff8022370a27cc011127d028e01680a28173004405c44f78022157a214c011085113be0168b088927004424944d980221e4a269c0110fa913460088db4857f004415f44c9805a1d2225dc01119d512e60088cc681bf004406f44b7805a2cf2259c02d0d0d128600887fe841300441044499805a1a12240c01127fd11f6016862088ef00b42ef445980224d4222bc01126991156016845888a700449654153805a054a06dc02d01b510d6016855c85a70044169424b8022092a219c01113d9109e00889f2883b004450a4409802228a2201c01114410ffe0088a3287e7004451143eb802228921ecc011143d0f3e0088a2a879b00444f043c9802228ea1e3c01113c90f1600889f8877b004450943b9802228721d9c011142d0ebe0088a54874300445294399802227aa1cac011147d0e3e00889f686fb004452843718022296a1afc011148d0d560088a2686a30044517433f8022293a19dc01113bd0cde0088a1a866b00444fd4333802227ba190c01113e90c660088a64862f004451a430b8022280217dc01114190be600889fe85df00444ee42e5802227f2171c011141d0b7e0088a0285a3004453142cd8022279a163c01114850b060088a488563004450442ad8022281214cc01114210a360088a4a850b00445164269802227c2130c01114bd09760088a4484b7039c4d340c39a0a0d14061424da1920ec2067c0110156033a124c011090109062fd82348473004425d4235823a014a0fec44f08f6193423a844b03fa172c02a827c83fb19244e082c902c2047402a864d0c9233a20edc2692036405c1fb8e2c839f1934324840283971b1469441c582fe00cc1dd411d838a072c1d2811d0191072e0e582cf05922d9c1688a3d01ae071460e8649047611d460b8f311082211c89f879926ee04045fe810b116d07160e281cb859e4efa0e2c2cf05c60b0208fc5250b39014e0e281cb023e07141f5942700a507160e2811f823e073c595838b1775073e02994271596306c1a28bba823f047c0e5d20900a5047e029811f1835014e0298b2b03960e1460d41cb839e31440ed81cb1595076e5dd80531656078c1c78c52839f073c629876503a3078c27841cf80a62cac1c78bba80a731440b781cf00a6293411d81db038a50940e88c5318c62fba0edc1fd18a650940ed88c683fb05bc0e78053149a08ec6e888470f32009411f937b00ee076c463808d034605f454480bf23fd076e0e781d1847e00940bf81b12772239a0e7cc5115961ec40e5c349177507160648c1a83874a3c05e8006833f1924696419d801e09f20ccc8ed09e1063654c8abb17ce0cec5d44111855203a207ac11101564a02018c04f0061038e01680491016073a019c033013e0152019c47b0065023e0d18a888107106c3b2407d870e2b9202ac05500661924164897d05a211d4047874e80ab112c041807d04ea00cc324864d059e01540bf8177023a515c4738b631195020e03e82d10c92020c94080ab12f1020e019823f059e01f4168810f017e015403b80830136005c3ed80f305c1020e17281c319cd01f602482d1101602bc23a807c80ab00cc02a82d1021e1924071856480ab0154164847500660b44047876480fb00cc01282d1005a1fcc164808e80ab19244b2403385a2015408780330c92020a02ac03305a20b2413a84c91936192403e80f506264d146c684ef00aa1d3c2508049019e04543c140f585a200cc03b8c9b099209d403e82c9059e192417080f500aa36344bb82e90ad2517a07ac2d101e901f601982d105920b3c03b809b05c201f407ac34b0ade4d4203ec2d10592326c3248565064225da019c01705a21da41648c9b0bc600cc3cf80f5048a19244be403389d20b443268769059209d42648c9b005a1a947f68d8d031a01f43e1947b0066085c1d0864d04ea19240cc896a80fb19249d2807d0c7e04aa0ccc6490c5633ec3a585350491043e36f8025033e043c940418d8ed21b720aac2b525d1047e08f83851655047e017832518160dc46294103802228f2074c25b023e0b0446389d119be1aac13391a102fe08fc074898905be0344606810306da0d1c5cc410380a6040c51e40e987762a240748578823b0474164811f96ce2ddc1a38b4e823b047c463811d02fe0b4406b81030472055403b90e30f32211c2454155823e035c168811d118e05fc081838507762cb41a38afc8207340411d8543108e1e64081810100ee0eec45b411f85a233d208ec649023e02fc08e84ef0e9d047e168811f147a34046328475182d047e16889e91a02153c1648852823b11d408e811f118e36ec4298d8d04be255c6c383bd0f9d047e463811d1b76214c1688c1d08ea28f46c6825f182e361c3e788491e610476463811b0d62193c31f806108ea16b44a986f510c5))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac16d87190a2e059c9e181390362057411481bd090a2a6c1e78bd3028e167a114ca9d050a2f5c0a3821981821d743c4415d86f2058c8548f37053a0a9c250944b028e3ff42228a91050e05720d8caf716062c1467e853c82730c141818ef681f31a2c389876300c211f4352812b05b61c640b3868901f206c409c85f3280e4f0c2239127054651220f6c843108e1eb43cc88948363041c0f640f9820e058c389812b0ec60b6c07c81b106ca07b20d8c20d042e08640d884130f41059e083816704520dfc1c58b1e8453059c1148ba882cf0b3c0b34253820e268a114c107070a2c020b2c68b02c9087e0d1828a840303342af41e9864a139a0eec0250f2106ae0d5943e8387070c6af4029803600a20e9c0211811074632489c0830b00944cd415780420f9a008c0210021049e034856a8217063c25c40fd8c92042a07cc1310a6d039e326855681531d8c1d540a38e7e1572022ccc10089025632484ac80f70094285406789a20732029c289114500de327852e804302a4324800d0042028c3b3807b066202a400680210146181c07c84550ca2182c3248053284a112404a844d0e0a02c407386b309c634840b3835911be33bc01b806727ea241207cc0a9001a0084051876700f6014c32480f90a9501ee1f1846d00f5039e01080a300a6074405840a388a2112421f80a900a6025401086010c0e132400680b10c921d0c3bb86271b7615cc262855101b6028c0738bf702523972073c0a9004200343a180f1087e1ddc1f280b10c0e15cc30084c90c4e036c26684c507da12cc5f9844d1ad219242a8844900a6128c6e68771039a05ba054c0a90041032e82d84d48153003406580a90161032e07c86070c021134324825b09de32941b585a50b8a152a054c05309cd0296274920909cd0086010805388e60032010c0b10c9211ac32480b101fa025413e8649004202c407e800d277a014c0738dab056a07a4452864a80a702546ef864905a617940f4827d1b560af2010c021014a014c16293be80a719240298229277a17dc05481d30c26097c31887cb10d60804424865a8043008404a84490c92114405880fd059619249de80cb1b56074a065c649150a032c0588a8f0042029421f844d08a203f49de812703a64bb425f81310a1a087c4d84127801a11bc23680210586192454280cb01622a3c0528449089a03f409382e1052e20ec25185bb058a4a643ad4127858a19243b784ff1791032e0528449089a02c40658313052e23cc27340cb814a003404a84490c92113422880b101fa039c20f801f120e043446b830d03ba2c1c19a89cf15cd029604a844d08a202c408c84f080831214163400d808200340528649150a02c4124802109a6106420d88a504fa0f842f28184801b02c432482490c0e180420c8c83001a13bc26940a58c9232bc2c780b1243a04ac0ab408788a200842614041824e02c432485f707e20d3c00684490832106c2008451089a10fc01080a509ca137c6ef88a504d64ef454289131b7a40544e28041019613fc26c8363010e50f2065c64902ce179431d931110ed02961a7800d01621924269404189463aec821903b202638f4818904700820f0c052805d04a61fc2006c649195e163c05883d90a021c54065800c869f02c420d834e86b319242fb84a128d224821a7d3810161074e04a839304f906ae226861c83331a3c2a641858c9213fa093c649049103e6324821101e245d41694095812a02c622885c8812b09ec04a80f9114a19fc32480b103d21dac1a783ab0422152a058c275016103e604a81990c92163c2fa4095812a13c2067c5bb26dd02c632482490042061204ac19907b206ac0d1819904ea19249de8095058a074c96f8c990996138c647876f01f102a65bc839115d502560d483130c920f7c04a844d08a202c204ac64903324ef404a81a904f60d64067812725be4b8427182e1052e129467c85bb01510a5e5e783911601049e04a80cf0c92068c0d5836905a606a413d8359089a20cc1db84c3052e1aec1eb8521024d066613a8649049200840c281e303310f5e2fe84a90d76102a14bc3d711d60a5c05485bb1f2906660108649049209d40c28767191e1804303827b0a1206643888cc3066110f63c8811487b3192423540b7816e13e215ec64901ce362c2a5425b8c921a2438885410661074e32480e70491067e109831a81cf189c078819e805b1b2436780e7005a0f646af91d30a662584239847b0c52413a016c0e70d92100420c84df03a61a2c01641d3887a14cca03896081cf1b2436784010832096c073802d0d2a0d0c15e8c82805b1a24016827109ad039e12d84e5081a106c20084190d66074c24c86cf01cd126632482d287131acc24c41d382c61a541c4866112c2074c09284999e5a3c9c700877b1e8d096e367858f04b50e26250848702ba122c42380c90f320c1441c819507110f66364868b0d1211ec1d1827105a5021637984990b2e1acc01b849d02ce021477a830307b1127608386f703d90f6677a924309390c3e95483d8808f011c18783051f09011e77c83030921010e4dc8544806f010c02380368ae70f8c3bb41c3820e48a2008c0110385067e008819e8063004401840e38022038a2b8c011106d13060088cc881530044054402d805a13020b2c02d02c90a2e016828a80db0044036456b8022) (ReplayFast.packedGroup 6 0xc54983f3046600ac5d7803d0c22015c1708519005a023e6c28bb280af121400180dd152500f65d3805708e600b40488ba500562ebc04785b9152600b45d986b3007a2ea204ac26702ed00f61f98ba5005602045d7906301ae1d4c4a588450fba034c06a821318e600f40cd8191046624d449c85230282093c3be87d90fc60d342fd8d8506f6017c39782dd064d023e0158baf005a2ecc62b83f300562ebc0168bb30ea6082a02bcba700562ebc1f982e10eae015c0478ba50b76025c04a8a93172608cc0408dbb175605c405492b501721e9c43e81970a52129c5d440b980562ebc1f9879910ce03fc5f880c11766045457d40a987e620a40ec4095974a0b8404b80a90e5a000c57d80f10c4e00ac5d78ba50eae02542a78471175a108c28240a9974a0fcc0018afb045e00ac9ba8bae812f0b840158baf07e62d3430986bd1526000c57d822f26e9015e5d3847300ad024e6598db90e5e1b0a033c5bb0eae019c436888127e24dca033c79d0f561754103927c80af0b845d2802b00ce2eba015c475174e015c0158a93010b0fcc0408084805700ac048cbb300060e4457d402b800600ac57d405788f62e92015c3f3005a0b8479888470f3211d45d380c11799000e0018ba50056015c04f8025047e0a240d7408f88e62e9a02bc02b000611e45d2402b80062e9427282e10eb213442a18845105a00ac5d484e117560fcc23d8baf00ae01dc04b80910346147c030c0d120c5015e012823f279204645c5852d022d00ae0018ba509ca0b841f980bf018e03340c9807a8007000c03b80b8800702a45d78061004a13441f9854320c6211442380d101ae20b43cc8b4d01fe02fc047805701262bbc001852d112e2e2c5d68ba900562eaa047c0a907e62ebc83180d1011e02e603083f1004a08fc26881ad03020a242a185270232210401785170a5a46a2054c08508ea2e9a052c89f0829025657d83d1175e1d741f984d1012a00b417085bb0a864f8c422880707f602942928ba8814b1d741f984d10a86211c3cc88430f5a22542578ba8812b2bec1c88bb2810b018440783f280c31d643aa82e1005a2eca021c00d057622946ef826a8083003436d402d801a1d8c17b830109f900360078041005a003405891592295003601680b9014a010434581070d9200344ac80db241202a4107821100860f74238806128a651ec21d8953110a026c04288d702d20432042c0b9001a1b24016895924121a2c06d804307ba0184a298953008202a4107947b110a026c108847108760294083814d15fa311c1c4406188e6010e0068041025602e404a80a500860fc426f8d55081a0212021c09504910036345868908aa010400689b8805b03e40218095020e00b412440438042029402086890d161d8c23b806102561bdc09c813b008602ec15a923c827716640ce413980c2029404a86c902ca10a4260406188ee008404a80a50d161d8c8ac806108fa08e42188cf08173041c0b1809501721cf42e840b9808200843b18720812b0104344868b0ec619241ed8159012a456439040958d121a2c1ed86c90446041c167802d03fa192404a91010032095c4be40958d121a2c1ed812b0dea07f43248041012a25f2052c041020e04e4364865702ba04ac26380a5059e07f423a802d087202e422d40a58d1604e4364815d01b60fa420d813b02ce029413a862282cf04e4083923302ba04ac37a86f702ce1d8c0b584e304ea3a8429c809b04a613da0b5c13b0272057434586c901b6131c1f480410d121d8c1ee8275008504ee09d813882bb04e4344868b08aa0f6c09dc41b049104e600780f9808202c4344868b24aa345202dc4a12896273c2c3404180821a2434580f907b611548e38248808304e40b3805b0292041c0b1810b008204ec0ae82b30d121a2c07c83db08aa041c13885170a7a2104423913f0f3206c45998af11622361c12f816a836335e44e7848915d905ae64581768277010402d810702721a2434580f907b609c428b838b02d62c844e78ae88083016c09c86890d1603e41ed827108aa182c28b8167020e19bc09d8041061605ae1a280128083042c0a4838106be15241d983950eba14f466b80e1108a210418b880d104e20541e884b508c6120c21186fd19da010412e413b82721a2434580f908aa041c09d838b055904ee02d8107021604e4344868b01f20f6c138860b0a2e04ec0d8839706ea0bec1e2816b0a7a03843ae8357109a203463a8ab507a20ac46e982e483630e2c17c413b80b6041c09c86890d1603e41388517027609fc1c5816b82160eb41e2413ba2d608348ba405b8d121a2c07c83db04e211543058517020e04ec177833b0732109c118853d00b6200209dc6890d1603e41ed827108aa182c28b81070d66057453c8a6714e208ec09d415d871604e6344868b01f20f6c13884550c16145c08386b3027229a41e68a9f14fe2a5c117813b81ae1d746a68703088a200440685750bb904e6344868b01f20f6c138810702722c1c5738107139e0cd209cc6890d1603e41ed827108aa182c3a2851702ce19bc0a3822d02720d441aa83bd0736038429e875d108a2104406882d104e20d41e884b5090614ac14290f9027605ac26e83ce827308b40b381470a2e07b429e40f98e2604ac3b2852b0e2603e48ba822b0ec6041c9048163059e1a2c030847d0d4a)) (q (ReplayFast.packedGroup 6 0x366060839101b22f6c1c2851d000611140e540d981b20e44060875d085e0de45d186fd0c6a502428b88850d6a1e2414b89a700ee04fc0a39431154503661c880c10eba2f1c06c91d70a4a2f3a0eec2c50779076e291840883b3143c149845a83af0b1457341d1858a000a0e7c0830079072e1628b5a838b00d46f1874b12d60e7467d41bd9ade07842558724805700ac39341bb812e030407641b1888206c4010897c836314c40089166835b06b406e41af961e07ac48041ad87fe0b645e341a58bf604da0d1c241010d066e81f82ff201d0526154813a810f021c5bc837d139e08d2043c2c5183e03240438c1f159e0d145df4087810e2cbc0a48385183d05269048148810f0df411d82351b721d740cd9245010d066e0a4802f12d105261be823518aa3cc442687ed0292448c0fc414986fa08d44e78b79058a03a200bc06f029205ba002c0170009016e00b805a829f005c0a7416f802e05ba0cac01707bd028600b80a08327005c3e34191802e1d6a082c017020905ae00b851282d3005c2a34167802e13fa0b2c0170851057600b849282b3005c9ad414d802e35da0a0c017085504ee00b82d28273005c1244137802e109a099c017160d04be00b8c148247005c5ab411d802e2f0a08cc01715c1045e00b8350821b005c17d4107802e2a7a07fc01715b903f600b8aac81f3005c53c40ef802e2e0a076c01705a1037600b8bde81b7005c57840c3802e2c4205dc01715bd02e600b8ac08153005c5a24097802e2d0a037c01715c5015600b8b848087005c6384037860620fc7de40339ec60a747cf40198392056a00bc47b00861934324811d00aa03b400b8d350896073a00bc05508ea005c15f8cd0802f09fc02a8033002e11d41648019041a085c21681d719a2097c95b8841070a0dfc89f86ee8033005c06486490c9a01bc1648043023a015400c8037012e063c6a4409780aa0474021864d0c92025c22588bd05461c9a04bc2c90c9219340378043023a015400c84750c9e0b2401b805519a2025c10785af023a010c00b863f00de19343248dc5088e074405486a10d4e055448a8364815302a435d873b06865032054c07d07762d1a00cc161048a25cc1ae8dc5003248b439d85550d76229456d4043808611d423d85cb19a1010e20280548067005c23a82c900862104426913f0fda0e1c8918385017200cc668825f01520ebc6c383b8815307f405440b98c920a6415683c503fa0692021c48b002f11ec167801701760b3426c82c9076602e402a864d19a2097c6c387cf109234a4594853d05820a3428b804281770b3c00b82c9076602e423d8055023a02ec5f983bb038a060418b8817058d02ee324864d08f6047402a80b905920b3c00b83b301de210406183d107a60b1c2a1831f0eb20b0200bc0b901b211ec02a811d05920b3c0378649047602ec06d80dd16523cc44a580f904b22b1400b8081105d03e606c864903fa00b456180810baa0dbc4de879481b72a0c67187590eaa2dc40168b72817702e406c847b00aa047416482cf0176036c574839101822dcc56a802d16e1036e1dd81c50302206205dc23b0172036423d8055023a0b3c037864d0c92036c06e8f310a7a145c05d80ef0f2a04040608b25005a2c8a077d13f102a4924906827f07a203b65898ce881bb210442388150f3248341fb80ee81b702e430b823b01b211ec02a811d059e01bc1c8875501b620341fb880e81b7145c2918b1f01770eec1448118817311d416780b9184e02ec2918c20817311d4167847b023a0b245b4839501ae036c58e845300aa02e401681151572309404081ca81770b3c23a82c916d211ec08e8055072a035c06d8b1d01ba2ffc1408453184e48d4420913f01760aaa06ec453072a03f46139235108e1e642ea8ab9004a00bc29340db872a0e440608c2715aa00b461240c3a41a20743e88d870177097c66840b983fa0772054c1df0879025e15f8655065a346a048c12f0e7501be23d806e811f030c6828133157101be23a808f0c5608d4037864d00aa33442e58e9508961c9a047c0bf0c9a1924053406f8c9a192405382cf00de07f44d3406f83fa193432482a320aa00cc06380cd19a20b24736807b06060a5480483a71a7621ec0e3806f03de07ac85f8f4d032a0c6a037c0cd018e0e9c2b088ab08ea01ba043c2c516f100a60d98609030200a4210847b0ede009404384cf22ae14cc39e8514810f06cc0128021091a116a014c3fd088e10ec0148122810b2fcc13284d880af021c7bf82a3206900fe18a8490807b00f40108e40807b0a8c705402b85e2076a002cbf7118e00ac69a8005026e25ec563402ba6b6089c0dd400387e6000c57d80c1007a0fcc0158baf00062bec5d480d90eba14948eb400397520fcc0018a93046600ac5d7803d0c2207dc211809100062a4c0428ba5007a0fcc0158baf00ae2eac1198611175a146401f85d309be03b4047403f975a146401e802b00062a4c1f98baf0466184401f8531011d00fe1708bad0a3200f41f9802b175e000c549875d1a46210440a841507a220d4422887900ae2eac04b866f0d220454008869d007e3e2c5c54097812e055c5d94097975a146401e802b00062a4c1f98baf046618446c24085810a00f202bc057175a000c54983f3046600ac5d7803d0c2207dc21180919f022ecc2918d8480af) (q (ReplayFast.packedGroup 6 0x8e33d808f0476222c42288790032036407e8079104e12d424186b30d2233bc3238163012a008c162806c80471acc03c8691004501b688186b1031633b42788ccd26ba01b206cc38d0cf6023c11d888b108a209c25a848310f2006442088150d6601e43488ab1019e008e2758022819f440c358818b19da13c49ae87d6812b42dc01784ea811f01e4291838f00de022456289cf058a2a32044c347055d01e61c586b300f2146403d82ef01f202245368039055d022607c82ef139e0b14533407ba84a045406482cd01722afc7988f81244a21042118bb9157101e6359867b07161d6429d8845104e12d42418879003201e408a801300f65094552407b822a1acc01780c480f3120c0b18a6b005e13ac53a8f3f090a14ac53b402fa20626446764019867a1a72001c3a5027500060008019000600bc25e82e1005a0e1c06e402f8032000c000802f070a04ca017c001020e006400181d500f200bc064814f0322080408d84e680f300b45a9402f847e0094001809f279206440644019858a000408b823b005e041c0f180dd003237440b74019822e048c06b823b108e1e6400c817d017e031c06680fb00ee01ea017c02f05c21d641628001022e048c06b823b19c634a411a8841108e44fc3cc810108e6047414d9248805f0004016876b01ba0ec400cc3910265000600c802d05c2000401783cd097a000c0ee8019005a0b84000802f079a34a442388671082205489f84bd000608dc1cd861326e6023c1aa920d2492361c070937704fe1ed43c08d61080500be0008019005a273c0178a7f058a000c0648385012900be00c802d139e01e41708081097a000c017808f01b100be00c802d000200bc9f388470f3200845e684eb019d00be03c8001003200b4170802f27ce273c42387990112020425e8003011e122406cc2c516a1023e1628473032902264e7823b05c229fc0448a9708e62a540e682c51b762e4a044d3e7108e1e6424440798002006401682e1004201e41e684bd1a520c3c0018841227e023c06c808904fe25e206cc079003200b41708001079a34a442287a5046e0f3c0b891f7032e0454250408f803200b41708001079a34a4420913f097a000c187802f053a13ac044c2c5077a061c6c64079803200b4170802f054e03ca000c019005a0b84017808f054e03cc047802f054e032c06a8079031e17e41e0802f054e023c9f388470f3201e40c7802f01962f34069800101121e1c2a9911f0f7234749c580d91d1210ec74640d9889611047c640cf817e1d3a047c0190042023c19a81570a620044012847f089610240e184110379023e067801880f3006403c808f066a033e0f183850005023e0178079003200b417085bb0042055c298812d0022009400781fb1372100c1b6898100061d9c4a74079803200b417085bb00424f8c9f3866f108a159c0f18879000604ec1c2832319be055c57b4019805e00641ff80d900f2023c15383ff0196034421b805302f9023e08283ff0eba2a8c1538c7280f300641ff8079239a211c3cc802f036212241ff407980320ffc06c8021138a11cc5e381ad03ee02fc21181ca805f006401783ff047601e499b81b0805f00bc28b8021000e19bc92a89b9005a0b8404780cf000604ec25e80c9079a337c23040cf858a078c1de8aa70799023e01682e10a2e08ec79889cf1002211439788791b22023c162942512b22b9c28e8b54811f00b4170800302760d041c2808f012b045401c408f99be10dc57b4079805e145c0108079005a001c170866f011e0fac11d8f31139e20044228b4f0e5e21e416280e91b21023e01682e10b7618bc43588491b72122c1159175000501e6017808f0032021c28b875d00f1023e00c80d907fd01e61ff8437154631cc1528212805f00643ae819f04764734922808f00f200b45ad808701b20b140018361005e2a8c63982130fce02fc09f8b951392025203cc08f033e08ec3ae91cd248a0b840678b4f058a03a403c408f833e473400c823b0eba4914a3a8611036200b42398b51058a000c1c2801315fe110c04741b188e62f1a0cfc01907fe00b417080cf07d61964308847306a901d60d88f80803301d41c88705033e0cd41f581b9079a00640dc83cd0bf606d49b7823d0b761ff400140198a2e00642b841b58bf606d20dcc5fb046e06d65e883bd070e074203ac47300ea0d540da8611046e076c6c2407588e617ec382823b01b201d411f802519ce071c1bd9337173506d61c88335079a08fc0128ce7038e0dec201407580ea0e1c0014075833e036423985fb0476509c17082c5036a2a5c53f8075114106d63ae823b1a5249146f5419f8bf6036411d81b5033e145c2278d8500be0e1c1bd872d0006090c0dc80252412470433a8b9c8373090c8e68841106a08ec3ae924503ae47040f98b9f173a07240dc846483af04fc197875d04260b1453f41c99732084c548419f836a17ec06c875d004207240fd813f004a075c0cf82a11f69067e0cf933883af0084771933918e60c6a0e4c1b50272117406c875d004202fc225844103924ce46398437063507262fd875d0476361489e90a323ae1ad483d860d01a6446421241b58272036401081c9036a14b4217815b23f2072c066831d19ce090c1b041cb8a5a07240ec81fa81b3036458581cb0a460a5a0e5c75d0476473492281d7134d) (ReplayFast.packedGroup 6 0xd600081f5006900de0058033002a00da01dc06b12c900de005802d10c500d601b8f87007e415a019c00904f9004e64781388017312c019800b067e08ec11a875d239a49145bb82c5067e08ec11a875d239a491460e80e9002500ce19f823b135626a411a81a3010e148c89e8d8500be183c30685770ce6213a005c5190a4a313c59686f510be04e2004c00b056a04ec0048155122200d40198029080e263c48a83a901ed00d62b1856918f100ce34b824d11321ecc4b1827280130024010874f00760ad4019802900f2198c195832904ea04eca188021001200d492c845b0d220fb4295813c80770ad4019802900f2198c1958275027600840048277014e20bc4b68035005a509c10480012616116c2998d5f10d2413ca038303071a0e7c1e58da3010d00ce15a813b0076509c019403b804200243a7803b056a09b409d84f109d6014c121816280a71ac40c58615085a24c432984730a6900ee15a8009004225b409d81e302fe091c21686d10ab200041838090806704840b1400b804225f4004c00900160224014802f25ea12eca138c448053026c000400b88960024007813b04ea0ad4228800b130607841fc898120120a5469e400b806a0024007827502760ad4225845112ee02a44c1818f1f2e078404583c1001620243f8911f0f92016402e80d500760aa405f878b006600a438280531a4a3e947b785e125ba479c128845d0382274c042928480a726043918113014a3472014c13b056a0024225827508a2260c0078f9703c202a40c783c100ba25dc3c58033006a059c110800b10121fc488f80530f920aa40b480ad0e4634749fe845d09e6274c1f781b300524b548e240ad9f4a3dbc2f0825106a60d82029c8c7005a25fc431805302b502a609d82b50012003c13a822102ce112c4bb8979089e02a40de818c8153013c0d7400980f2022409d82b504ea09dc0b2815d00122c3c04ac0b112f1002603c81eb001203340638262806b09d4000843f0d02110413b8965087600d423389d3240100d667d896b06de10943fd878f006a1d2c0e28349191901eea128089284e01ea044c00109f6200ca139425011204c43489014811313ec59a406d8c4e03c410e4047883603d2017c047058a071c1d8873306ce221c39a9427005e01b435c80010f0600c4189406d808e071c1d8873306ce0b144438569049a1a5c02382c5038e0ec43998367110e509c017878300f1011e0238dd9093602b41b387330756091c4014047858a12ec03c800f00da1dac1d5820d041e05e40009345284605dc1378047240605840954047805a01e46db923b096e0494023407b8d2201e2036c06d00f30c4c000407595ea01be4e780a880db1a44017c7670dee00848a5871d005e016e05e928e805f1bdc0d580df001e038c1629175041a05e48b59203110e0e8c13e856111e1008e017806f00460e4407c4023805e01bc01183870171008ea13802302dd00be0b7802d004704640088000803b000400b838b05dd005e00b8075071e00661c68000802f005c00c802d071d00660d282690002006433e84328033146c37181370eba2234387401780020c8421980118cf61acc0118011002e006424b80c505e604540754019802e1d6400c801d047601e49f3853f107a146405d401d802219ec199801d19620b3200ec0110666006400b86b309d6008c09f87590cf60074955887f106207fc13494250d2214b424f401d8d6600ba00cc0170d660044011867b108a21e402d80190666054400e845880b7005c359801109d6008c33d80ff02a200be08a86910611006600b86b3002213ac011813f0112016c55e869b005e1a4400c893a80b7005c00880230d660076275813f284a1a444a38019888e127a00bc02307160bbc07c8089090e0b1402d4011871619ec3598011002e0bbc07c93e7108a210443c8815003229ac358818b19da440c1e884f1082a4d7453840178d66008c09f8017002200bc34c801d042e083c673402f822a1d6433d8d9110fe212403d85190a75004600b802f00da00441da928e80db005c01784830cf6436ca128095019e01b4279807a819f02249f3884510f200648928aa4812b045405c80130a3201ea036c759078e09a40e085190dda140c41a86b6805f005c011838b0cf60bbc07c93e7011221142438879003229aca198021285250fc29582e6802f0e2c00b838d14f9005e01780dd027a436c011813f002e14b422f40178d6619ec0118691005e033c03c884510f2006403680d901ba04f4413848301f612c42918095002d03ee09f8021077e12a429688cd0afe03ec20090b681f712a41f888210836425c5ec8e6a81bb19ec0678079108a21e400c912500d903660c586b1027e13c426d813908ce0364296813d05f9036609f8c8105f9033e011813f07160e3c1778383059a0ddc1e3808f88be113c2eb402f8d661d6433d802f00da0cf434e887f109201e41c785230a7501e611d93e71ba201ba036c38d1561008e33d8079011e008c26c888b108a21044138879102a12d400c848300da033c1c783830599033e35980cf07062a9405c86b1031633b488183d109e210549ae8ab8819f01bc0678ab0812b0224562406d8d6601e401184eb0cf61a446778163011e13644458845104e12d42418759104a0efc5638021217a07c41538ee0804701e4011838d071d)))) (q (q (ReplayFast.packedGroup 6 0x40a283490029004600880190b3a00f457a8013004e2a3414f8000804f00640088055008a009c3b28b61067a000201ec0450032004402a93e7108e1e6442187ad125224ac0608525112a032c079814b028e050c06980d500ee2a3401e85c0802300040228011069250940238049828a00563b280150921011e1a480db00ce2bac01487648023078c008404580320ee4000804506fe0eca022c00100420114a1f805b07160f12022c373083900ee012823f02fe2a249e4402b81a21bac03b9062804f00940bf943100ee018454440118022167200fd431002a445a00dc0010622005403c4017881e31ec02340158012005400b802511321ecc0148185035200040108005001600cc359819d1292363438f8159051e1a5c01d4015801200ac028801703520004024801b003e003c022801507ea012c6b9819a8037005c0138049005206a400d827d02b2239c34b401b8056014400d8029002e06140d481a703420094000802102424364174926d1bba19ac33386d3091e04e433884690332116c37e81e30a65012600b80250f6600a40c281a9034e0084002800b007e00cc359819d0e3e0a3c8ba90990e3500ae01480490099007e015801e809b005c0148009004a069c16a8183030a06a4000827d001e1c7c8dc80210075012e5bd8d0305ea3dda00bc029002d0126359800a8087106401fc005027500f612383f126f60fc409c81e307e202343488001048e0eac39a803d09ce4e741499015016a36b4442403d87e2023427381e30d2202240008021048e11bc41190150a2225f201bc075053100c607c89cf0039004e014800b0d66004c000807b048600c4010897d013a0894012869100c61cec417909920ba020422b40318052004c192816b09e100a60048c82800b004c2f1844b0026178c0188005002600a4024804300a6008420b806911960a8c49e4031800a004c0148031004200fc48540318026079a002c01300421d3c005802900260b1413d8095056e003c03c86b3015e126c01880370902141c0f581e503a606242df844b0009004e01e80010026003c023804f03064052023c00f00f1004e009803d001e002c3598159058a0adc00086b3004225b44d9901500f21cec1ad867b116a080a01fc2a3119100a6162802900161acc0888764805304e400586b3022200a4064800b0b6a08d4081823b012500a60048028807b002409c8029991e00cc014810f03520b1400586b3004225b405389d10b76064a014c2b7007a00a41ad8859002d00f602682b700161acc0049167052215642b4803f005200f442c8d5711820bb201fc021021e5014031845a807b083415b800b0d66002401487a3026a363410f84ec802f4b8c00540158df222c4662400b8016008400a803d12fa00fc0268c43008e012c00b4047805201e41ea812a802f0054010803d12fa00fc02680090016011c00b85b100b207d40144059804225f4621827b0012101c3d1812b00f216540d4812702f604c40a9807f08b6092c3b58cba809b02cc05b4017802a00fc010803d12fa002c0049427027605f4a1684170b6201a403280170d9e1b2412a821b0051005e0058009004200f44be8015007e509c09d82b904f601fc15b817d008e01e42ca801702f6116c0df915128f5011e026865700f2060c00b403f80421d3c01ec01504f6002c0248441007a00fc904907f014100fe220804904f604ec021907f00a6028201ec0150092043c0058009008e02ac227802900f216c433184371aae0ba200ac009002a067403c8017009e060a00ac021001600f44be8033001e0054369813b002e0ae410a815e807b00843a7800b001200f4132819d002e2ce403c403d805a00044ad838d06e60e2c0178b18806f0adc02c849a802f40540004005800a2382005c00b007e005c01b810913b100de005803f007a005c01b403d84ca0eec0c081e88017005c005803d00ba017c04082c1070e0c6202fc07d158501763d8801700bd00f601f801700ba00f402fc115006f00dc000405d802e00fc01e801915ca2cec620405983d618f403881728027002400940538272189c078821d05122862021c10f005201e4331804900122ef425d80df0ab650b43a2873f23f615b201fc03f0042010c0728279008e25e2021c017027600fca0a806900da04e201fc0010042005c4b6803f02fa2abc3a78009118100fe00b803786fe0e2c5914017858a002c01b8017007e0cdc17183910632010c10280e1074245d41c8831904621d74106824710c200741308d230a3a210c5e887ad2356051c1b8404387220c64309875d00860834123801d1a46210489f8379050644a41e44043872245d418c403f8016005c01f89cf006d00fe01b8af30eba0e440608c73170e078c5454017801600dca12803f002e014c0218b8715161d4c6394053806e509400b8025011e014c5b2837b170d014e06b80ca802f0c6400b837b004a023c1e4403f817e50940058037007e005c0218b8715161d4c109813f0bae0dec5b24043939e005e19b8319002e17ec553403781da03bc06b8037284a0534671802319ee00fe05f817c806f03b406b823b004206ec04b84d507221e640218379108e04bc0ba94288017002c01b9427064a4efa01bc00b007e003401b8077010e08d443183910aca0b14575823b111100fe01b800b04f61b6c01680210346) (ReplayFast.packedGroup 4 0xe34003c03b022a001c01c403b90b6332a015c001004e052436d804120fe028c01f804500560e3401d402b810600ac16b895a808b05240b384f502ee06743318045013210d201dc03b068a345a01dcac506722ac201bc3f1039e015c0b6803a800b0aa401b4003800a000a023c2a9092901161758002807b0a1c001401b80363e1a01dc01b1ea900be00d8fb0805b118400c8945128500ae0948002804f00a401f401b804e003c00d40278066000401380770606073a013c027021e00041818856804f0084000830312d90066015800904fa07540138019005200840078079093625e2015c02b00320036162800c805701dc00380c1045e050490c4007805600640148021000e113c3a7402b83aa009c007801900520024010827d04f225e2013c021003200a43a74025858a000a00cc0c1000a000c06b8ad500150036006802100520046017874e801b008401484948007006409d8003001a00b4a1392090eba0ee457a8a8d0182167429281470f11000e0018025002100363598055001a002c0148acc802300645c340038276078c0228001000604541a5801101de2a2c5798145023e0862001c02700062dc4015942515e500ae54580490001009e008813a804b0044022801916e6015425e8a8d055e0d045b0838515ea0094015803a802b)) (q (ReplayFast.packedGroup 3 0x3c00f839105c9003e003800b00261acc0108691006900260038025001200a401080108013001c004808d002e00240058001053e008a004c0070026000c00c800f0012009c0f1806e804f001c0098003001e002400c800b0002005c11d856f11fa01dc00f80c2802f273c001400d801a001a008c0070022011a007c0d70016273c3ac8ce30469002600e80190061001e0108001000e063c0a480270012005c007827b04ee09940db81b3194e00fc2e785d3006e00b40bf89d700e600f40734009807e001c04f8032800f00040048043007e174c3b280b108b2064c01785fb000d0026000802b007e002413e808308b2) (q (ReplayFast.packedGroup 2 0x24009838b0219000e0018765000e000c005800900020d24002c08d0039000e0038009001e000c00280070026002400780030022002c0858015039a0b7a008c007001600240008349000b078c00e4003800e004c0058003010e2a84002400f804217ec00d80070bf61c14009800b001200041a4833d003a) (ReplayFast.packedGroup 0 0x34003800b00120004001829f0009000e00380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33477 : (runProg 6 (evenMask 217) (s33477,get4 s33477 0) p33477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [40, 43] [30] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h44 h48 h82 h84 h86 h88 h90 h92 h94 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z7479 u44 44),(R u1 Z3 1)⟩,⟨(R u15 Z728 15),Z4757,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1849 104),(R Z5656 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u102 Z2787 102),Z6744,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z159,Z3864,Z7767,Z159⟩,⟨(R u22 Z1025 22),Z4953,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R u104 Z2081 104) u112 112),Z5956,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z2987,(R Z6901 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4170,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1298,(R (R Z5108 u90 90) u106 106),Z1298,Z1298⟩,⟨(R Z2317 u47 47),(R Z6176 u82 82),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3166 127),Z7062,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4504,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u30 Z1512 30),(R Z5493 u106 106),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2548 49),(R Z6460 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R (R Z7229 u82 82) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3701,(R Z7618 u44 44),(R u65 Z24 65)⟩,⟨(R u79 Z752 79),(R Z4814 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1868,(R Z5725 u106 106),Z1868,Z1868⟩,⟨(R u127 Z2847 127),Z6783,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z189,Z3930,Z7812,Z189⟩,⟨(R u30 (R u22 Z1093 22) 30),(R Z4977 u90 90),(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨Z2143,Z6024,Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z6936,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,Z4348,Z406,Z406⟩,⟨Z1356,Z5145,Z1356,Z1356⟩,⟨Z2358,(R Z6222 u82 82),Z2358,Z2358⟩,⟨(R Z3227 u94 94),Z7129,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z595,(R Z4564 u106 106),Z595,Z595⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5530 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z6553,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,(R Z7264 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R (R Z7662 u44 44) u92 92),(R u1 Z42 1)⟩,⟨(R u79 Z786 79),(R Z4852 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5752,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u104 Z2897 104),(R Z6827 u92 92),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u22 Z261 22),Z4032,Z7850,(R u22 Z261 22)⟩,⟨Z1168,Z5009,Z1168,Z1168⟩,⟨(R (R Z2212 u44 44) u47 47),Z6080,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z3095 u44 44),Z6992,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z463,(R (R Z4396 u90 90) u106 106),Z463,Z463⟩,⟨Z1401,Z5186,Z1401,Z1401⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6270,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3255 127),(R Z7164 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4656 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1733 u38 38),(R (R Z5559 u90 90) u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2671 u20 20),Z6628,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3498,Z7297,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R Z7743 u44 44),(R u1 Z104 1)⟩,⟨(R Z938 u20 20),Z4897,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1990,(R Z5844 u106 106),Z1990,Z1990⟩,⟨(R u113 Z2946 113),(R Z6875 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4104,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,Z5054,Z1274,Z1274⟩,⟨Z2277,(R Z6122 u92 92),Z2277,Z2277⟩,⟨Z3124,(R Z7030 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R Z507 u106 106),Z4452,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1494 u94 94),Z5442,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2530 113),Z6334,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7192 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4737 u90 90),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1800,(R Z5586 u90 90),Z1800,Z1800⟩,⟨(R u49 Z2719 49),Z6710,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3585,Z7414,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3661,Z7486,(R u1 Z7 1)⟩,⟨(R u15 Z736 15),Z4762,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1853,(R Z5665 u106 106),Z1853,Z1853⟩,⟨(R Z2801 u86 86),(R Z6751 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z165 u20 20),Z3874,Z7783,(R Z165 u20 20)⟩,⟨Z1069,(R Z4959 u106 106),Z1069,Z1069⟩,⟨Z2087,Z5966,Z2087,Z2087⟩,⟨Z2992,(R Z6907 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u104 Z383 104),Z4186,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1302,(R Z5113 u90 90),Z1302,Z1302⟩,⟨Z2338,(R (R Z6188 u82 82) u92 92),Z2338,Z2338⟩,⟨Z3194,(R Z7095 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),Z4516,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u30 Z1516 30),(R Z5509 u90 90),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2568 113),(R Z6480 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,(R (R Z7237 u82 82) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,Z7632,(R u65 Z28 65)⟩,⟨(R u79 Z757 79),(R (R Z4819 u90 90) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1893 u38 38),(R Z5732 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,Z6791,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z213 1),Z3980,(R Z7835 u44 44),(R u1 Z213 1)⟩,⟨Z1129,Z4983,Z1129,Z1129⟩,⟨Z2153,(R Z6036 u82 82),Z2153,Z2153⟩,⟨(R u127 Z3056 127),Z6942,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4365,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1381,Z5152,Z1381,Z1381⟩,⟨(R Z2373 u38 38),(R Z6228 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3234 63),Z7134,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z606,Z4581,Z606,Z606⟩,⟨(R u88 Z1652 88),(R (R Z5535 u90 90) u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2632 113),Z6564,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,(R Z7279 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R Z7677 u92 92),(R u65 Z62 65)⟩,⟨(R u79 Z792 79),Z4857,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5771 u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6844,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u102 Z286 102),Z4052,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5014 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2219,Z6090,Z2219,Z2219⟩,⟨Z3100,Z6999,Z3100,Z3100⟩⟩,⟨⟨Z475,(R Z4412 u90 90),Z475,Z475⟩,⟨Z1410,(R Z5418 u90 90),Z1410,Z1410⟩,⟨(R u49 Z2515 49),Z6278,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),Z7168,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4676,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1737 u38 38),(R (R Z5567 u90 90) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u84 Z2683 84),Z6668,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3517,(R Z7327 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7755,(R u65 Z118 65)⟩,⟨(R u84 Z949 84),(R Z4907 u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z2006 104),(R Z5851 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),Z6879,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4132,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),Z5091,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6136,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u63 Z3137 63),Z7035,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4470,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1499,Z5456,Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6346,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R (R Z7197 u44 44) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z706,Z4741,Z706,Z706⟩,⟨Z1813,Z5605,Z1813,Z1813⟩,⟨(R u113 Z2733 113),Z6716,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,(R Z7432 u92 92),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,(R (R Z7573 u44 44) u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z744 79),Z4767,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1857 104),Z5686,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2814 63),(R (R Z6759 u44 44) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z176,Z3881,(R Z7790 u44 44),Z176⟩,⟨(R Z1074 u86 86),(R Z4967 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2108,(R Z5984 u92 92),Z2108,Z2108⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6912 u44 44) u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u88 Z391 88),Z4320,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u30 Z1306 30),Z5124,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2344,(R Z6200 u82 82),Z2344,Z2344⟩,⟨Z3208,Z7106,Z3208,Z3208⟩⟩,⟨⟨Z568,Z4532,Z568,Z568⟩,⟨(R u30 (R u22 Z1520 22) 30),(R Z5518 u90 90),(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R u113 Z2573 113),(R Z6492 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,(R (R Z7252 u44 44) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R Z7648 u92 92),(R u65 Z34 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4824 u90 90),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1900 102),(R Z5737 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6813 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z4002,Z7841,(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),Z4990,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2157 u44 44),Z6050,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3063 127),(R Z6959 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4374 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1389 u92 92),Z5166,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2394 102),Z6244,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7143,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z614 u92 92),Z4628,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5540 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z6580,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R (R Z7285 u44 44) u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R (R Z7681 u44 44) u92 92),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4867,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5786,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2912,Z6852,Z2912,Z2912⟩⟩,⟨⟨Z300,Z4076,Z300,Z300⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5034,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2230,Z6100,Z2230,Z2230⟩,⟨Z3111,Z7007,Z3111,Z3111⟩⟩,⟨⟨Z481,(R Z4420 u90 90),Z481,Z481⟩,⟨(R Z1420 u20 20),(R Z5423 u90 90),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2520 49),Z6288,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3265 63),Z7172,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4700,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,(R Z5572 u90 90),Z1765,Z1765⟩,⟨(R u84 Z2691 84),(R Z6676 u44 44),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3543,Z7361,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R Z7759 u44 44),(R u65 Z129 65)⟩,⟨(R u84 Z953 84),Z4913,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2029,Z5872,Z2029,Z2029⟩,⟨Z2968,(R Z6884 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z346 79),Z4142,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1290,Z5099,Z1290,Z1290⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6152 u44 44),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u127 Z3151 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4482,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u30 Z1504 30),Z5462,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2540 113),Z6416,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R Z7201 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z715,Z4746,Z715,Z715⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨(R u113 Z2744 113),Z6728,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,Z7450,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z7592 u44 44),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R Z4806 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1861 104),(R Z5710 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u127 Z2834 127),Z6764,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u84 Z183 84),Z3886,Z7794,(R u84 Z183 84)⟩,⟨(R u22 Z1083 22),(R (R Z4972 u90 90) u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2134 u106 106),Z5996,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,(R Z6916 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4328,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1343,Z5137,Z1343,Z1343⟩,⟨(R u48 Z2349 48),(R (R Z6214 u44 44) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3220,(R Z7114 u92 92),Z3220,Z3220⟩⟩,⟨⟨(R Z588 u44 44),Z4546,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5522 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),Z6540,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,(R Z7256 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R (R Z7655 u44 44) u92 92),(R u1 Z38 1)⟩,⟨(R u15 Z766 15),Z4838,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z5745,Z1923,Z1923⟩,⟨(R u104 Z2888 104),(R Z6820 u92 92),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z238 65),Z4012,(R Z7846 u44 44),(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),Z5004,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,⟨Z3082,(R (R Z6977 u44 44) u92 92),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z449 65),(R Z4379 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,(R Z5176 u106 106),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6256,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z7159,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z618,Z4648,Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5546 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2653,Z6596,Z2653,Z2653⟩,⟨Z3489,(R Z7290 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R Z7736 u44 44),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4886 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1970 102),(R Z5820 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2929 49),(R Z6869 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4092,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1247,(R Z5040 u106 106),Z1247,Z1247⟩,⟨Z2238,Z6108,Z2238,Z2238⟩,⟨(R Z3120 u92 92),Z7026,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z485,Z4428,Z485,Z485⟩,⟨Z1464,(R Z5429 u90 90),Z1464,Z1464⟩,⟨(R u113 Z2526 113),Z6310,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7183 u44 44) u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z686,Z4728,Z686,Z686⟩,⟨Z1789,(R Z5579 u90 90),Z1789,Z1789⟩,⟨(R u49 Z2706 49),Z6696,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3560,(R Z7388 u44 44),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z146,Z3860,Z7763,Z146⟩,⟨(R u84 Z1006 84),Z4918,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2062 104),Z5922,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2979,Z6895,Z2979,Z2979⟩⟩,⟨⟨Z364,Z4160,Z364,Z364⟩,⟨(R u30 Z1294 30),(R Z5103 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2303,Z6168,Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R Z7049 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4492,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u30 (R u22 Z1508 22) 30),Z5472,(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R u49 Z2544 49),Z6434,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R (R Z7222 u44 44) u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z721 u94 94),Z4753,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1834,Z5650,Z1834,Z1834⟩,⟨(R u22 Z2766 22),Z6738,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3639,Z7458,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R Z7481 u44 44),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),Z4758,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1850 104),Z5658,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2790,Z6745,Z2790,Z2790⟩⟩,⟨⟨(R Z162 u20 20),Z3866,Z7768,(R Z162 u20 20)⟩,⟨Z1049,Z4955,Z1049,Z1049⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨Z2989,(R Z6902 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4172,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u30 Z1299 30),(R Z5109 u90 90),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2318 u47 47),(R Z6182 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3175,Z7067,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),Z4508,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u30 Z1513 30),Z5506,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2549 49),(R Z6472 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R (R (R Z7233 u44 44) u82 82) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3703,Z7622,(R u65 Z25 65)⟩,⟨(R u79 Z753 79),(R Z4815 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,Z5729,Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z6784,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z194,(R Z3946 u106 106),Z7813,Z194⟩,⟨(R u30 (R u22 Z1094 22) 30),(R Z4978 u90 90),(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨Z2144,Z6028,Z2144,Z2144⟩,⟨(R u127 Z3049 127),Z6937,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4352,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,Z5146,Z1364,Z1364⟩,⟨(R u48 Z2360 48),(R Z6224 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3228 u94 94),Z7131,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z600,Z4568,Z600,Z600⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5531 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z6556,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,(R (R Z7267 u44 44) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R Z7663 u92 92),(R u1 Z43 1)⟩,⟨(R u79 Z787 79),Z4853,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1956 102),Z5763,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u88 Z2898 88),(R Z6828 u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z269 u38 38),Z4040,Z7851,(R Z269 u38 38)⟩,⟨Z1181,Z5010,Z1181,Z1181⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6082 u44 44),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R Z3096 u44 44),Z6995,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z466,(R Z4400 u90 90),Z466,Z466⟩,⟨Z1404,Z5190,Z1404,Z1404⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6272,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3256 127),(R Z7165 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4664 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1734 u38 38),(R Z5563 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2678,(R Z6653 u44 44),Z2678,Z2678⟩,⟨Z3500,Z7298,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,Z7744,(R u65 Z115 65)⟩,⟨(R Z940 u20 20),Z4901,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5845 u106 106),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2947 113),(R Z6876 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4112,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,Z5055,Z1280,Z1280⟩,⟨Z2278,(R Z6124 u92 92),Z2278,Z2278⟩,⟨(R u63 Z3127 63),Z7032,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4460,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1495 u94 94),(R Z5447 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2531 113),Z6338,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R Z7193 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z693,Z4738,Z693,Z693⟩,⟨Z1808,Z5598,Z1808,Z1808⟩,⟨(R u113 Z2727 113),Z6712,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3586,(R Z7418 u44 44),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3663,Z7488,(R u1 Z8 1)⟩,⟨(R (R u15 Z741 15) u47 47),Z4763,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1854,Z5669,Z1854,Z1854⟩,⟨Z2806,(R (R Z6752 u82 82) u92 92),Z2806,Z2806⟩⟩,⟨⟨(R Z167 u20 20),Z3875,(R Z7787 u44 44),(R Z167 u20 20)⟩,⟨(R Z1070 u86 86),Z4964,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2089,Z5968,Z2089,Z2089⟩,⟨Z3002,(R Z6908 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u104 Z386 104),Z4188,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1303,(R Z5114 u90 90),Z1303,Z1303⟩,⟨Z2340,(R Z6194 u82 82),Z2340,Z2340⟩,⟨(R u30 Z3195 30),Z7097,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4522,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u30 (R u22 Z1517 22) 30),(R Z5510 u90 90),(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R u113 Z2569 113),(R Z6486 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3353,(R Z7248 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R Z7643 u92 92),(R u65 Z30 65)⟩,⟨Z758,(R Z4820 u90 90),Z758,Z758⟩,⟨(R Z1894 u38 38),(R Z5733 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,(R Z6806 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z221 65),Z3992,(R Z7836 u44 44),(R u65 Z221 65)⟩,⟨(R Z1150 u24 24),(R Z4984 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2154,Z6038,Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z6943,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4367,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,Z5154,Z1382,Z1382⟩,⟨(R u102 Z2382 102),(R Z6230 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3237 63),Z7136,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z609,Z4583,Z609,Z609⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z5536 u90 90),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u113 Z2633 113),Z6566,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3439,(R Z7282 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R (R Z7678 u44 44) u92 92),(R u65 Z63 65)⟩,⟨(R Z810 u112 112),Z4858,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5772 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u88 Z2903 88),Z6846,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u102 Z288 102),Z4064,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u88 Z1217 88),Z5018,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2223,Z6092,Z2223,Z2223⟩,⟨Z3105,Z7000,Z3105,Z3105⟩⟩,⟨⟨Z477,(R Z4414 u90 90),Z477,Z477⟩,⟨Z1413,(R Z5419 u90 90),Z1413,Z1413⟩,⟨(R u49 Z2516 49),Z6280,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3260 127),Z7169,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4684,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1750 102),(R (R Z5569 u90 90) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2684,Z6670,Z2684,Z2684⟩,⟨Z3536,(R (R Z7338 u44 44) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,Z7756,(R u65 Z126 65)⟩,⟨(R u84 Z950 84),Z4908,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2007 104),(R Z5852 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),Z6880,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4134 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),Z5092,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6140,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3138 63),Z7036,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z512,Z4472,Z512,Z512⟩,⟨(R u30 Z1501 30),(R Z5457 u106 106),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2535 113),(R Z6404 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),(R Z7198 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z708,Z4743,Z708,Z708⟩,⟨Z1814,Z5606,Z1814,Z1814⟩,⟨(R u113 Z2738 113),Z6721,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,(R Z7433 u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R Z7574 u92 92),(R u1 Z15 1)⟩,⟨(R u79 Z745 79),(R Z4799 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1858,(R Z5690 u106 106),Z1858,Z1858⟩,⟨(R u63 Z2815 63),(R Z6761 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u84 Z177 84),Z3882,Z7791,(R u84 Z177 84)⟩,⟨Z1075,(R Z4968 u90 90),Z1075,Z1075⟩,⟨(R Z2130 u106 106),Z5990,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6913 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u104 Z392 104),Z4322,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u30 Z1307 30),Z5125,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2345,(R Z6204 u82 82),Z2345,Z2345⟩,⟨Z3209,(R Z7108 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z577,Z4536,Z577,Z577⟩,⟨Z1553,(R Z5519 u90 90),Z1553,Z1553⟩,⟨(R u113 Z2575 113),Z6534,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R Z7253 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3724,(R Z7649 u92 92),Z35⟩,⟨(R u15 Z763 15),(R Z4825 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1901 102),Z5740,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6815,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z4004,(R Z7843 u44 44),(R u65 Z232 65)⟩,⟨Z1155,Z4991,Z1155,Z1155⟩,⟨(R Z2158 u44 44),Z6052,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3071,(R Z6966 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),(R Z4376 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1390 u92 92),Z5169,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6246 u92 92),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3248 127),Z7144,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z615 u92 92),Z4632,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5541 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R Z6584 u44 44),Z2645,Z2645⟩,⟨Z3465,(R (R Z7286 u44 44) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3769,(R Z7684 u92 92),(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4881,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1967 102),Z5787,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2920 49),Z6854,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z302 15),Z4078,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5035,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2235,(R Z6102 u82 82),Z2235,Z2235⟩,⟨Z3114,Z7008,Z3114,Z3114⟩⟩,⟨⟨Z482,Z4422,Z482,Z482⟩,⟨Z1447,(R (R Z5424 u90 90) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2521 49),Z6290,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3266 63),(R Z7173 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4704,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1770,(R Z5574 u90 90),Z1770,Z1770⟩,⟨(R u84 Z2693 84),(R Z6682 u44 44),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3553,(R Z7365 u44 44),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R Z7760 u44 44),(R u65 Z130 65)⟩,⟨Z969,(R Z4914 u106 106),Z969,Z969⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5874,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2971,Z6886,Z2971,Z2971⟩⟩,⟨⟨Z349,Z4144,Z349,Z349⟩,⟨Z1291,Z5100,Z1291,Z1291⟩,⟨Z2295,Z6156,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z7043 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4484,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u30 (R u22 Z1505 22) 30),Z5463,(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨Z2541,Z6418,Z2541,Z2541⟩,⟨Z3318,(R (R Z7215 u82 82) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z718 u94 94),Z4748,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1821,Z5630,Z1821,Z1821⟩,⟨(R u113 Z2745 113),Z6729,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,Z7451,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,Z7594,(R u65 Z21 65)⟩,⟨(R u79 Z749 79),Z4811,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1862 104),Z5714,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u127 Z2837 127),Z6773,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u84 Z184 84),Z3902,Z7795,(R u84 Z184 84)⟩,⟨(R u30 (R u22 Z1084 22) 30),(R Z4973 u90 90),(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨Z2135,Z6000,Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6917,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z397 104),Z4332,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1344,Z5138,Z1344,Z1344⟩,⟨(R u48 Z2351 48),(R (R Z6216 u44 44) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3224,(R Z7116 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R Z590 u44 44),Z4548,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5524 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z6546,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R (R Z7260 u44 44) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,(R Z7656 u92 92),(R u1 Z39 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4847,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5746,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u88 Z2889 88),(R (R Z6824 u44 44) u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z239 65),Z4020,(R Z7847 u44 44),(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),(R Z5005 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2203,Z6064,Z2203,Z2203⟩,⟨Z3086,(R Z6978 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),(R Z4380 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1397,(R Z5177 u106 106),Z1397,Z1397⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z6258,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3252 127),Z7160,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4652 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5548 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,Z6600,Z2664,Z2664⟩,⟨Z3493,(R Z7291 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,Z7737,(R u1 Z91 1)⟩,⟨(R u22 Z882 22),(R Z4887 u106 106),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u102 Z1975 102),Z5837,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2932 49),Z6870,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4096 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1259,(R Z5041 u106 106),Z1259,Z1259⟩,⟨Z2240,Z6110,Z2240,Z2240⟩,⟨(R Z3121 u92 92),(R Z7027 u44 44),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z486,Z4432,Z486,Z486⟩,⟨Z1490,(R Z5430 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6316,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R Z7186 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u30 Z688 30),Z4732,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1796,(R Z5580 u90 90),Z1796,Z1796⟩,⟨(R u49 Z2707 49),Z6700,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,(R Z7389 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z150,Z3861,Z7764,Z150⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4919,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5930,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2981,(R Z6896 u44 44),Z2981,Z2981⟩⟩,⟨⟨(R Z374 u24 24),(R Z4162 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u30 Z1295 30),(R Z5104 u90 90),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2304,(R Z6170 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R Z7051 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4494,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u30 (R u22 Z1509 22) 30),(R Z5488 u106 106),(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R u49 Z2545 49),Z6442,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z7225 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R Z722 u94 94),(R Z4754 u90 90),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5652,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u22 Z2768 22),Z6739,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3641,Z7459,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7484,(R u1 Z5 1)⟩,⟨(R u15 Z732 15),Z4760,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1851 104),Z5660,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u102 Z2793 102),Z6746,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z163,Z3868,(R Z7771 u44 44),Z163⟩,⟨Z1063,Z4956,Z1063,Z1063⟩,⟨Z2084,(R Z5962 u82 82),Z2084,Z2084⟩,⟨Z2990,(R Z6904 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4180,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u30 Z1300 30),(R Z5110 u90 90),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2319 u47 47),(R Z6184 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3177,(R Z7070 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),Z4510,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u30 (R u22 Z1514 22) 30),Z5507,(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R u49 Z2550 49),(R (R Z6474 u44 44) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3335,(R (R Z7234 u82 82) u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,(R Z7624 u44 44),(R u65 Z26 65)⟩,⟨(R u79 Z754 79),(R Z4816 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1885,Z5730,Z1885,Z1885⟩,⟨(R u127 Z2850 127),(R Z6788 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3954,(R Z7833 u44 44),(R u1 Z201 1)⟩,⟨(R u22 Z1095 22),Z4980,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2145,Z6032,Z2145,Z2145⟩,⟨(R u127 Z3050 127),Z6940,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4360,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,Z5147,Z1366,Z1366⟩,⟨(R u48 Z2361 48),(R Z6225 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3229 u94 94),(R Z7132 u44 44),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z602,Z4572,Z602,Z602⟩,⟨Z1606,(R Z5532 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2623 113),Z6558,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,(R Z7270 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R (R Z7673 u44 44) u92 92),(R u1 Z44 1)⟩,⟨(R u79 Z789 79),Z4854,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1960 102),Z5766,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u104 Z2899 104),Z6842,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u102 Z277 102),Z4044,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5011,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2217,(R Z6084 u44 44),Z2217,Z2217⟩,⟨(R Z3097 u44 44),(R Z6996 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z471,(R Z4401 u90 90),Z471,Z471⟩,⟨Z1406,Z5191,Z1406,Z1406⟩,⟨(R u49 Z2509 49),(R Z6274 u44 44),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R Z7166 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4668 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1735 u38 38),(R Z5564 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2681,(R Z6656 u44 44),Z2681,Z2681⟩,⟨Z3505,(R Z7302 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,Z7747,(R u65 Z116 65)⟩,⟨(R Z941 u20 20),Z4903,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5846 u106 106),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2952 113),(R Z6877 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4116,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),Z5056,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2288,Z6130,Z2288,Z2288⟩,⟨(R u63 Z3128 63),Z7033,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4464,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1496 u94 94),Z5452,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2532 113),Z6342,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7194 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z702,Z4739,Z702,Z702⟩,⟨Z1809,Z5600,Z1809,Z1809⟩,⟨(R u113 Z2731 113),Z6713,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,(R Z7424 u92 92),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R Z7568 u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4765,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1855 104),Z5670,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 Z2808 63),(R Z6754 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z172,Z3878,(R Z7788 u44 44),Z172⟩,⟨(R Z1071 u86 86),Z4965,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2104,Z5970,Z2104,Z2104⟩,⟨(R Z3012 u106 106),(R Z6909 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4314 u90 90),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1304,Z5116,Z1304,Z1304⟩,⟨Z2342,(R Z6196 u82 82),Z2342,Z2342⟩,⟨(R u30 Z3196 30),Z7101,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨Z562,Z4524,Z562,Z562⟩,⟨(R u30 (R u22 Z1518 22) 30),(R Z5511 u90 90),(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨(R u113 Z2570 113),(R Z6488 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3357,(R Z7249 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7646 u92 92),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R Z4821 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),(R Z5735 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2880 u40 40),Z6808,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3996 u90 90),Z7837,(R u65 Z225 65)⟩,⟨(R Z1151 u24 24),Z4988,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2155,Z6040,Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z6944,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4368,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,Z5155,Z1387,Z1387⟩,⟨(R u102 Z2383 102),(R Z6232 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3238 63),Z7141,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4584,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1659,(R Z5537 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2634 113),Z6568,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R (R Z7283 u44 44) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R (R Z7679 u44 44) u92 92),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4865,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5773 u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6847,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4068 u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5019,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2224,Z6094,Z2224,Z2224⟩,⟨Z3108,(R Z7004 u44 44),Z3108,Z3108⟩⟩,⟨⟨Z478,(R Z4416 u90 90),Z478,Z478⟩,⟨(R Z1416 u20 20),(R Z5420 u90 90),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u49 Z2517 49),Z6282,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3261 127),Z7170,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4688,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1757 102),(R (R Z5570 u90 90) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u84 Z2688 84),Z6672,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3540,Z7356,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,Z7757,(R u65 Z127 65)⟩,⟨(R u84 Z951 84),Z4910,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2009 104),Z5867,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),Z6881,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4136 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,Z5094,Z1287,Z1287⟩,⟨(R Z2292 u106 106),Z6146,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3140 63),(R Z7038 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4474,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u30 (R u22 Z1502 22) 30),Z5458,(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R u113 Z2537 113),Z6410,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R Z7199 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z710,(R Z4744 u106 106),Z710,Z710⟩,⟨Z1815,Z5607,Z1815,Z1815⟩,⟨(R u113 Z2739 113),Z6722,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,Z7444,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R Z7577 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z746 79),Z4801,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1859,Z5705,Z1859,Z1859⟩,⟨(R u63 Z2820 63),(R Z6762 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u84 Z181 84),Z3884,Z7792,(R u84 Z181 84)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R Z4969 u90 90),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨(R Z2131 u106 106),Z5992,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6914 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u88 Z393 88),Z4324,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1308,Z5127,Z1308,Z1308⟩,⟨Z2347,(R Z6210 u82 82),Z2347,Z2347⟩,⟨Z3214,(R Z7112 u92 92),Z3214,Z3214⟩⟩,⟨⟨Z579,Z4542,Z579,Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5520 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2593 u82 82),Z6536,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3392,(R Z7254 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7650 u92 92),(R u1 Z36 1)⟩,⟨(R u15 Z764 15),Z4827,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1905 102),Z5741,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6817,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z4006,(R Z7844 u44 44),(R u65 Z233 65)⟩,⟨(R u88 Z1156 88),(R Z4995 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2159 u44 44),(R Z6054 u92 92),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3073,Z6970,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z446 65),(R Z4377 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1392 u92 92),(R Z5173 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6248 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z7151,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z616 u92 92),Z4640,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5544 u90 90) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z6588,Z2647,Z2647⟩,⟨Z3467,(R Z7288 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R Z7685 u92 92),Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z4882,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1968 102),Z5788,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2921 49),Z6855,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4080,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1235,(R Z5037 u106 106),Z1235,Z1235⟩,⟨Z2236,(R Z6104 u82 82),Z2236,Z2236⟩,⟨Z3118,(R Z7011 u44 44),Z3118,Z3118⟩⟩,⟨⟨Z483,Z4424,Z483,Z483⟩,⟨(R u30 Z1452 30),(R Z5426 u90 90),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2524 49),Z6292,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7176 u82 82) u92 92),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z671,Z4708,Z671,Z671⟩,⟨Z1782,(R Z5576 u90 90),Z1782,Z1782⟩,⟨Z2694,(R Z6684 u44 44),Z2694,Z2694⟩,⟨Z3555,(R Z7383 u44 44),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z139,Z3854,(R Z7761 u44 44),Z139⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4915,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5882,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2977,(R Z6889 u92 92),Z2977,Z2977⟩⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,⟨Z1292,Z5101,Z1292,Z1292⟩,⟨Z2300,Z6164,Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R Z7047 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4488 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u30 Z1506 30),(R Z5466 u106 106),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u49 Z2542 49),Z6428,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,(R Z7217 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z719,Z4749,Z719,Z719⟩,⟨Z1822,(R Z5635 u106 106),Z1822,Z1822⟩,⟨Z2750,Z6730,Z2750,Z2750⟩,⟨Z3635,Z7452,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R Z7600 u44 44),(R u65 Z22 65)⟩,⟨(R u79 Z750 79),Z4812,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1863 104),Z5715,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2840 127),(R Z6774 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z185,(R Z3918 u90 90),Z7804,Z185⟩,⟨(R u30 (R u22 Z1085 22) 30),(R Z4974 u90 90),(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨Z2141,Z6008,Z2141,Z2141⟩,⟨(R u63 Z3025 63),Z6930,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4340,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1345,Z5140,Z1345,Z1345⟩,⟨(R u48 Z2352 48),(R Z6218 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3225 u94 94),(R Z7117 u92 92),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z591 u44 44),Z4550,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5525 u90 90) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),Z6548,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R Z7262 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R Z7657 u92 92),(R u1 Z40 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4849,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5750,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u88 Z2892 88),(R Z6825 u92 92),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z244,(R Z4024 u106 106),(R Z7848 u44 44),Z244⟩,⟨(R u88 Z1162 88),Z5006,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6068,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R Z3092 u44 44),(R Z6980 u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4384 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1398,Z5184,Z1398,Z1398⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z6260,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3253 127),Z7162,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4653 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5549 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2669 u20 20),Z6608,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3495,(R Z7292 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,Z7739,(R u1 Z92 1)⟩,⟨(R Z888 u20 20),(R Z4888 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1977,(R Z5838 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z6873,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4098,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1260,Z5044,Z1260,Z1260⟩,⟨Z2241,Z6118,Z2241,Z2241⟩,⟨(R Z3122 u92 92),(R Z7028 u44 44),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z496,Z4440,Z496,Z496⟩,⟨Z1491,Z5432,Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6326,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7189 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z689,Z4733,Z689,Z689⟩,⟨Z1797,(R Z5584 u90 90),Z1797,Z1797⟩,⟨(R u49 Z2712 49),Z6702,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3575,(R Z7390 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z152,Z3862,Z7765,Z152⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4920,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5934 u44 44),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2984,Z6899,Z2984,Z2984⟩⟩,⟨⟨(R Z375 u40 40),(R Z4164 u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1296,(R Z5105 u90 90),Z1296,Z1296⟩,⟨Z2312,(R Z6172 u82 82),Z2312,Z2312⟩,⟨(R u127 Z3164 127),(R Z7052 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4496,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u30 Z1510 30),(R Z5491 u106 106),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2546 49),Z6448,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z7226 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R Z723 u94 94),Z4755,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u104 Z1845 104),Z5653,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2774 u38 38),Z6742,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3642,(R Z7474 u44 44),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3654,Z7485,(R u1 Z6 1)⟩,⟨(R u15 Z735 15),(R Z4761 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1852,Z5662,Z1852,Z1852⟩,⟨(R u102 Z2796 102),(R Z6749 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z164 u20 20),Z3869,(R Z7782 u44 44),(R Z164 u20 20)⟩,⟨Z1064,Z4958,Z1064,Z1064⟩,⟨Z2086,(R Z5964 u82 82),Z2086,Z2086⟩,⟨Z2991,(R (R Z6905 u82 82) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u88 Z382 88),Z4184,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u30 Z1301 30),(R Z5112 u90 90),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2327,(R (R Z6186 u82 82) u92 92),Z2327,Z2327⟩,⟨Z3189,Z7080,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z555 79),Z4512,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u30 (R u22 Z1515 22) 30),Z5508,(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u49 Z2551 49),(R (R Z6476 u44 44) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3351,(R (R Z7236 u82 82) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,(R Z7626 u44 44),(R u65 Z27 65)⟩,⟨(R u79 Z755 79),(R Z4818 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1887,Z5731,Z1887,Z1887⟩,⟨(R u127 Z2852 127),Z6790,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3976,(R Z7834 u44 44),(R u1 Z207 1)⟩,⟨(R u30 (R u22 Z1096 22) 30),Z4981,(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨Z2146,(R Z6034 u82 82),Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R Z6941 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4364,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1367,(R Z5150 u106 106),Z1367,Z1367⟩,⟨(R u48 Z2364 48),(R Z6226 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3233 63),Z7133,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z604,Z4580,Z604,Z604⟩,⟨(R Z1631 u24 24),(R Z5534 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2624 113),Z6562,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3436,(R (R Z7278 u44 44) u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R Z7674 u92 92),(R u1 Z45 1)⟩,⟨(R u79 Z790 79),Z4856,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5769 u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u88 Z2900 88),(R Z6843 u44 44),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u102 Z282 102),Z4048,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5013,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2218,Z6088,Z2218,Z2218⟩,⟨Z3099,Z6998,Z3099,Z3099⟩⟩,⟨⟨Z472,(R Z4404 u90 90),Z472,Z472⟩,⟨Z1407,Z5192,Z1407,Z1407⟩,⟨(R u49 Z2514 49),(R Z6276 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),Z7167,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4672 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1736,(R Z5565 u90 90),Z1736,Z1736⟩,⟨(R u84 Z2682 84),Z6660,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3506,Z7305,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R Z7754 u44 44),(R u65 Z117 65)⟩,⟨(R u84 Z948 84),Z4906,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2004 104),(R Z5850 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),Z6878,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4120,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),(R Z5088 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6132,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3136 63),Z7034,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4468,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1497 u94 94),Z5454,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2533 113),Z6344,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R Z7196 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z704,Z4740,Z704,Z704⟩,⟨Z1812,(R Z5601 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2732 113),(R Z6714 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R (R Z7429 u44 44) u92 92),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3666,(R Z7569 u92 92),(R u1 Z10 1)⟩,⟨(R u79 Z743 79),Z4766,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1856 104),Z5671,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2811 63),(R Z6755 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u84 Z175 84),Z3880,(R Z7789 u44 44),(R u84 Z175 84)⟩,⟨(R Z1072 u86 86),(R Z4966 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2107,Z5978,Z2107,Z2107⟩,⟨(R Z3013 u90 90),(R Z6911 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z390,(R Z4316 u90 90),Z390,Z390⟩,⟨(R u30 Z1305 30),(R Z5120 u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2343,(R Z6198 u82 82),Z2343,Z2343⟩,⟨Z3198,(R Z7102 u44 44),Z3198,Z3198⟩⟩,⟨⟨Z565,(R Z4528 u106 106),Z565,Z565⟩,⟨(R u30 Z1519 30),(R (R Z5514 u90 90) u106 106),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2572 113),(R Z6490 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,(R Z7251 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R (R Z7647 u44 44) u92 92),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R Z4823 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),(R Z5736 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6809,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z4000,Z7839,(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),Z4989,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2156,Z6042,Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z6945,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4372 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1388 u92 92),Z5156,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2384,Z6242,Z2384,Z2384⟩,⟨(R u63 Z3241 63),Z7142,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z613,(R Z4624 u106 106),Z613,Z613⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5539 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z6572,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,(R (R Z7284 u44 44) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R (R Z7680 u44 44) u92 92),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4866,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5781,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6851 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z294 u86 86),Z4072,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5020,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,Z6098,Z2229,Z2229⟩,⟨Z3109,Z7006,Z3109,Z3109⟩⟩,⟨⟨Z480,(R Z4418 u90 90),Z480,Z480⟩,⟨(R Z1418 u20 20),(R Z5421 u90 90),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2518 49),Z6286,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z7171,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4692,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1762 u106 106),(R (R Z5571 u90 90) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2689 84),(R Z6673 u44 44),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3542,(R Z7357 u44 44),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3842,Z7758,(R u65 Z128 65)⟩,⟨(R u84 Z952 84),Z4911,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2010 104),Z5868,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2965,Z6882,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),Z4140,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u30 Z1289 30),(R Z5095 u106 106),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R Z2293 u112 112),Z6148,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3149,(R Z7040 u82 82),Z3149,Z3149⟩⟩,⟨⟨(R u15 Z518 15),Z4476,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u30 Z1503 30),Z5461,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2538 113),Z6412,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3316 u112 112),(R Z7200 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z712,Z4745,Z712,Z712⟩,⟨Z1817,Z5614,Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6726 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,(R Z7448 u44 44),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,Z7588,(R u65 Z19 65)⟩,⟨(R u79 Z747 79),Z4802,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1860,Z5709,Z1860,Z1860⟩,⟨(R u63 Z2826 63),(R Z6763 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z182,Z3885,Z7793,Z182⟩,⟨(R u22 Z1082 22),(R Z4971 u90 90),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2133 u106 106),Z5994,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6915 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u104 Z394 104),Z4326,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1341,Z5128,Z1341,Z1341⟩,⟨Z2348,(R Z6212 u82 82),Z2348,Z2348⟩,⟨Z3215,(R (R Z7113 u44 44) u92 92),Z3215,Z3215⟩⟩,⟨⟨(R Z587 u44 44),Z4544,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5521 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6538,Z2594,Z2594⟩,⟨Z3394,(R Z7255 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R Z7651 u92 92),(R u1 Z37 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4836,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u102 Z1906 102),Z5742,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2886,(R Z6819 u92 92),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z237 65),Z4008,(R Z7845 u44 44),(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),Z5002,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2162 u44 44),(R Z6056 u92 92),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3080,(R Z6972 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z447 65),(R Z4378 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R Z5175 u106 106),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6254,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7158 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z617 u92 92),Z4644,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5545 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,Z6590,Z2652,Z2652⟩,⟨Z3488,(R Z7289 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R Z7687 u92 92),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4884 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1969 102),(R Z5818 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2927 49),(R Z6858 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4084,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1236,(R Z5039 u106 106),Z1236,Z1236⟩,⟨Z2237,Z6106,Z2237,Z2237⟩,⟨(R Z3119 u92 92),(R Z7022 u44 44),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z484,Z4426,Z484,Z484⟩,⟨(R u30 Z1455 30),(R Z5428 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u113 Z2525 113),Z6298,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z7178 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z680,Z4724,Z680,Z680⟩,⟨Z1788,(R Z5578 u90 90),Z1788,Z1788⟩,⟨Z2700,(R Z6688 u44 44),Z2700,Z2700⟩,⟨Z3559,Z7387,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R Z7762 u44 44),Z141⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4916,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5918,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2978,Z6891,Z2978,Z2978⟩⟩,⟨⟨Z354,Z4148,Z354,Z354⟩,⟨(R u30 Z1293 30),(R Z5102 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2302,Z6166,Z2302,Z2302⟩,⟨(R u127 Z3154 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4490,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u30 Z1507 30),Z5471,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2543 49),(R Z6432 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R Z7218 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R Z720 u94 94),Z4750,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1828,(R Z5636 u106 106),Z1828,Z1828⟩,⟨Z2753,(R Z6731 u82 82),Z2753,Z2753⟩,⟨Z3637,(R Z7456 u44 44),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,Z7602,(R u65 Z23 65)⟩,⟨(R u79 Z751 79),(R Z4813 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1864,Z5716,Z1864,Z1864⟩,⟨(R u127 Z2846 127),Z6780,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z187 84),Z3926,(R Z7810 u44 44),(R u84 Z187 84)⟩,⟨(R u22 Z1086 22),(R Z4976 u90 90),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2142,(R Z6012 u44 44),Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R Z6934 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4344 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1350,(R Z5141 u106 106),Z1350,Z1350⟩,⟨Z2355,(R Z6220 u82 82),Z2355,Z2355⟩,⟨(R Z3226 u94 94),Z7128,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z593,Z4552,Z593,Z593⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5527 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6552 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z7263 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z7659 u92 92),(R u1 Z41 1)⟩,⟨(R u79 Z785 79),Z4851,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5751,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6826 u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z247,Z4028,Z7849,Z247⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨(R (R Z2211 u44 44) u47 47),Z6078,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R Z3094 u44 44),(R Z6981 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z459,(R Z4392 u90 90),Z459,Z459⟩,⟨Z1400,Z5185,Z1400,Z1400⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6264,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3254 127),(R Z7163 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4654 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1712,(R Z5550 u90 90),Z1712,Z1712⟩,⟨(R Z2670 u20 20),(R Z6612 u44 44),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3496,(R Z7295 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,Z7740,(R u1 Z103 1)⟩,⟨Z917,Z4896,Z917,Z917⟩,⟨Z1989,(R Z5840 u106 106),Z1989,Z1989⟩,⟨(R u113 Z2943 113),(R Z6874 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4100,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1273,Z5048,Z1273,Z1273⟩,⟨Z2276,Z6120,Z2276,Z2276⟩,⟨(R Z3123 u92 92),(R Z7029 u44 44),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4444 u106 106),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1493,Z5441,Z1493,Z1493⟩,⟨(R u113 Z2529 113),(R Z6330 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R (R Z7190 u82 82) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u30 Z690 30),Z4736,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1799,(R Z5585 u90 90),Z1799,Z1799⟩,⟨(R u49 Z2717 49),Z6704,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3578,Z7413,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z154,Z3863,Z7766,Z154⟩,⟨Z1023,(R Z4952 u90 90),Z1023,Z1023⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5954,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2986,Z6900,Z2986,Z2986⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4168,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1297,(R Z5107 u90 90),Z1297,Z1297⟩,⟨Z2313,(R Z6174 u82 82),Z2313,Z2313⟩,⟨(R u127 Z3165 127),Z7058,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4502,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u30 (R u22 Z1511 22) 30),(R Z5492 u106 106),(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R u49 Z2547 49),(R Z6456 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R (R Z7228 u82 82) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z727 15),Z4756,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1846,Z5655,Z1846,Z1846⟩,⟨Z2781,(R Z6743 u44 44),Z2781,Z2781⟩,⟨Z3644,Z7475,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33477 ok33477)

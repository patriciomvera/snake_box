import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29342 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 945863679390810150) (lf 155653)) (node (lf 1826959) (lf 9150512896649229615148) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 122608700391460) (lf 127008023109831) (lf 127008023109831)) (node (lf 7718199347) (lf 8117396129536604045320) (lf 7718199347) (lf 7718199347))) (node (node (lf 92368641532036) (lf 702640711539064848) (lf 909835981346619440) (lf 92368641532036)) (node (lf 58827831894059) (lf 117659958689846) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 97862910623792) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 9002776796880513089548) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940489) (lf 138546787024920) (lf 990899677141106756) (lf 9731940489)) (node (lf 31339638579221) (lf 860268901815189512) (lf 31339638579221) (lf 31339638579221)) (node (lf 120410684874907) (lf 990896933999181884) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 765693303735009300) (lf 3178773) (lf 3178773))) (node (node (lf 10537361555) (lf 1134999473396023336) (lf 10537361555) (lf 10537361555)) (node (lf 138001260044443) (lf 990896930777956364) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 630578717843881992) (lf 1925349) (lf 1925349)) (node (lf 3342663) (lf 93465468026916) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 92369915904040) (lf 93465468076074) (lf 1335443)) (node (lf 1466531) (lf 1008901980485484590) (lf 1466531) (lf 1466531)) (node (lf 7181393995) (lf 134153237332004) (lf 7181393995) (lf 7181393995)) (node (lf 112434676557187077582389332) (lf 9002902895471056437256) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7453250302387237781643) (lf 7822194185559232315408) (lf 7453331380370105925682) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 15033172040) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443416787) (lf 12818645040) (lf 16443416787) (lf 16443416787)) (node (lf 14020102025499227422780) (lf 7305739392490930634764) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14161207443) (lf 756690504137375772) (lf 14161207443) (lf 14161207443)) (node (lf 64325524299797) (lf 882780300131205128) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057749) (lf 990899676537126980) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490077) (lf 7231925398996240449556) (lf 3490077) (lf 3490077))) (node (node (lf 51129237020685) (lf 1008898681950765096) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 105013292957716) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258181) (lf 7231790284410349322248) (lf 7047258181) (lf 7047258181)) (node (lf 3227987) (lf 97863514603556) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10000375941) (lf 1335368) (lf 7305793452179133595690) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 1008906378532012084) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 182525104783372) (lf 122609103093798) (lf 182525104783372) (lf 182525104783372)) (node (lf 1135041812513980628) (lf 7453151215494289850380) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 95118293082253) (lf 119856431841296) (lf 8117450199120411656248) (lf 95118293082253)) (node (lf 26941189349415) (lf 963886874261880904) (lf 26941189349415) (lf 26941189349415)) (node (lf 9003002017000365523092) (lf 990896933328093234) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007711) (lf 882782499758440460) (lf 1007711) (lf 1007711))) (node (node (lf 117108525670533) (lf 102265050841116) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813337) (lf 1099000913752653832) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135030266232520916) (lf 1098987168514957382) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326247) (lf 7305793440084505690132) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638221) (lf 837764092583641132) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 909832138022010900) (lf 1564859) (lf 1564859)) (node (lf 16510673094) (lf 945830694041714696) (lf 16510673094) (lf 16510673094)) (node (lf 3375457) (lf 990899676335603748) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 116559171977288) (lf 945857082320945200) (lf 1122313)) (node (lf 57727112224777) (lf 123151745351732) (lf 57727112224777) (lf 57727112224777)) (node (lf 102157552558725185994768402) (lf 860290894329774122) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 76972793561100) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 92362466721816) (lf 8117459208518689669180) (lf 11745222795)) (node (lf 1466419) (lf 9150566958536455831630) (lf 1466419) (lf 1466419)) (node (lf 136354475983060) (lf 1004418177973239864) (lf 136354475983060) (lf 136354475983060)) (node (lf 3219847) (lf 846758097832935444) (lf 3219847) (lf 3219847))) (node (node (lf 14429905047) (lf 94569274638376) (lf 14429905047) (lf 14429905047)) (node (lf 16644513960) (lf 860288693293219852) (lf 16644513960) (lf 16644513960)) (node (lf 1585337444088922204) (lf 122609640210514) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3277113) (lf 1098959680724336660) (lf 3277113) (lf 3277113))) (node (node (lf 221207) (lf 11543314476) (lf 221207) (lf 221207)) (node (lf 116561454579844) (lf 105014769303588) (lf 116561454579844) (lf 116561454579844)) (node (lf 16846250155) (lf 765686710423339016) (lf 16846250155) (lf 16846250155)) (node (lf 3391851) (lf 134148204068900) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 990900775847247910) (lf 1106053)) (node (lf 6509830173) (lf 9150539918246993887276) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 111063492804644) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443662515) (lf 7305757404690416893960) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033287691) (lf 756683905725431824) (lf 945866977925742640) (lf 5033287691)) (node (lf 90068884478223274941366282) (lf 12482838586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995624981) (lf 107764957872176) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599003) (lf 891789696731316236) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 14227767320) (lf 8117513257211776352326) (lf 1204243)) (node (lf 64325524299827) (lf 74773166325768) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675162) (lf 1098981670956818492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326229) (lf 9002776801278559600660) (lf 3326229) (lf 3326229))) (node (node (lf 12550627475) (lf 102265856147496) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 76972794044428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 7305541231908302716936) (lf 1925351) (lf 1925351)) (node (lf 3195211) (lf 103358119936036) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 11544059948) (lf 9002812842170206535722) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 11677532206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416439435) (lf 14965669926) (lf 120410416439435) (lf 120410416439435)) (node (lf 112434676557187076642734132) (lf 945830695518486536) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1946263563) (lf 95667175669776) (lf 9002893911361545863218) (lf 1946263563)) (node (lf 24741897609229) (lf 123159127523406) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330785941) (lf 134155384815664) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105067245789) (lf 828739304229896204) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1220629) (lf 9297915703657241051164) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 1004413776705437704) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369941) (lf 122608700686404) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 6936804515414115024916) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280076) (lf 9298086847040151207976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 801722103908155412) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778560549) (lf 8117233999950018412552) (lf 6778560549) (lf 6778560549)) (node (lf 3375445) (lf 891813885987192868) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 13826023502) (lf 9002920928561263624234) (lf 1105927)) (node (lf 22542605918217) (lf 589876) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 120952655151142) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 9002677717688710758412) (lf 8121147479) (lf 8121147479))) (node (node (lf 774698310208405636) (lf 1008885487811231760) (lf 891813888269008952) (lf 774698310208405636)) (node (lf 104465350082702) (lf 1135023662652096584) (lf 104465350082702) (lf 104465350082702)) (node (lf 14430134471) (lf 97863514972210) (lf 14430134471) (lf 14430134471)) (node (lf 2056415) (lf 8117477196528920117260) (lf 2056415) (lf 2056415))) (node (node (lf 954848892909928580) (lf 138548935098396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136281) (lf 105012755988492) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135028616763703452) (lf 990902975072010314) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3309867) (lf 9002893894868871446548) (lf 3309867) (lf 3309867))) (node (node (lf 121506572181645) (lf 954857684640104492) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 945837291984273428) (lf 581699) (lf 581699)) (node (lf 13282128667113555558440) (lf 765686706262556680) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490145) (lf 945864778902454308) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133852274697) (lf 774698303697911824) (lf 882808885621522480) (lf 40133852274697)) (node (lf 57728185999369) (lf 1008919572671742004) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953392339) (lf 891817740988891178) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306077753) (lf 882782497342275596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892968591) (lf 783720896249823256) (lf 990895279094595644) (lf 13892968591)) (node (lf 92484965266054652776169490) (lf 9298167936022699835476) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16644833494) (lf 101162049855544) (lf 16644833494) (lf 16644833494)) (node (lf 3293443) (lf 945837291111481364) (lf 3293443) (lf 3293443))) (node (node (lf 31337759285257) (lf 7895981175048344272936) (lf 31337759285257) (lf 31337759285257)) (node (lf 32439015923739) (lf 882782499154460684) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585337444088922144) (lf 120959097700444) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3277117) (lf 107756703236132) (lf 3277117) (lf 3277117))) (node (node (lf 1319063) (lf 123156845821996) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 6375735332) (lf 1630279) (lf 1630279)) (node (lf 2072805) (lf 846751500763267080) (lf 2072805) (lf 2072805)) (node (lf 3277173) (lf 120952453464102) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1098993765584617510) (lf 1597573)) (node (lf 10805813393) (lf 8265123224305089069100) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 115455096930340) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846315699) (lf 846751503716155400) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403029131) (lf 756683907067609104) (lf 990907372917112880) (lf 10403029131)) (node (lf 102816082649227) (lf 1008908577555415098) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045637) (lf 108858027065392) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 76972793659404) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570224147) (lf 16912449560) (lf 945866979402203210) (lf 5570224147)) (node (lf 33538930286629) (lf 860280996443275272) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510321755) (lf 1004411581708681284) (lf 6510321755) (lf 6510321755)) (node (lf 3473689) (lf 882786895388868628) (lf 3473689) (lf 3473689))) (node (node (lf 14698373275) (lf 113260972589096) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 1099000914021089292) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 9002641686692668473352) (lf 1990891) (lf 1990891)) (node (lf 3457357) (lf 120952453464100) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 13087653934) (lf 8117396148228301717546) (lf 2483134469)) (node (lf 30239321546759) (lf 138550143057966) (lf 30239321546759) (lf 30239321546759)) (node (lf 1053962173196812426) (lf 122607894986790) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104933028069) (lf 1098953083654569992) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3020038157) (lf 1008885487811067920) (lf 9002920932959310135346) (lf 3020038157)) (node (lf 33538393350157) (lf 138552693194836) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832803989) (lf 1004406082942500914) (lf 14832803989) (lf 14832803989)) (node (lf 16980549821) (lf 7453331359479384997900) (lf 16980549821) (lf 16980549821))) (node (node (lf 29138736029701) (lf 7822194192156302082076) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802102669491) (lf 990866690986729480) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 909835982755938374) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227941) (lf 8117396136133673811988) (lf 3227941) (lf 3227941))) (node (node (lf 103914386186389) (lf 9150593959243499175976) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150198940) (lf 860290892853379092) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892455) (lf 765686706262540296) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 882808885621522468) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4764852231) (lf 14362894422) (lf 882803388063301680) (lf 4764852231)) (node (lf 57727649128487) (lf 14630469684) (lf 57727649128487) (lf 57727649128487)) (node (lf 1843407) (lf 14966128678) (lf 1843407) (lf 1843407)) (node (lf 16712130791) (lf 801717702841630732) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 9298167898639304491024) (lf 990893080071340088) (lf 1171471)) (node (lf 26941189365777) (lf 1135030259721961544) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430036119) (lf 860290895269298232) (lf 14430036119) (lf 14430036119)) (node (lf 1827007) (lf 9002956940865608237068) (lf 1827007) (lf 1827007))) (node (node (lf 1677910023) (lf 7896134290838605381660) (lf 1677910023) (lf 1677910023)) (node (lf 66524279021593) (lf 122604942049292) (lf 66524279021593) (lf 66524279021593)) (node (lf 778331) (lf 122609103339594) (lf 778331) (lf 778331)) (node (lf 3326257) (lf 7748542319452104507412) (lf 3326257) (lf 3326257))) (node (node (lf 8117288054694580748428) (lf 1135001672419278892) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 1004423673115541524) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 990866690986524680) (lf 1925227) (lf 1925227)) (node (lf 3260771) (lf 945866977925742628) (lf 3260771) (lf 3260771)))) (node (node (node (lf 79791760605864921497911300) (lf 9663873040) (lf 103361072824368) (lf 79791760605864921497911300)) (node (lf 12349415560) (lf 1135024762163740724) (lf 12349415560) (lf 12349415560)) (node (lf 120410819158163) (lf 945849386612178986) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710125199416) (lf 1098955282677284876) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10035172900632860393480) (lf 94562832187416) (lf 7748524331441874059332) (lf 10035172900632860393480)) (node (lf 133603213631667) (lf 14965792806) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694859) (lf 882808887433527356) (lf 67626072694859) (lf 67626072694859)) (node (lf 3211529) (lf 81367081992212) (lf 3211529) (lf 3211529))) (node (node (lf 10330428896601853558792) (lf 8264925063722461151272) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399648923) (lf 1004411577950584844) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 1098999263142862940) (lf 876645) (lf 876645)) (node (lf 3195205) (lf 6979633188) (lf 3195205) (lf 3195205))) (node (node (lf 1269911) (lf 981879282807144492) (lf 1269911) (lf 1269911)) (node (lf 56630687948871) (lf 105015708942372) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960495) (lf 74773770403848) (lf 7449960495) (lf 7449960495)) (node (lf 3375481) (lf 846774590507466790) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597575) (lf 1335320) (lf 846770192460939306) (lf 1597575)) (node (lf 319523) (lf 819750793317351470) (lf 319523) (lf 319523)) (node (lf 1477237857281687560) (lf 122610311200804) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 68727597867093) (lf 882780300735184904) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624270987) (lf 774698304234946576) (lf 134148204068912) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 13825065032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308438262509879316) (lf 115455096930352) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072701) (lf 8117369110137863028748) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 6346436651858344083484) (lf 990907373722501202) (lf 10403094675)) (node (lf 64325255864357) (lf 860285394489851912) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389369947) (lf 945863686705791044) (lf 8389369947) (lf 8389369947)) (node (lf 3375389) (lf 990873288056373268) (lf 3375389) (lf 3375389))) (node (node (lf 33537051025429) (lf 136350717116456) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 105013292875796) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 666607514862911496) (lf 1990819) (lf 1990819)) (node (lf 3457359) (lf 846774590507466788) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630814725) (lf 12215148598) (lf 7453331375972059414570) (lf 4630814725)) (node (lf 56628540203047) (lf 837769590141796404) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241738765) (lf 107758515421222) (lf 6241738765) (lf 6241738765)) (node (lf 9298276040563618513108) (lf 6789068428839538032652) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 95117487743115) (lf 8264979093723850162192) (lf 846777891995222072) (lf 95117487743115)) (node (lf 11611234445) (lf 136354475212896) (lf 11611234445) (lf 11611234445)) (node (lf 134705007206597) (lf 891817741525762098) (lf 134705007206597) (lf 134705007206597)) (node (lf 1056891) (lf 9002857861673805905932) (lf 1056891) (lf 1056891))) (node (node (lf 83418980840614172431630340) (lf 981870486713958428) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989974287310998) (lf 74773770788872) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 139103053766813) (lf 990900776048754758) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162407) (lf 7453331363877431509012) (lf 3162407) (lf 3162407))) (node (node (lf 121508719730843) (lf 95669054717996) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564735) (lf 1004410478975811604) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 846751500763168776) (lf 7047274535) (lf 7047274535)) (node (lf 3391835) (lf 103361072824356) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 15033983072) (lf 846777889042399280) (lf 10134560903)) (node (lf 26940786647049) (lf 113254932742196) (lf 26940786647049) (lf 26940786647049)) (node (lf 15034073232) (lf 105014769352746) (lf 15034073232) (lf 15034073232)) (node (lf 16577880247) (lf 891789696731217932) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956875) (lf 981870486713761816) (lf 7748515319844572790844) (lf 9731956875)) (node (lf 1369121227842879528) (lf 8043744299713359953998) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101255893) (lf 891817741928415288) (lf 15101255893) (lf 15101255893)) (node (lf 8658034785) (lf 765693303332306964) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159251) (lf 9298167905236374257692) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475176) (lf 76972189679628) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827035) (lf 990907373118521426) (lf 1827035) (lf 1827035)) (node (lf 3359031) (lf 8117513229723985657876) (lf 3359031) (lf 3359031))) (node (node (lf 8117414157133615890572) (lf 8264961094718503436332) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5704851525) (lf 1098983322371915796) (lf 5704851525) (lf 5704851525)) (node (lf 2056427) (lf 6936741458422261956616) (lf 2056427) (lf 2056427)) (node (lf 3211625) (lf 990907372917112868) (lf 3211625) (lf 3211625)))) (node (node (node (lf 79174032212100) (lf 6198808649475800924176) (lf 945863679390810160) (lf 79174032212100)) (node (lf 32438747504683) (lf 102266795671606) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056162730178) (lf 1098983323848310826) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114361) (lf 7231889365801174908940) (lf 16712114361) (lf 16712114361))) (node (node (lf 79724190736521) (lf 1135001672419213336) (lf 909834883848290372) (lf 79724190736521)) (node (lf 1089973376418857106) (lf 860264503768612872) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139091) (lf 1004413780195098684) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244301) (lf 909808493555662868) (lf 3244301) (lf 3244301))) (node (node (lf 3959660571) (lf 11274715176) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393243) (lf 945860934504169484) (lf 138001394393243) (lf 138001394393243)) (node (lf 843843) (lf 134155384815720) (lf 843843) (lf 843843)) (node (lf 3162439) (lf 846770192460890148) (lf 3162439) (lf 3162439))) (node (node (lf 1237135) (lf 7822347323339725979692) (lf 1237135) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 103360468844580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986913395) (lf 7231952413996934955016) (lf 7986913395) (lf 7986913395)) (node (lf 3187075) (lf 1098979471933243430) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155655) (lf 3441021) (lf 990899676335603750) (lf 155655)) (node (lf 8191210140627507527822) (lf 9298086849239174463532) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 108864469516324) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577896691) (lf 828737105206640648) (lf 16577896691) (lf 16577896691))) (node (node (lf 1138699) (lf 7822122127965194256400) (lf 990900775847247920) (lf 1138699)) (node (lf 58827026554891) (lf 123157516910646) (lf 58827026554891) (lf 58827026554891)) (node (lf 1744981) (lf 105015708942384) (lf 1744981) (lf 1744981)) (node (lf 8255135803) (lf 828739301008605196) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715085) (lf 12214255640) (lf 9003002007648207601732) (lf 10805715085)) (node (lf 64325255864371) (lf 666607518017028104) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407855771) (lf 990895278490615868) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195157) (lf 6567806583544469602324) (lf 3195157) (lf 3195157))) (node (node (lf 10537361547) (lf 100066832859176) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 990868890211549196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 6789032397843495747592) (lf 1990885) (lf 1990885)) (node (lf 3424585) (lf 1098971775351734308) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7158066364012550996100) (lf 11275624488) (lf 1098971775351783466) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 100067235512366) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107521035) (lf 134148203995172) (lf 6107521035) (lf 6107521035)) (node (lf 112434676557187077582389300) (lf 7748542312855034740744) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1155085) (lf 8264916043329066860560) (lf 9002857882564526833714) (lf 1155085)) (node (lf 33538393350187) (lf 16643981384) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916693) (lf 6980100144) (lf 14295916693) (lf 14295916693)) (node (lf 14020088513050675216444) (lf 7453313345080875483148) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013756563) (lf 7822176177757792567324) (lf 12013756563) (lf 12013756563)) (node (lf 64324987297813) (lf 1004410478170505224) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389402717) (lf 1004423676336767044) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 7305712375291212873748) (lf 3522845) (lf 3522845))) (node (node (lf 51131384569877) (lf 1134999473396187176) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658617006051033448476) (lf 81370236190740) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7047258149) (lf 7305577260705321746440) (lf 7047258149) (lf 7047258149)) (node (lf 3277139) (lf 1098976173398310948) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221601413) (lf 589891) (lf 8117450191423830261802) (lf 13221601413)) (node (lf 1384489) (lf 12482723892) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 115461539381286) (lf 1695823) (lf 1695823)) (node (lf 1135043461982748884) (lf 7748299120674179547148) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 95118293049477) (lf 123154966773776) (lf 882806689014251576) (lf 95118293049477)) (node (lf 26941189316623) (lf 981901273039798344) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 990889780932476978) (lf 1761367) (lf 1761367)) (node (lf 974959) (lf 7453376395475658784780) (lf 974959) (lf 974959))) (node (node (lf 85771907383428) (lf 10469572636) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136309) (lf 860268902083624972) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008927827197329564) (lf 1099000917913403462) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162411) (lf 7748515297854340235284) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682637) (lf 11543150636) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 909808494965243924) (lf 1564855) (lf 1564855)) (node (lf 66527500509225) (lf 990866690986508296) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408225) (lf 107759119400996) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13745036271623) (lf 1008922875703066708) (lf 990893079265738800) (lf 13745036271623)) (node (lf 31339370061833) (lf 138546787188788) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438002440724053245970) (lf 882810541734133802) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 1098955282677268492) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 819747494782369816) (lf 891816087292264508) (lf 13892706443)) (node (lf 32439284441139) (lf 9298140911126400680014) (lf 32439284441139) (lf 32439284441139)) (node (lf 15034138836) (lf 990896933730746424) (lf 15034138836) (lf 15034138836)) (node (lf 3227907) (lf 882786895388770324) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 774711499716657192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 860290892316508172) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348640) (lf 1098993770618060882) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3359035) (lf 3221536804) (lf 3359035) (lf 3359035))) (node (node (lf 188431) (lf 113261241024556) (lf 188431) (lf 188431)) (node (lf 125357547602052) (lf 93464864047140) (lf 125357547602052) (lf 125357547602052)) (node (lf 15772246187) (lf 9002776794681489833992) (lf 15772246187) (lf 15772246187)) (node (lf 3285391) (lf 101158828245030) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 990902974870536230) (lf 1138821)) (node (lf 2214797329) (lf 9298113870836938735660) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575395639430) (lf 111057050353700) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577880275) (lf 7453331357280361742344) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033385995) (lf 6715371526736136437776) (lf 990902974870536240) (lf 5033385995)) (node (lf 90068884532266470469812234) (lf 116560715481146) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158341) (lf 107758515421232) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980598971) (lf 909804095509233676) (lf 16980598971) (lf 16980598971))) (node (node (lf 1812111379) (lf 14362001432) (lf 9003002008747719229510) (lf 1812111379)) (node (lf 29140480991253) (lf 122604673597448) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029609626) (lf 1099000917242314812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375385) (lf 801722100888240148) (lf 3375385) (lf 3375385))) (node (node (lf 14698111123) (lf 837761894499958824) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 122604942589964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 7748263089678137262088) (lf 1990887) (lf 1990887)) (node (lf 3244363) (lf 107756703318052) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 11543273516) (lf 6936804527508742930474) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 116559910174766) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1053962173398212802) (lf 105015306240038) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104933028083) (lf 9002956938666584981512) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3020005387) (lf 9664102416) (lf 8117459203021131530290) (lf 3020005387)) (node (lf 33538124898317) (lf 138552290541646) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704470319253) (lf 860288695843356722) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599005) (lf 9002839847275296391180) (lf 16980599005) (lf 16980599005))) (node (node (lf 15944596496403) (lf 774704901304713244) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 945860934235734024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 1098986074036666436) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 7231952420594004721684) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663780156267462668) (lf 9150539916047970631720) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100905906333) (lf 1004400583371014164) (lf 139100905906333) (lf 139100905906333)) (node (lf 2007269) (lf 666607518621007880) (lf 2007269) (lf 2007269)) (node (lf 3424597) (lf 990893079265738788) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1006706695) (lf 14228414548) (lf 1098971775352242218) (lf 1006706695)) (node (lf 57727112241189) (lf 13825065012) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197967) (lf 122610311200806) (lf 13893197967) (lf 13893197967)) (node (lf 8121147447) (lf 76968364376076) (lf 8121147447) (lf 8121147447))) (node (node (lf 774704907479523466) (lf 1134986279256653840) (lf 9002902921859335503928) (lf 774704907479523466)) (node (lf 12752117930) (lf 1008923970718318664) (lf 12752117930) (lf 12752117930)) (node (lf 16577650899) (lf 122607492726834) (lf 16577650899) (lf 16577650899)) (node (lf 2056383) (lf 909804097522712588) (lf 2056383) (lf 2056383))) (node (node (lf 116558702747780) (lf 954848888547246108) (lf 116558702747780) (lf 116558702747780)) (node (lf 31339638497305) (lf 76972189581324) (lf 31339638497305) (lf 31339638497305)) (node (lf 1135030266232471708) (lf 1004423676739420234) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3326251) (lf 8117459186528457113620) (lf 3326251) (lf 3326251))) (node (node (lf 121508719730837) (lf 963864884029063212) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 1004418175557320724) (lf 614467) (lf 614467)) (node (lf 108807751456828358694338600) (lf 74770012225544) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3514795) (lf 990900775847247908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 79168327057424) (lf 891816085010481200) (lf 40134926016521)) (node (lf 12349415560) (lf 1135020364117164084) (lf 12349415560) (lf 12349415560)) (node (lf 133605092925651) (lf 909820589593149482) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710259515448) (lf 909804095509151756) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7600842263877932630150) (lf 94561490010136) (lf 9003002003250161090620) (lf 7600842263877932630150)) (node (lf 92487031301390908245950482) (lf 8265123247394833252438) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16644833492) (lf 1098983324787834936) (lf 16644833492) (lf 16644833492)) (node (lf 3326211) (lf 990873288056274964) (lf 3326211) (lf 3326211))) (node (node (lf 84626873552489231146975240) (lf 8264916056523206393896) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 1004410478438940684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843421) (lf 120953259155548) (lf 1843421) (lf 1843421)) (node (lf 3350935) (lf 111055640772644) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 136350985551916) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 14965669924) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876141) (lf 882780298319101960) (lf 1876141) (lf 1876141)) (node (lf 3309941) (lf 6979715110) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1138823) (lf 89619861536784) (lf 120953259130918) (lf 1138823)) (node (lf 15100813469) (lf 9150593961442522431532) (lf 15100813469) (lf 15100813469)) (node (lf 57729259986953) (lf 122609640030244) (lf 57729259986953) (lf 57729259986953)) (node (lf 16309182643) (lf 9002857859474782650376) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476770955) (lf 8264898028930557345808) (lf 1098993765584617520) (lf 11476770955)) (node (lf 129205167055019) (lf 7896134307331279798330) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995510293) (lf 111057050353712) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 1098955282677366796) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570256915) (lf 1008926169741606936) (lf 9002956974950468698186) (lf 5570256915)) (node (lf 33538930286613) (lf 105012487651336) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057755) (lf 909834889686761540) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490073) (lf 891794094777827348) (lf 3490073) (lf 3490073))) (node (node (lf 8043618171440365453450) (lf 116559507521576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 105013292859412) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925315) (lf 666607514057605128) (lf 1925315) (lf 1925315)) (node (lf 3359055) (lf 6979715108) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 1335348) (lf 9002839863767970807850) (lf 4630618117)) (node (lf 56628540153895) (lf 1008901980485648430) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 105015977410598) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028053) (lf 666609713080860684) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3020136461) (lf 1134986279256490000) (lf 990889781536456754) (lf 3020136461)) (node (lf 33538124849165) (lf 123159664394326) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443416773) (lf 882810542271004722) (lf 16443416773) (lf 16443416773)) (node (lf 139104664395965) (lf 7748479264659274694668) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 46732801155093) (lf 8264916049926136627228) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096552530070) (lf 990866691188293640) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 123709890977949) (lf 1004413780866187334) (lf 123709890977949) (lf 123709890977949)) (node (lf 3260709) (lf 828743702276407316) (lf 3260709) (lf 3260709))) (node (node (lf 121506572230805) (lf 9298167911833444024360) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135011022429847708) (lf 1004406080929234964) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7449944167) (lf 74770012209160) (lf 7449944167) (lf 7449944167)) (node (lf 3424599) (lf 891816085010481188) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764917767) (lf 14631067738) (lf 990889780730806320) (lf 4764917767)) (node (lf 57728185999399) (lf 15033172020) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101190289) (lf 134153237332006) (lf 15101190289) (lf 15101190289)) (node (lf 16712130775) (lf 828739301008506892) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 9298275985030361579536) (lf 9003002001051137835064) (lf 3154255887)) (node (lf 26941189333009) (lf 1135043453861691464) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650839) (lf 1004406083345154104) (lf 16577650839) (lf 16577650839)) (node (lf 137455464071358) (lf 990868890815528972) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 3691192343) (lf 8265096193911231774748) (lf 3691192343) (lf 3691192343)) (node (lf 94300641405253634983526424) (lf 860280996711710732) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 778327) (lf 1098989372571549770) (lf 778327) (lf 778327)) (node (lf 3162419) (lf 8117477200926966628372) (lf 3162419) (lf 3162419))) (node (node (lf 8117414157133615939732) (lf 100067101294636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 105013293416468) (lf 1663171) (lf 1663171)) (node (lf 8255266859) (lf 74773770321928) (lf 8255266859) (lf 8255266859)) (node (lf 3309923) (lf 990902974870536228) (lf 3309923) (lf 3309923)))) (node (node (node (lf 79791760605869319544422404) (lf 954842291477086224) (lf 1098981670956531760) (lf 79791760605869319544422404)) (node (lf 12349415560) (lf 1008926169741606964) (lf 12349415560) (lf 12349415560)) (node (lf 133605361377491) (lf 990896932791222314) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130805) (lf 765688905688498188) (lf 16712130805) (lf 16712130805))) (node (node (lf 10035244966473436872716) (lf 927836086473162776) (lf 8117459212916736180292) (lf 10035244966473436872716)) (node (lf 837769598262853778) (lf 107764958093380) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961242) (lf 1004410481660166204) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293449) (lf 828743699055034388) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345598984) (lf 9297942731852075089960) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393267) (lf 909832137485139980) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 1099000919389798492) (lf 942181) (lf 942181)) (node (lf 3260741) (lf 93461709930532) (lf 3260741) (lf 3260741))) (node (node (lf 1269903) (lf 1008900880974020652) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 101161445556260) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927727) (lf 1098953083654111240) (lf 7449927727) (lf 7449927727)) (node (lf 3424633) (lf 1098976173398310950) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 1597464) (lf 882798990016774186) (lf 1204363)) (node (lf 352291) (lf 837765192095268910) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 12818645028) (lf 1663051) (lf 1663051)) (node (lf 68727597867061) (lf 9002893888271801679880) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476885643) (lf 94567664025616) (lf 6936804531906789441586) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 14227767368) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12544308438262509764628) (lf 120959097602096) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329235005) (lf 9002812825677532119052) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013707411) (lf 756690502795198492) (lf 9003002015344788996178) (lf 12013707411)) (node (lf 64325255864341) (lf 860288693024784392) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241869853) (lf 945863680263340100) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 81370840170516) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 138549740404776) (lf 18143888187405) (lf 18143888187405)) (node (lf 33538661785629) (lf 81370236108820) (lf 33538661785629) (lf 33538661785629)) (node (lf 8929278100447367282850) (lf 6567707497755597504520) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490127) (lf 882803388063301668) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9463472261) (lf 12483584058) (lf 8117414162626811232298) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 12214255668) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6241689613) (lf 122608700391462) (lf 6241689613) (lf 6241689613)) (node (lf 1135043461982863588) (lf 6936642381429482881036) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 95118293049483) (lf 9150422809263519252496) (lf 9002857885863061717048) (lf 95118293049483)) (node (lf 12684992653) (lf 138553498501216) (lf 12684992653) (lf 12684992653)) (node (lf 121510330671253) (lf 1004413779524010034) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056887) (lf 7305793435686459179020) (lf 1056887) (lf 1056887))) (node (node (lf 83418980840616371454885892) (lf 1008892084880834588) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1107989974220161174) (lf 122604674154504) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103322218709) (lf 1004423676470984774) (lf 139103322218709) (lf 139103322218709)) (node (lf 3211559) (lf 8117414150532183326740) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 7822203208151649861676) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 891817739512496148) (lf 516155) (lf 516155)) (node (lf 7449927719) (lf 882780298319003656) (lf 7449927719) (lf 7449927719)) (node (lf 3490139) (lf 1098981670956531748) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355786375) (lf 16644333688) (lf 882806686598234160) (lf 13355786375)) (node (lf 57727649128485) (lf 116553870278708) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 93464864096298) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 909804095509135372) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956871) (lf 1008892084880637976) (lf 8117450201319434911804) (lf 9731956871)) (node (lf 11215841098488869093392) (lf 8265105228598277226574) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711868629) (lf 909828286174543928) (lf 16711868629) (lf 16711868629)) (node (lf 3162371) (lf 81367081975828) (lf 3162371) (lf 3162371))) (node (node (lf 14429642899) (lf 774711498374479912) (lf 14429642899) (lf 14429642899)) (node (lf 16644513974) (lf 122604942131212) (lf 16644513974) (lf 16644513974)) (node (lf 1827031) (lf 1004423677276291154) (lf 1827031) (lf 1827031)) (node (lf 3424567) (lf 9002956945263654748180) (lf 3424567) (lf 3424567))) (node (node (lf 270363) (lf 9297978762848117375020) (lf 270363) (lf 270363)) (node (lf 6778593349) (lf 1099000914557960212) (lf 6778593349) (lf 6778593349)) (node (lf 1925323) (lf 7231889363602151653384) (lf 1925323) (lf 1925323)) (node (lf 3260777) (lf 115455700910116) (lf 3260777) (lf 3260777)))) (node (node (node (lf 756683911430455428) (lf 702640710196887568) (lf 990899676335603760) (lf 756683911430455428)) (node (lf 32438613270539) (lf 7822257256844736544822) (lf 32438613270539) (lf 32438613270539)) (node (lf 8043744303020015894674) (lf 1098971775352168490) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708437688) (lf 7305676342096147333132) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9731956877) (lf 11677319192) (lf 8117513256112264724548) (lf 9731956877)) (node (lf 8929061901273685835922) (lf 630578720997998600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 945860937725395004) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293453) (lf 945837291111497748) (lf 3293453) (lf 3293453))) (node (node (lf 6107144219) (lf 92363808997416) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 945832893937762316) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 5460866824533992112136) (lf 942187) (lf 942187)) (node (lf 3211591) (lf 882798990016725028) (lf 3211591) (lf 3211591))) (node (node (lf 1564823) (lf 7896134299634698403884) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 122608163455012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255348851) (lf 7305739390291907379208) (lf 8255348851) (lf 8255348851)) (node (lf 3219847) (lf 103361072824358) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155659) (lf 3473789) (lf 107759119400998) (lf 155659)) (node (lf 2214830105) (lf 8043735273822407524396) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575865442498) (lf 108858027065380) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846332147) (lf 9002839845076273135624) (lf 16846332147) (lf 16846332147))) (node (node (lf 2885787659) (lf 9150287701274697891856) (lf 108858631045168) (lf 2885787659)) (node (lf 90067113590792198824411146) (lf 136351656640566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132995625029) (lf 105015977410608) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599027) (lf 846753699786522636) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715081) (lf 589848) (lf 1098986069003403332) (lf 10805715081)) (node (lf 33538661834789) (lf 1004384089891045384) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675210) (lf 1004423675799896124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277077) (lf 6936741465019331723284) (lf 3277077) (lf 3277077))) (node (node (lf 12550643867) (lf 7896026211044618059816) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 1004423672578670604) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 6936606350433440595976) (lf 1876163) (lf 1876163)) (node (lf 3457353) (lf 97859890708516) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1089541) (lf 92369916067880) (lf 6789203553321033809962) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 7822239238048180518958) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979607051) (lf 134155384815652) (lf 58829979607051) (lf 58829979607051)) (node (lf 112434528969722038816768052) (lf 9002920909869565952008) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140957195) (lf 9150359758868735950864) (lf 7748515314347014651954) (lf 1140957195)) (node (lf 26941055131661) (lf 16912449608) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785989) (lf 134153237332016) (lf 121510330785989) (lf 121510330785989)) (node (lf 14020102025498824769596) (lf 7748461250260765179916) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14161240211) (lf 7895963154052764991516) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 891787499385962504) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 107764958167108) (lf 6510321693) (lf 6510321693)) (node (lf 3359007) (lf 801722104512135188) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569869) (lf 7822347321140702724136) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658900734476825231388) (lf 122605479002132) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7852564549) (lf 7453151213295266594824) (lf 7852564549) (lf 7852564549)) (node (lf 3293523) (lf 846777889042399268) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13221666949) (lf 1597512) (lf 882798992432857130) (lf 13221666949)) (node (lf 26940786663461) (lf 102259413696564) (lf 26940786663461) (lf 26940786663461)) (node (lf 12322920488879339945998) (lf 122609640030246) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023543) (lf 8117234002149041668108) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 136349106503696) (lf 9002893914660080746552) (lf 6346382602072256233604)) (node (lf 61026184060967) (lf 1008922871206674504) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104422856248672278) (lf 1004423675128807474) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 115457138689183988937637950) (lf 891789699013197836) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 116558702747794) (lf 116558702215196) (lf 116558702747794) (lf 116558702747794)) (node (lf 31339772715033) (lf 666609717040283660) (lf 31339772715033) (lf 31339772715033)) (node (lf 9298167940976811344028) (lf 945866978798223434) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3195179) (lf 8117450179329202356244) (lf 3195179) (lf 3195179))) (node (node (lf 121508719763613) (lf 94562832252972) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 1004413777510744084) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004680) (lf 74773770305544) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440993) (lf 1098986069003108388) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40133852209157) (lf 702640708586242064) (lf 101162049536048) (lf 40133852209157)) (node (lf 57728186064937) (lf 963883575726948404) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020455122562727954) (lf 882798991828877354) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926621122665) (lf 76969035481100) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11745222791) (lf 11274616856) (lf 9002920938456868274236) (lf 11745222791)) (node (lf 32439284424723) (lf 8265105231896812109908) (lf 32439284424723) (lf 32439284424723)) (node (lf 136354475983060) (lf 1004423675531460664) (lf 136354475983060) (lf 136354475983060)) (node (lf 3260675) (lf 891794094777729044) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 7600833269868454576168) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487979) (lf 1004406080392364044) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 1098993765584724050) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3391803) (lf 101158828163108) (lf 3391803) (lf 3391803))) (node (node (lf 86441664369572614215221262) (lf 116559775957036) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 122606955348004) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2072811) (lf 801715503818473480) (lf 2072811) (lf 2072811)) (node (lf 3482023) (lf 103358119936038) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 111057654333478) (lf 1204357)) (node (lf 6509830169) (lf 8265105209906579554348) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 122609103093796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880243) (lf 7748479262460251439112) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 6862945479326081286160) (lf 111057654333488) (lf 5033517067)) (node (lf 102816082665643) (lf 123157785346106) (lf 102816082665643) (lf 102816082665643)) (node (lf 46734814781461) (lf 122608700391472) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315739) (lf 945832893065068556) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 15033171992) (lf 1098987168515031110) (lf 3422724115)) (node (lf 64324987412517) (lf 105012487569416) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956382669815962) (lf 891820491177246788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408153) (lf 828743699055116308) (lf 3408153) (lf 3408153))) (node (node (lf 12550627467) (lf 8264979106917989695528) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 1098983321835044876) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 8117197971152999383048) (lf 1892547) (lf 1892547)) (node (lf 3342667) (lf 108856349163556) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 13087637548) (lf 7231952432688632627242) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 123156980039726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 981897982089117834) (lf 122607492284454) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905641320661) (lf 990866691792273416) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 24740957921293) (lf 79169669464080) (lf 9002902918560800620594) (lf 24740957921293)) (node (lf 33538393350181) (lf 123159530176596) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832804037) (lf 1004403883919212594) (lf 14832804037) (lf 14832804037)) (node (lf 16980598973) (lf 7231970430594467725324) (lf 16980598973) (lf 16980598973))) (node (node (lf 29139004497941) (lf 94568469331996) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 945830694914506760) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 1098986069003329604) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178789) (lf 7305739396888977145876) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736230924) (lf 9298113868637915480104) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916332482716) (lf 860288693830090772) (lf 103916332482716) (lf 103916332482716)) (node (lf 1876165) (lf 9002677715489687502856) (lf 1876165) (lf 1876165)) (node (lf 3490133) (lf 101162049536036) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2617319431) (lf 14228676692) (lf 828760191729549360) (lf 2617319431)) (node (lf 31339370061863) (lf 14227767348) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165199) (lf 12818645030) (lf 13893165199) (lf 13893165199)) (node (lf 7986667575) (lf 765688905285795852) (lf 7986667575) (lf 7986667575))) (node (node (lf 774704907278172292) (lf 8265105194513416765456) (lf 8117477220718175928376) (lf 774704907278172292)) (node (lf 12752117902) (lf 1008926169741606984) (lf 12752117902) (lf 12752117902)) (node (lf 14430134423) (lf 1098983324385181746) (lf 14430134423) (lf 14430134423)) (node (lf 2023647) (lf 8117513225325939146764) (lf 2023647) (lf 2023647))) (node (node (lf 1237015) (lf 981870486714122268) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 122604942032908) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826911) (lf 111063493050442) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 891794097059708948) (lf 3211569) (lf 3211569))) (node (node (lf 121508719730829) (lf 981879282806980652) (lf 121508719730829) (lf 121508719730829)) (node (lf 680003) (lf 990896931314827284) (lf 680003) (lf 680003)) (node (lf 13282196222757367775272) (lf 828737101985267720) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3162467) (lf 108858631045156) (lf 3162467) (lf 3162467)))) (node (node (node (lf 40134926082057) (lf 819734300642705424) (lf 909830483788398640) (lf 40134926082057)) (node (lf 1507497) (lf 981901273039798324) (lf 1507497) (lf 1507497)) (node (lf 118211795902611) (lf 1004413778987139114) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872496543863466164280) (lf 945832893064986636) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1187857) (lf 819749693805658136) (lf 1098981670956892220) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 9298140915524447191126) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 1099000916973879352) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 81370840072212) (lf 3350935) (lf 3350935))) (node (node (lf 10330320810210796666888) (lf 9297933724652820332584) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178124558541550600218) (lf 891817738975625228) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843361) (lf 122610311299164) (lf 1843361) (lf 1843361)) (node (lf 3547567) (lf 115454224154660) (lf 3547567) (lf 3547567))) (node (node (lf 1564833) (lf 138550008840236) (lf 1564833) (lf 1564833)) (node (lf 56630687899719) (lf 105015306240036) (lf 56630687899719) (lf 56630687899719)) (node (lf 2072749) (lf 891787497708060680) (lf 2072749) (lf 2072749)) (node (lf 3342709) (lf 134148203610150) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 134148204068902) (lf 1204359)) (node (lf 123156108116112) (lf 9298167914032467279916) (lf 123156108116112) (lf 123156108116112)) (node (lf 57729259970569) (lf 120959097602084) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224480056519836713138) (lf 7748515291257270468616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624254603) (lf 9150341744470226436112) (lf 120953259130928) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 8265069188806141919290) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045589) (lf 122609103093808) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 6936777489418304241676) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 1135026961187029016) (lf 990902975675990090) (lf 5570453523)) (node (lf 64325524332597) (lf 74773166424072) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555816989) (lf 909834883244310596) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522841) (lf 909808493555744788) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 117659019165736) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 81370236092436) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 666607514191822856) (lf 1925283) (lf 1925283)) (node (lf 3408207) (lf 134148203610148) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483200005) (lf 1597492) (lf 7231970447087142141994) (lf 2483200005)) (node (lf 56627600613383) (lf 1135002771931070510) (lf 56627600613383) (lf 56627600613383)) (node (lf 6241738821) (lf 122608163455014) (lf 6241738821) (lf 6241738821)) (node (lf 136905641205973) (lf 6272559594774731063308) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 80999653353768227677749252) (lf 8264961079325340647440) (lf 9003001997752602951730) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 138552827412566) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295802005) (lf 882803389875388466) (lf 14295802005) (lf 14295802005)) (node (lf 16980353213) (lf 8117414146134136815628) (lf 16980353213) (lf 16980353213))) (node (node (lf 46732801187861) (lf 10469408796) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974287311026) (lf 1004423672310235144) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 139103053766869) (lf 945864786217418822) (lf 139103053766869) (lf 139103053766869)) (node (lf 3309861) (lf 7231970434992514236436) (lf 3309861) (lf 3309861))) (node (node (lf 103914386186381) (lf 9298275998224501112872) (lf 103914386186381) (lf 103914386186381)) (node (lf 1135011022429847708) (lf 882810540257738772) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7986815079) (lf 801715503818375176) (lf 7986815079) (lf 7986815079)) (node (lf 3539287) (lf 909830483788398628) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4765048839) (lf 14631329882) (lf 97863514603568) (lf 4765048839)) (node (lf 57727112241161) (lf 16643981364) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695889) (lf 134148203995174) (lf 1695889) (lf 1695889)) (node (lf 16712130743) (lf 846753699786424332) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 774704900767711256) (lf 7305793462074738245692) (lf 5301739535)) (node (lf 26941055115281) (lf 8043735292514105196622) (lf 26941055115281) (lf 26941055115281)) (node (lf 135804116164807) (lf 882810542673657912) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658067577) (lf 9003001976861882023948) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838675991) (lf 9298113862040845713436) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297257) (lf 765688908842614796) (lf 136901614297257) (lf 136901614297257)) (node (lf 778319) (lf 1098989367538212938) (lf 778319) (lf 778319)) (node (lf 3195187) (lf 909808495569223700) (lf 3195187) (lf 3195187))) (node (node (lf 8117414157133615939724) (lf 7822239236948668891180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 81370840555540) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 1098953083654029320) (lf 7181262891) (lf 7181262891)) (node (lf 3342691) (lf 111057654333476) (lf 3342691) (lf 3342691)))) (node (node (node (lf 92918464454791) (lf 1116971880478343184) (lf 891820483057057840) (lf 92918464454791)) (node (lf 12349415560) (lf 1135026961187029044) (lf 12349415560) (lf 12349415560)) (node (lf 120410953375891) (lf 1004423674591936554) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554745) (lf 6789167508031340363788) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10035244966473436872712) (lf 954857684640038936) (lf 9002902928456405270596) (lf 10035244966473436872712)) (node (lf 1089973376620322978) (lf 122610311200831) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357895706) (lf 891816086688284732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326217) (lf 846758097832951828) (lf 3326217) (lf 3326217))) (node (node (lf 10330428900450345582600) (lf 819747494782468136) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399583387) (lf 909804096918732812) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 134153237332072) (lf 876647) (lf 876647)) (node (lf 3293509) (lf 801734195516096548) (lf 3293509) (lf 3293509))) (node (node (lf 1564827) (lf 1116987273641525292) (lf 1564827) (lf 1564827)) (node (lf 56630687883271) (lf 122607894986788) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449731119) (lf 8117369107938839773192) (lf 7449731119) (lf 7449731119)) (node (lf 3449251) (lf 882806686598234150) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 10940022812) (lf 891806189405732906) (lf 1335435)) (node (lf 417827) (lf 11677368366) (lf 417827) (lf 417827)) (node (lf 6107553867) (lf 6980100132) (lf 6107553867) (lf 6107553867)) (node (lf 66528305913909) (lf 7453376393276635529224) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624369291) (lf 774698305577123856) (lf 9002839868166017318962) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 14362001480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832804051) (lf 120952655151152) (lf 14832804051) (lf 14832804051)) (node (lf 14020102025499227619420) (lf 6936804511016068513804) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161191059) (lf 6862945485923151052828) (lf 1098993765584797778) (lf 14161191059)) (node (lf 33538661720085) (lf 828737104602660872) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605853) (lf 1004418178778546244) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440925) (lf 1098959680723877908) (lf 3440925) (lf 3440925))) (node (node (lf 33537319477269) (lf 927833887450136616) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570810925) (lf 122605478920212) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 6789068426640514777096) (lf 1876069) (lf 1876069)) (node (lf 3162451) (lf 891810587452260388) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10000343173) (lf 13087752250) (lf 846770195413827626) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 100060390408244) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 182525104832580) (lf 108858027065382) (lf 182525104832580) (lf 182525104832580)) (node (lf 1135043461982863572) (lf 7231790286609372577804) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 86321394720901) (lf 9664266256) (lf 7305793459875714990136) (lf 86321394720901)) (node (lf 103365704237196) (lf 954876376337989704) (lf 103365704237196) (lf 103365704237196)) (node (lf 134705007206549) (lf 945860937054306354) (lf 134705007206549) (lf 134705007206549)) (node (lf 1056863) (lf 7453367388276404027404) (lf 1056863) (lf 1056863))) (node (node (lf 83418980840616371656237060) (lf 1134992876326256668) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 1098983321566609416) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 108858631249990) (lf 139103322218653) (lf 139103322218653)) (node (lf 3227943) (lf 846758100785922068) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638229) (lf 9297942734051098345516) (lf 103914654638229) (lf 103914654638229)) (node (lf 516151) (lf 891794096455729172) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 891787497707962376) (lf 6912794663) (lf 6912794663)) (node (lf 3539291) (lf 891820483057057828) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 891813885987192880) (lf 13355835527)) (node (lf 31338833158153) (lf 117653516124212) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033618231379) (lf 860285396771553322) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 945832893064970252) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 1134992876326060056) (lf 882808888037507132) (lf 11745239183)) (node (lf 1369121227842879504) (lf 9298122896727891165262) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711950551) (lf 1004413779926663224) (lf 16711950551) (lf 16711950551)) (node (lf 3187075) (lf 801722100888141844) (lf 3187075) (lf 3187075))) (node (node (lf 12282159239) (lf 6715389554328785485864) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475176) (lf 860285394758287372) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827023) (lf 115461539561554) (lf 1827023) (lf 1827023)) (node (lf 3506487) (lf 990873288862040084) (lf 3506487) (lf 3506487))) (node (node (lf 270359) (lf 102266124582956) (lf 270359) (lf 270359)) (node (lf 97926681115941660810297348) (lf 12818104356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925291) (lf 7305676339897124077576) (lf 1925291) (lf 1925291)) (node (lf 3309929) (lf 120953259130916) (lf 3309929) (lf 3309929)))) (node (node (node (lf 92368171745412) (lf 6715317483540607893520) (lf 107759119401008) (lf 92368171745412)) (node (lf 58827831877675) (lf 12214403126) (lf 58827831877675) (lf 58827831877675)) (node (lf 8929188018558074372242) (lf 1099000916034355242) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 7748398199865981878284) (lf 2056315) (lf 2056315))) (node (node (lf 9731956873) (lf 426008) (lf 945863680867319876) (lf 9731956873)) (node (lf 33538930286643) (lf 1004379691844468744) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003542139035) (lf 945859282216828988) (lf 138003542139035) (lf 138003542139035)) (node (lf 3375377) (lf 990873288056291348) (lf 3375377) (lf 3375377))) (node (node (lf 6107389979) (lf 954855485616848936) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109995) (lf 1004418175020449804) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 630578717038575624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260743) (lf 891806189405683748) (lf 3260743) (lf 3260743))) (node (node (lf 1826967) (lf 8043708252224643252268) (lf 1826967) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 107764957872164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852679251) (lf 7453313342881852227592) (lf 7852679251) (lf 7852679251)) (node (lf 3375485) (lf 1098981670956531750) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 1098986069003108390) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 8265096202707324796972) (lf 2214830097) (lf 2214830097)) (node (lf 963883583311200390) (lf 122608834625572) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443662547) (lf 7231970428395444469768) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033271307) (lf 6346436645261274316816) (lf 1098987168514752560) (lf 5033271307)) (node (lf 90068884532267570048622626) (lf 138550679928886) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327672045651) (lf 103360468844592) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599019) (lf 882782497342357516) (lf 16980599019) (lf 16980599019))) (node (node (lf 720655664502898824) (lf 13825064984) (lf 8117477228414757322822) (lf 720655664502898824)) (node (lf 33538661834773) (lf 105012487553032) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191345281055680184474) (lf 1098983325056270396) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293461) (lf 7453250299084138692628) (lf 3293461) (lf 3293461))) (node (node (lf 14698127515) (lf 8264961092519480180776) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 105012756545548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 7231754255613330292744) (lf 1876131) (lf 1876131)) (node (lf 3162443) (lf 101158828245028) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 11543085091) (lf 6936777505910978658346) (lf 872488965)) (node (lf 88255274414894044227608610) (lf 7822257252446690033710) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99740291233317385788735498) (lf 122606955348006) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 112434676543674628493180980) (lf 8117513223126915891208) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 24740957888523) (lf 9297933711458680799248) (lf 8117450195821876772914) (lf 24740957888523)) (node (lf 33538124898341) (lf 116562057658446) (lf 33538124898341) (lf 33538124898341)) (node (lf 134705007206611) (lf 134148203995184) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599029) (lf 8117396131735627300876) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161436819) (lf 8264898035527627112476) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 909801897895477256) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 107759119622212) (lf 68725987057693) (lf 68725987057693)) (node (lf 3408159) (lf 9002812830075578630164) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280084) (lf 8265069178910537269288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399599773) (lf 860285395295158292) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852564517) (lf 7748299118475156291592) (lf 7852564517) (lf 7852564517)) (node (lf 3342675) (lf 882806686598234148) (lf 3342675) (lf 3342675)))) (node (node (node (lf 882786900221427845) (lf 13825761358) (lf 891806191687614506) (lf 882786900221427845)) (node (lf 31338833174565) (lf 954865381221548084) (lf 31338833174565) (lf 31338833174565)) (node (lf 12322920488879339913230) (lf 120959097602086) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147495) (lf 666609717644263436) (lf 8121147495) (lf 8121147495))) (node (node (lf 702640716170477700) (lf 138548129792016) (lf 8117459206319666413624) (lf 702640716170477700)) (node (lf 25841409253391) (lf 1117009263874179144) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248573974) (lf 105015306682418) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056439) (lf 7748542315054057996300) (lf 2056439) (lf 2056439))) (node (node (lf 116558232961156) (lf 123155772080156) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136297) (lf 1004384090159480844) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232520860) (lf 990902981514461258) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3244331) (lf 882786897804951572) (lf 3244331) (lf 3244331))) (node (node (lf 103914386137229) (lf 927836086473228332) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 945860935041040404) (lf 565315) (lf 565315)) (node (lf 13282196222757368004648) (lf 1098953083654012936) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473761) (lf 909835981346619428) (lf 3473761) (lf 3473761)))) (node (node (node (lf 22541666230281) (lf 756683904919994384) (lf 1098979471933243440) (lf 22541666230281)) (node (lf 57727649128457) (lf 981897974504865844) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020456222074355730) (lf 1004410480452206634) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926621122617) (lf 846753699786440716) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13892706439) (lf 92363808899096) (lf 945859282820808764) (lf 13892706439)) (node (lf 63225878470707) (lf 8265123246295321624660) (lf 63225878470707) (lf 63225878470707)) (node (lf 16644751572) (lf 105015709335608) (lf 16644751572) (lf 16644751572)) (node (lf 3285391) (lf 909808493555646484) (lf 3285391) (lf 3285391))) (node (node (lf 31338296188949) (lf 7822194198753371848744) (lf 31338296188949) (lf 31338296188949)) (node (lf 67624059232299) (lf 882810539720867852) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450695200) (lf 1099000918718709842) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3506491) (lf 103358119854116) (lf 3506491) (lf 3506491))) (node (node (lf 1319067) (lf 117659287601196) (lf 1319067) (lf 1319067)) (node (lf 1026937276495052932) (lf 12818186276) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925293) (lf 828737101985349640) (lf 1925293) (lf 1925293)) (node (lf 3178869) (lf 108856349163558) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 990907372917112870) (lf 1335429)) (node (lf 6509830161) (lf 9298122878036193493036) (lf 6509830161) (lf 6509830161)) (node (lf 57729259987013) (lf 115461539381284) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846315731) (lf 8117414143935113560072) (lf 16846315731) (lf 16846315731))) (node (node (lf 9597722763) (lf 92368640737296) (lf 1098989367538040880) (lf 9597722763)) (node (lf 102815948431499) (lf 138550948364346) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158293) (lf 108864469516336) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315707) (lf 990868890009862156) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 16643981336) (lf 8117513259410799607882) (lf 5570207763)) (node (lf 64324987412501) (lf 122604673613832) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810525) (lf 891820484734795844) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 846758097833033748) (lf 3424537) (lf 3424537))) (node (node (lf 14698111115) (lf 11274879016) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 1098955282677751820) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892515) (lf 630578721601978376) (lf 1892515) (lf 1892515)) (node (lf 3391821) (lf 115454224236580) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 11678277678) (lf 7453313361573549899818) (lf 1409392645)) (node (lf 30239724216359) (lf 136351119769646) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 105015708942374) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104664576213) (lf 9003001974662858768392) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946296333) (lf 954842291477315600) (lf 7748542335944778924082) (lf 1946296333)) (node (lf 26941055082509) (lf 136353669906516) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443482325) (lf 860290894866645042) (lf 16443482325) (lf 16443482325)) (node (lf 16980549853) (lf 7305757406889440149516) (lf 16980549853) (lf 16980549853))) (node (node (lf 46731190542357) (lf 774704902646890524) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 1004418174752014344) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369885) (lf 1099000917779185732) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 7453313349478921994260) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 8265105207707556298792) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150198956) (lf 1004403881905946644) (lf 138551150198956) (lf 138551150198956)) (node (lf 16443547845) (lf 74769341120520) (lf 16443547845) (lf 16443547845)) (node (lf 3359063) (lf 1098979471933243428) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764803079) (lf 14362632278) (lf 846774590507466800) (lf 4764803079)) (node (lf 26940786663433) (lf 14362001460) (lf 26940786663433) (lf 26940786663433)) (node (lf 999912930287337614) (lf 6980100134) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130803) (lf 76969035464716) (lf 16712130803) (lf 16712130803))) (node (node (lf 774704907479523460) (lf 9150593946049359642640) (lf 8117513249515194957880) (lf 774704907479523460)) (node (lf 26941189365801) (lf 1135026961187029064) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577650887) (lf 1099000916571226162) (lf 16577650887) (lf 16577650887)) (node (lf 2023615) (lf 945832894541742092) (lf 2023615) (lf 2023615))) (node (node (lf 1677910035) (lf 1008892084880998428) (lf 1677910035) (lf 1677910035)) (node (lf 66524279119897) (lf 76972189597708) (lf 66524279119897) (lf 66524279119897)) (node (lf 794719) (lf 111057654505546) (lf 794719) (lf 794719)) (node (lf 3244337) (lf 9002902902068126203924) (lf 3244337) (lf 3244337))) (node (node (lf 6936696433977169445004) (lf 1008900880973856812) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 990873288258060308) (lf 1614019) (lf 1614019)) (node (lf 13282196222757233557544) (lf 846751500763185160) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3195235) (lf 1098987168514752548) (lf 3195235) (lf 3195235)))) (node (node (node (lf 79790579942186610048679940) (lf 837748699420622864) (lf 990895278289027120) (lf 79790579942186610048679940)) (node (lf 1384584) (lf 1008923970718318644) (lf 1384584) (lf 1384584)) (node (lf 133605361361107) (lf 945860936517435434) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259417144) (lf 76972793577484) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 26939175837705) (lf 11543085080) (lf 7453376426261984362564) (lf 26939175837705)) (node (lf 102816619585683) (lf 105012756471820) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 882810542942093372) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178761) (lf 1098959680723779604) (lf 3178761) (lf 3178761))) (node (node (lf 10330428900450345598996) (lf 95668786282536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399648939) (lf 891789698409218060) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 1098999268176199772) (lf 843877) (lf 843877)) (node (lf 3178821) (lf 120952453382180) (lf 3178821) (lf 3178821))) (node (node (lf 1826977) (lf 927836086473392172) (lf 1826977) (lf 1826977)) (node (lf 47833655336967) (lf 122607492284452) (lf 47833655336967) (lf 47833655336967)) (node (lf 138554170441900) (lf 990866690986606600) (lf 138554170441900) (lf 138554170441900)) (node (lf 3252619) (lf 828760191729549350) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 828755793683021866) (lf 1335431)) (node (lf 303139) (lf 9298276000423524368428) (lf 303139) (lf 303139)) (node (lf 1477220814650114056) (lf 120952655151140) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2007157) (lf 8117450172732132589576) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 9297915697060171284496) (lf 1098999263142838320) (lf 11476787339)) (node (lf 8633913991695816810658) (lf 8043735281518988918842) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135043605) (lf 115461539381296) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 7748434228663000907788) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659219) (lf 1135030259721961496) (lf 1098989367538286666) (lf 10134659219)) (node (lf 31339638464533) (lf 122604673695752) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241869909) (lf 1004413780731969604) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 945837291111579668) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 123156577386536) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860077) (lf 122605478903828) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 6272559592575707807752) (lf 1990851) (lf 1990851)) (node (lf 3440975) (lf 828760191729549348) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4630683653) (lf 123156241842228) (lf 7305757423382114566186) (lf 4630683653)) (node (lf 30239724199943) (lf 8043735274921919152174) (lf 30239724199943) (lf 30239724199943)) (node (lf 5033730061) (lf 107764957872166) (lf 5033730061) (lf 5033730061)) (node (lf 139104664461525) (lf 666609713886167052) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86321394720907) (lf 9297978747454954586128) (lf 1098976173398753330) (lf 86321394720907)) (node (lf 12684992683) (lf 123159932829786) (lf 12684992683) (lf 12684992683)) (node (lf 16443416725) (lf 1004410480989077554) (lf 16443416725) (lf 16443416725)) (node (lf 1139548161054572732) (lf 846753702739410956) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 83418980840616371656237074) (lf 85766739230748) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9076653869361651925142) (lf 105012488110088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733455517) (lf 945864779774967878) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326245) (lf 7305757411287486660628) (lf 3326245) (lf 3326245))) (node (node (lf 121506572230797) (lf 783720896652492844) (lf 121506572230797) (lf 121506572230797)) (node (lf 138551150084252) (lf 882786897200971796) (lf 138551150084252) (lf 138551150084252)) (node (lf 7047274567) (lf 828737101985251336) (lf 7047274567) (lf 7047274567)) (node (lf 3359067) (lf 990895278289027108) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 15033720928) (lf 1098976173398310960) (lf 9597689991)) (node (lf 31339370061861) (lf 16912449588) (lf 31339370061861) (lf 31339370061861)) (node (lf 1843345) (lf 134155384815654) (lf 1843345) (lf 1843345)) (node (lf 16577880279) (lf 882782497342259212) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 10469212184) (lf 7453367414664683094076) (lf 5301985295)) (node (lf 11215841098488869093392) (lf 8265096221399022469198) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798001593970114710) (lf 882806688410271800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067553) (lf 1098955282677825548) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838921751) (lf 9298140883638609985564) (lf 5838921751) (lf 5838921751)) (node (lf 12416630952) (lf 105012756086796) (lf 12416630952) (lf 12416630952)) (node (lf 1843423) (lf 1099000918181838922) (lf 1843423) (lf 1843423)) (node (lf 3227955) (lf 9002920916466635718676) (lf 3227955) (lf 3227955))) (node (node (lf 8117414155484147122316) (lf 7896026213243641315372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 122605479460884) (lf 1613893) (lf 1613893)) (node (lf 13355992209000575352874) (lf 765686706665242632) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3178857) (lf 1098989367538040868) (lf 3178857) (lf 3178857)))) (node (node (node (lf 92918464454789) (lf 1134986279256260624) (lf 909834881834975280) (lf 92918464454789)) (node (lf 1400875) (lf 1135030259721961524) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 105014769811498) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130745) (lf 6936741460621285212172) (lf 16712130745) (lf 16712130745))) (node (node (lf 10035244966473436856328) (lf 963864884028997656) (lf 8117477227315245695044) (lf 10035244966473436856328)) (node (lf 1089971177395601554) (lf 12818645087) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439179) (lf 909830485197799484) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195149) (lf 882786895388786708) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 837761893560385576) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 1004413776973873164) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 134148204068959) (lf 942183) (lf 942183)) (node (lf 3342661) (lf 828755793682972708) (lf 3342661) (lf 3342661))) (node (node (lf 1826971) (lf 1135001672419442732) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 105015977410596) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990771) (lf 9002812823478508863496) (lf 1990771) (lf 1990771)) (node (lf 3506553) (lf 101162049536038) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597579) (lf 13087506460) (lf 990885382684278826) (lf 1597579)) (node (lf 1400995) (lf 954858784151732270) (lf 1400995) (lf 1400995)) (node (lf 7181295691) (lf 14966128676) (lf 7181295691) (lf 7181295691)) (node (lf 68727329169461) (lf 8117459179931387346952) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624500363) (lf 7600833256674315042832) (lf 7231970451485188653106) (lf 13624500363)) (node (lf 1417261) (lf 14630469704) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 122610311200816) (lf 14295916741) (lf 14295916741)) (node (lf 114852675792889672658288700) (lf 7231952416195958210572) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013723795) (lf 92369446043676) (lf 1098999263142936668) (lf 12013723795)) (node (lf 64325524299813) (lf 882810539452432392) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510321749) (lf 990899682979577924) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 6936777493816350752788) (lf 3473693) (lf 3473693))) (node (node (lf 33537050976269) (lf 963862685005971496) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 860280997248581652) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 6936642379230459625480) (lf 7852597349) (lf 7852597349)) (node (lf 3195219) (lf 909824986230177828) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13221568645) (lf 589859) (lf 9002857878166480322602) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 954863182198259764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 182525104832524) (lf 122608834625574) (lf 182525104832524) (lf 182525104832524)) (node (lf 1117027414004498644) (lf 7305577262904345001996) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 95117487743109) (lf 116557896908816) (lf 7453367412465659838520) (lf 95117487743109)) (node (lf 1433647) (lf 1008919572671742024) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 1004418177570586674) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007735) (lf 8117450174931155845132) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670547) (lf 100066027552796) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813353) (lf 1098953083654496264) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053717661) (lf 122608834904134) (lf 139103053717661) (lf 139103053717661)) (node (lf 3309863) (lf 9002857866071852417044) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682645) (lf 819749693805723692) (lf 121506840682645) (lf 121506840682645)) (node (lf 516143) (lf 1004411578487455764) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 909801896485879816) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 909834881834975268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 909828284765110320) (lf 13355901063)) (node (lf 57728185999397) (lf 119852807815220) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020456222141603906) (lf 860288695306485802) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 990868890009763852) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892722831) (lf 774711497837576216) (lf 9002893916859104002108) (lf 13892722831)) (node (lf 1369121227708629008) (lf 8265123242996786741326) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 16711950549) (lf 945860937456959544) (lf 16711950549) (lf 16711950549)) (node (lf 3195139) (lf 828743699055018004) (lf 3195139) (lf 3195139))) (node (node (lf 14429642887) (lf 6862963506918730334248) (lf 14429642887) (lf 14429642887)) (node (lf 136351858475176) (lf 1004400582834143244) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843297) (lf 115455701016658) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 9003001981259928535060) (lf 3522871) (lf 3522871))) (node (node (lf 778273) (lf 7822257251347178405932) (lf 778273) (lf 778273)) (node (lf 125358554259650) (lf 14965588004) (lf 125358554259650) (lf 125358554259650)) (node (lf 16846250187) (lf 8117333079141820743688) (lf 16846250187) (lf 16846250187)) (node (lf 3342697) (lf 1098999263142838308) (lf 3342697) (lf 3342697)))) (node (node (node (lf 92368641532038) (lf 85771570872336) (lf 1098986069003108400) (lf 92368641532038)) (node (lf 32438747488267) (lf 116560447045686) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206032956583854226) (lf 105015306240048) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 765688909446594572) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520417976457) (lf 4832264216) (lf 9002956971651933814852) (lf 88520417976457)) (node (lf 31339638579237) (lf 666607515869544456) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003407855819) (lf 1004418178241675324) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457297) (lf 1098959680723795988) (lf 3457297) (lf 3457297))) (node (node (lf 85232590957988797898440714) (lf 1008898681950601256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001260109979) (lf 990868890009985036) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 6272523563778688778248) (lf 1892581) (lf 1892581)) (node (lf 3293511) (lf 945849385739436068) (lf 3293511) (lf 3293511))) (node (node (lf 1564815) (lf 8265069181109560524844) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 107758515421220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852679219) (lf 7748461248061741924360) (lf 7852679219) (lf 7852679219)) (node (lf 3391869) (lf 909834881834975270) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p29342 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5e40d387ff0d021a7c3e0880d0ec60c3c1b5c3bb06d50db61dd836c89e7154427944c58aa61312263c553098d111e2aa844688cb0f3423251fd8a9e15922b0c54f0ac1158e2a78562a3d315648f451df8782477a1f2c3cf07c905162ac814487cf0f3c1f351cf843e473a8e2c3c1238947361ea91cca35f17548d7519387a6464a8cac613232946161e99184a3f7016c8b15159844245628c5c3d323150f8e1e783e2a3f3010c8a051338a7244ca3aac0450ea90b2e1e282ca852b087c14a4299843e0a6214bc21f052d14162ac850487c30f3c1f043df879e0f7a219c3d3086510b61e9842c88570f4c2155131844244c219ac3c306690ce61e1833886770f0c19d447987aa11e21c5c3c107150e161e0838487070f041c1429b843e0a6a179c22105e50bde11082f689030f54240447b87aa11ea205c3d10815135e2ad84d686670f0c19942fb84420bea17ac22105e90be611082f8853b087c14e440d87a21032204c3d1081110161e88404880f0f44203442f87a610ba218c3d3086111fe1ea847e8a1b156428645098ab21422283c5590a0d142e2ac850aa24f0f4c89351c987aa47228dcc21f237145f6110917c866f0f0c19b44bf808a12fa8fbc16f23eb1f14387c7f50e1d1c9e39381e4a3e700dc1ee475b8fea1d6a8f8c625200f0f743ba87ea9def3bdc80351ef896202028f6c7070fd547ae2f285e90b3547a60c78144a3cf0394070802287bb0f1c1ee51e59e3241bc0cf8e8ea0031a2429c86b69df7241453e8345131d11f61ea847c9def3bdc77d849720013bde247848b1ded0b361e280dd0599478e24790fa8e471db439151e182fa1a0c22e84f2a3bf1a2c1c245698a9e15a21f2c03f07c947763e287f38fea1fca8edd1db11ca0d244c151db86a20d1c48151d9a3b2476c0d181a51af5476e6d4819f1b1947666cf8d850342383a8ebcf5f2206123488d51d5878e00dc09c91a707b911f6309847c950b2a144875011830602ec0e750079dfe40442469006a3a72f6c6b3848d1a5d474683f8f1d091a424a23ec12708f9473e1e985e30b350e1e1e083868e971dac3a54a8593320d1454251cd823a11fa8e5c55b0aae13928e4c5590ab611e2175c21d05d5471e1ea811d08f947163458386a3870f5423e51c18fba1bce3df86f2a37f00f403e438987820e228dec3c10d160e228ddc18503a946e62f1809f053546de36a861b0d3d46d61e282cca36716842e5428b8436021414551b1882a16841ee512da25a46c451d834914a946c689688fca35f086c046828a8eeb1efc3ba51ad821e00d4191848f22aa453c09c47078f7e1c1a8d5c5ab0d6218ea8d4c6b3095e18f28d3c7770e131dac38451a59c4e38bc2458e16a34716242c58696a34316042c18696a33f04d40d3519d8e861cb28cdc0cf0da546661e8855d0ab610328cbc08d05111d4e3fc8752a32b049c240432b877a0caa8c9c095085946462ad815f00460604101518f8f864636400871a819f1a1c342859a8197032c00580cea317025421751898bbe10bc215801d0d1a166a8c3c17b09e9461604a84308f931f2c3e4518387821a4c36951818ab20f0434a86d287c701141f1517f8c661ada8bec613024e0bda0ecc6030b36194431f41d783ae079c0ec517b861e125c086813aa2f3168c115458d8136163c2c68589053a0624011517780e245d639786f18ff61bc28b9c10100f545c608080c6a2df1a2c369516d81da03228b5c7af101a1c2a8b4c2610451459e36e876ea2cb096c1508228a2c716142bf8408a2c3085c18f82a70459457e06281af0376080a19bc65f02c20cda8aec0130016456e0808078a2b3184434a82f8a2af123c087813aa2ab169c191822ca2a70f342fe810f08c9454609d914f8e661c163f18704a29b055432481730cde452e38987cb0fed052e25b8080828b1a242844081829600340a2407f8102002403f47a387a61e8a895c78702851e8e2f1809f085d1e1e08c811704051ce63d18738889f15742274741844244aa376c6ed0e811cfe39f877f8f7e1dfa3bcc7f90f0d1b7636e8778a2931de43d1c7f90fad1e463f28790897f0f3c25f47438ff21d0a3c4c77b0f111b9e37387a28fb316dc1fd46e18dc21f623bdc6e10ef51d561e784b507c11cee39d87fb0ea9451e3fd873a897f16bc25f83e485930f1416447458e761fec3a25145879e0f928a1c7f90e7145061e783e2a27f1d5c3a3c7ef0e8d44f608e84a3029144ee3e386ff8fca1bfa89cc211017a07420afc15b02be008a89bc15d02b2008a89ac55901be036c01184710a12141c2ef842ea2671a240c38508a263046c17b464380ea01dc011463d8c86160c31e512fa25e2a1419f8998a25f0d0c1a68982a25b44b41a78343120544b65428341121d2a2e1c78a8aa257046c30482f6a19b07a40f881d4a18344ac8608437219944ae21c843b217d449e0c18187086142760f581f303a908a610b82289f2f3e5c893909ca2533a5472a830d1d71449e8938fbb05fe428a7cbcf97062a0bf41888fa2a24b449418a83111f29449e18183191f3142ee7c4830d209d42767cb90ba8b2f046c011859705f13e5e84e8309063e3e5a84ecfaf060a4272892cf87063e419a85dcfa521360c3485d43e780860f9a891c041029144868909123004e00ac7195123a242364c0188d7aa24300a401780351af9) (q (ReplayFast.packedGroup 6 0x4e48a7822aa5c7103c2db91b2a5c313248e352df823a051a96ec26d25854b6e2d784b307c94b66367867aa5a34b0c12183c107860bd48be925d0c12310c5cc8c53091e0c8c01a85a704561ccc3e892d10cc60d6c8968c2ea5af08b431292c78fa21cca961cbdd25860f0c9638a3aa5934b241ac52d5807e4502969c6b1075d4b461e083c305ea17dc304862518a54b1e1e18357258e4b2c61752cf8c0e4732966d13b25494b2e4bc834511f94b261e186cf258b0d5c33d52c3a58630ac1e192c4a58f4b0c61583c317ba4b1617f830d185e314c33c8358a5870f041e182f524ba18245cc8c5306462f72960c3bb0d021f3295fca4907262a22906d20d045111de2c5840908ed4af610f82ca88ef11dc26b460d8c22183295dc56b08b14ae601a8224a56f02bc10381a8a56b16bc8fc522781ae489a959c64902aa131a931c20f01aa498c2b452b180e645d68ba822aa55f064434a85088d3f1b5c34f52ad841a01a491752ab81b2036c01152a982f21a041b552a78cba0cea952c20f0ad14a8e326815706594a862978722a10b4214208907ca53f09747c95187a30e1a92391c3990e454a6694c929ba5363eb494ec25920c94a6e13382611f0d4a666f38e0304b636da946c34925194a5e1a481530c960cb294ac16109ad237628988dca52719fc8c45291841a05ca947c6490cd5275e0a9815513ad4a360a9928682430494090820292af148c292851112ad4a2e01f807c92ab148c292851f12a94a26005801300f94a1e36c9213841a484a942c00900260332941c3c1030a080a940c185071149fe1548be6a4fb3e2474282a92031494e0ab9252a4f706f43c35279812649de2ee8298a37b0ea48de5275830a4712939c53d042646ea938c5ab0c7549be0268240a4db07e419d526b8bc20a6a934c12d040a069a933c30d1be5499601e8078866705641995263888a1e663cc87c6a4c30e9c8dd525f830204fc0e8525d82360bca34fd1fd230e1a7a3afc32b0ebe1b1292dc4810981462636b9188a4b3479c8da525787aa0f4c283525581d246d2929c64d0655494600a8142a42f485c3cb47678e421d9a391c1790d021c8c0d4524f809a16e48af45678a4e159a926c6e10e55492e07482c8a4930d0490a52478f0e051a912c3c12449491601e91610045490e8c391fca48300fc1f0523f80be13442df840aa47b046c0a3523b8b02164431f42ef851e0bba91cd20d07b90bbe1778022a46f06040c1864286db05e41b652358302060c011436d87320db2919c7b90f2946f60c291bca463060409f81d2a45f15a48fa8174a45b047425181469d173a3c74384351d1548ae32b86d2a4531074913c5f50889489634783870c1b183436952238b964886370872ea117016c03c5077a11610ec21c9076a11741ec21b908aa43f0ae4065521d82f20db6340836ca437177414b52198f0a1f1a90bc7b3098d03d603480f48f931a8440387c90ac148561078069242715a48fa8172a423010c1f0520f8456483639b877681ef01a407b913b0ad11a0e341841d09e9482e06b8446a4131a5428652078bd6166a404d18d0e4d1c8e35087231011481634086a0a4071b5c2919188a40316b41ef51ff830e142a3dec1910d2a142a38ac7150f7947861b682770591476e06e82c8a36303748d6c28d0591465e373877289e719fc2795189a3fa1a848c3c7d30f8545ee12a8f92a2f31f4c3505173801a470a8b2c74b0e49458602b80590405457e374871aa2ab16948f851358cfe1f8a542c6d71023149c8fe480f89163c42406c1270c260be2405c009002a0522400c8030e1e05ca3ffc0d922691fee020915e8acb1b642b245978442165a3fcc55123c11fd601691b08d0f1a1c36947efa3b62a123f4c21723591f962ea91968fc715448c347d987921f623f0c03522a91f562d391608f97085c8bc47bf87a646223ddc03722f51db601d917285d3168c8b2421d843a0ba2112c21704490a1e10d82868513086c14444278796109a1fbc3c907ed0ff61e483fc865b0ef419642418432090211ec219047908fe10c823e8477086411d422b842e08aa113c217044d0a1610d8284845b085c11642ed843a0bb2231c3cd08c50fe61e483f887f70f241fd43ff87920ffa22fc3cd08bd119e1e6846688c30f3423044f58aa213d2222c55508891c5e3b687168ebf1db43af47158eda1c520f2c7cb03c91eb63e587ac8e431f2c390479b8f961e6a3b5c7cb0f751c4e3e58712800f1dac00347518ed61d4239bc76b0e6d1bd63b586f48dd31efc37446fb8f7e1bea3d2c7bf0f491e663f287988f0b1f943c247ab8fea1eaa3d9c7f50f651e0e3fa87828baf20042eb47d390021ffa3dcc8010f711e3e400878e8ecb20043b247cd901a1f32375c80d0dd51ede40687b68f5f20343d74793901a1e4a3b1c80d0ec51d6640687588fa31f8c3f447698fc61da23b0c7e30ec105fe3f7817e8f171fbc3c5474f8fde1d3a37cc7ef0df11d363fd874c8e531fe439446db8ff21b6a3cec7f90f391b1640886c48f9f203c36247cd90161b122ebc7e10bad15f63e8857c8e571f3c2be47298f9a15f2392c7d50af91c6e3e9857c83cb1ca40f247178e560792375c72503c905fe38b817e800f1bac00346e98dd2001a372c6e5000d1b8e37180068dbf1b7c00346db8db6001a2b3c2090a9e159c3e188010e36) (ReplayFast.packedGroup 6 0xb045f343b9878a287217dd143047d059e17081670b52169c98f416785f6354c0b38a7915ee4d740b38d5305f629e457b8b43189a2de4246810f15de00e41e083c3064617f46ae822b07721cd439987070fa204e409d86250c4e08142fd4d5d947a2cde1228b5695ef313451e8bd31aba4d6c57b824519412bde191848d021e2bdc01c822b07721cd43838139027605a40ca8af3166d422e00980c895e700ec9804a7f801a006c0634a7982ce00e46a98c4d147a2bcc19e824714f22f1c6b18bd9269e122c2fe822b0e661f4499e4a79947a2bcc123816700720c5c11587330fa2422c9b08a3d007203b4123831704561cd4379915b14fe18249af45fb869217ec1cc8a78a6c3125c53f85f7267b1894331933c94ff0f041e182f48bf7185c62682e107820f0c1a48a7914fe05e4260850f03521c643b1836b255217ec313508b947a00e4123831704561cd439987d10e0e1cb43ce8c4d16f2043c246813b1ac62e342fe846308ca189431384c30a3a198c274856b17012bce0b38d5305f62bcc845535d9ac62e329adcd631ae9422e5e98039189a358c57b8d5d1aea0ee619183b90455358e1e083c318552bce51e824504860f0c1ab8c8282cf354c17d8c4d05c228f45798d19176a00d48458d6302ce0ee41158667848a32221dcc5fd091e043c1e68a3d04320ee439687350e661e7438387d108c611948ab81390c4a189c32481550cfe14740bd82050daa19bc8a687f7009a1dac0f286db011213d20b3c5fd091e00d40878a3d07820f0c123822b0e5a1cd4399879d0e0e1f44232915702721894313851d02ce0d24333872314f1456e026816900dd422e191931e9ac70b8498f4d5387820f0c92e428184720a043944d35858226e2595c22b048a091c64142fb87820f0c92e82fa95f319a431242fba6b631341e083c305f62f1c5a18af909162caa57cc039078e28f42dc824b07862be4580804d082a1fd43b787770ee2450c39b86e104821f2c8d983430cc60d6c5d64b2b98562f6257cc3c107860bcc00a87e38076456a38ac03b007228f412587cb0e6a1dd41ee840f0fc62eea17dd35b00720f1c51e85b90496313410c935d0f961cb439a87330e0e1dd43e882fb092e1fd41ee840f15f21c545958d35162300ec3f1c10121151c563ce810f0bfa455c09c872908c611943128627040a0554210867f0a361f8c334871502e52be63ce8a3d04322de457c8b6d021e17f402d872908c611942618421080e11245b942fb87820f0c17d8c2b17190bee01c8a3d04961f2c39a87750e0e354c17d83c107860f14049829d0b220bd217dc3c7189a0f041e18c6f18f2043c246860902761fd417d81951622003400d91709aa700e451e824b0f9631341e083c31aa630ac6b14d53947a16e41e083c3021e12346a982f4a6bf040459e4d538bee18246a9535da6b600e451e85b9189a0f041e183c506460bcc17a8109003617dc2c88609053a2e3463c8d63091a354c1748ca49aa70f1c51e82190e5a1e7439484650baa13b49818d52a6b70b841e083c326b6497498f832317694d6e6268d19079a2d9c51e85b904960b8410c83c107860f14179925d05ea4c7c084801b176a17dc2c88035091e0a743e58c630e5a1e7439484650baa13b49818d12a6b3318c9abc2c119114c761e083c50bba4c72647c40f191d470603891c10b914d569aa802d004e2d9a9aacb1f00662be298dcb5326362dca9a9c5b70b914d4630391c2a69f0c641918baca69b0f041e29342a697071c06653498ad6074a9a3c6630c494d16042808718c64c6c6895343857a177414e53418efe1c6a8b2c5d522ca46ba99fc34913a54cf61e1912ca677198c89653398b1217ba99bd3370b4616845fe53379a4a16a460d533582024992999c5db23154cc62d586af0c714b2e9658974a65f0f0c1ab532d8cd22952958c03502d20974958532b8b2218ea994c08501694c9e0048015028d4b261e192c8a64b0c3465953238e5e1b849715239a47208aa990c04f02d201ca98fc3c1078634ac6158cb2a63b024c14e531b87820f1498cc5e3013e0a7298bc02b061a1f2a98ad2210b914c4e0069144a6231b6c396822aa61f162421752238b46488c3e5530d86d646ba974c10d06164ba2985c72d0e6a1b6c38380a902751f6639686dd0fb14c263d28734a60f1ba439a5305806a0c5c0b492e8a607176c8c2530180f24bfe00980c68977011425d83e0a5fb11243d143f78b6e0fda979c4f723094bbe02d840aa5bb16bc1ef52d18ad6138a961c1950d320eca629c4ad07c1188e39987d10c4512e625c83de989b0f041e181270c260bea623c56b09d5310e46282d1145d30de1e083c525dd30ce1e083c524352f7609c91ed0c4928f651e8bdc985f071c1d64c2b8c120bd25ccc56b0a952c3600d81468df31be43984a3da5a230ac51e82ff185e0c3497d8c52947b4b749688c2b2586090c1e18c4d0b464bcc61b80390f961cd439987750fa228f420a8b0d06b6198c33c8c530bfe189424b848309162e64621803d25bd28f61e083c307ba28f4522848305ce4bec629849709222e64623808106b6072c3318c33257e188a97dc3c325f319e41ad52f78392448a97ac6070d5e1902979d2c325e34bb413752ef81260a52976c03f25d716b48a052e98272453c3e543fd882616dc02783fca5cf16bc1f252e5806a))) (q (q (ReplayFast.packedGroup 6 0x43410e8b5305ce2d84193824704561cb48a1875305d615dc2fb860104822de4024805516da0f041e284c90816470c2c4847980360a72173c2e70926125c5c08b8d0d66288a173c16716ba08745a9810d061616a401c83c7147a0f041e183c5147e291c50f82e7045e08ac396873718410876086830b043a0ad651e83c107860f1451f8a47144a287a10ec10d061616a401c848d0926125c5bc8b81171a181c10e8b6104ff19e48d4421d947a0c9c123822b0e5a450c3a9877905d608742bd8577047a090413f804900aa2db4264840708f2110c27684f7084e2dca118c231056a2e9c249849719824c0466642b584620ad433789bb09262f4a4ddc231056a19bc4dd8d69092e4c046ba49bb947a2f349808a7b17b226ec1228ba09377122c5e385a9007228f411589d50e5a15d42d885bd0ef22eec26484050816110c00a847b09da13dc5e0808d084d19be51e824b0b7219bc4dd8bcd13aa4c045ec49d58b5200e41e38a3d043217fc186848b04562f1c39687290ba217549798bc0937728f42dc824b0b5200e42488bd925f62eb419382ff04561cb48a18a19047919be51e824b0b5200e41e1830b0926125c115872d22860da40e68d6f25f228f42dc8ce3064e456c11e436987822a5a15ac27d173e124c24b8c73260231e2118c27d04622e7c13e8c5d06162932140c3c10e6a1ccc38387d102764b0c313427d856a30da118c231147a303c5d38ccd06460f1463f82c1143d08ce5d38ccd064616a401c83c7147a092c11587350eea0f743fa840f16322c4465c4231981e16a401c83c7147a29ec4dd810d0462092c974822b0e5a1cd439987530e0e1dd43e8813b0fea065410282330bfe189c31282ed04f714bc36a872284672cf49af8af28463303c4dd8a7b071a08c46078a7b0b5200e41e3828105423292118c10d0b5200e41e38a3d04320f041e285ff06521f84115829f13aa08c4119822f144e09ec13e915e865317fc086872d0e6a1ccc3a987070fa20bac17687bb0272189c312832706520da4102852f0daa06a433787f30e3926ee53d85a900720f1c99d89bb05422e8238ac5a9007228f4125920f0e2926ee4ea8a3d07820f144ef89bb05ca289613f8a248e2b16a41e387f50e2a2c0253dc30d06162f62512c5a900720f1c10c822f046e4c424eac3c107860f1453d8a2504f2275299dc29f0501318608a8c60850308b4140872ca6030f040e692f58d660ec28adc2c11935318630084648bf70ee40b385fb19de2d8c01c85a9195e2ec41858d5d0e5a0f1c98e8c6105021234249849719f634045228d06850328f410c83c107860f1451f8a47143e0b9c1404d5d947a08ac1228c848bf70ee40b385fb16ce2d745a180390b520c145f6822d0e5a1cdc6ae513d86ca2d4c08683c707860f140d1839917021abc5438a3105ce308651e821907820f146104d5d821a0f1c51c89c31aba0d946378b529abb0f1c51e821907820f1450d82370db6020c9a64c6f947a08641e083c505ce2874610c239046e1c9436d85d101060a725f6c29f054e30cc5a945fb8772059c2fd8bec982b0a7c1538c3718c52fb60b38cb3060a28f41e083c5263a318c1b2935714350d4e1938352972728f4115822d048a0a7c1538c3718b128661608ba08bf70f042fd8b93174e0c14523836514312e4e18e8a4c8bf717ec5d38497199a123465e86070926330457bc6af15df16ac32045fb8bf62864246849709264c7463c8c6f18e629162d592f4944719e431e4a19a63a2e7a2fdc30506ca0f041ec8a448773059c5fe83b914462fdc5f88bed0bf60c2450c45fb8782288c5fb816717da2d2498e8be106ca28f41e285fb1435288e0b38bed17fa0ee45118bf094db13bc5364a2396920f045118b93038e2a5e15d83ac94472d24511810d15ee1fac6078c210bfe0c3c5778a96981f0f045024af796920f043838af7140a308257bc3c10f762bbc0ca83ac952f169401b83c10c4e1a641d98195039a04ec60a87050ee60f7421a8c09012a176c60d842f081e2a5a577c2bb16912a5e2248c0294472a5c60784830782288c60a81cd07621acc6108497172604748914a978916286697d8c2087732d241e083b914322a5c5778c0f091a2e4c0e383b095df2a5c50c83c114460ec40e68c14952f2a5c5f64a1997da286454bcbf705fa28f41938a3894332fb454b8c0f147a0c9c1e083c3078a288c60a86b3039a30841d68303056a28642fd8be09447124c5c9804114452a5e245848518421acc60a4a39878628ea511c1c722790ee65f68a3d064e2d241dc85a5184228e41808a23172528e698e8be1078228e41b28bf7140b1ac45024a3987820f0c51c43b997da28f41938b4907860ee45c98a23147e2fb41dc8b491726288c25b8c21152e128c6074a978bfe28f419383c3022a0bac3a987e726761892511ca3d064e0f041e183c505fa2fdc0e383ad056a2f845f382c114450ee61dc8b4894f31bb43bb48e382d2238a51bc23d0aee0baa1dccbe717da0c0451e832707860f1498e8be1058228620b3c16707722d22368c6db0e010ee662683c107860f14179925d05ea006c2c88609053a2f841dc86d1140b0aec1d746d1981e2ff45c9848d07821b441e282bb075a07348998c1509824c0c60484ef152e28dc13c8a0487730f042c883c5053a2f846108b93147a2fdc19083b90bf7) (ReplayFast.packedGroup 6 0x29e0128b810b4e120c2f98323007e2e4c2e885fd079a1c2439b915702721f84115819b03420aa4053800702a22e7c2be87d10dce189c31284650cfe1b541a888010d412e7e01f82350bba37225c0c03f0bb62e025c9c217043617746d84b819b7e2de621c8a6c96db12b470f4b3d895a377a536c4ad1b85291e523830d061e364a523cd9b064636d23e7c03f148e38946e380451b5a043c90084830b5a0094006800b08b6176c21884ed14da1d0c3ce846518c215ec2b985f71bee17cc7098b3d0f9e378c145836305f129b6900800b007e371c0228dad021e00943968b6d06160c746fb8e130f9e29b47184b6d8e02120c5b6813a948f00fc9008439148d2dce1228dd496db0684523c4ad1c5d1f3e14f82a91bc6191e2ee8b368be70acc52344f1827611943ce8700881b102c6d143f18baa17f42d3821715fe2c0c1e6822d0e5a1ccc3a1872907e21f4414484ef09e218942f9862687e30f343bc879d0e52109c22f844307e2130c2068da28be717cc36a864722f21f3a5a1c31f056608b259ec5dd056e2cac957829a966f0dbc14d4b2b8d6a29ea58cc321033e455a54bc6890a0929ee2ee82b70bdd29b62d1822904963752523c31d033e45441164a398bb610ba51bc5e30861289e9108228944b277c3694a1f8a82061c2a54a198a82152c502c1870a19277e275865309c527561b782f88eaf16dc209804f07f51cf62dc926e8e2b1bb439246df8b6e104c2e5466fa28e1b7a333c7a70e1204e22fdc65f25290ca62c0857f08921024173c013085d0ad601c822c85030ea4939427d851e06341c14233847e0b6c3a7873c84632d7411882ff046509ee1228228846312dc1188b6304f62e042d48039147a09f498d828116f2181c97d92e116c22db419382470b7a01541158241228e1cba140c485022a0ad213ecb810d9607d420d850b259e2de42428a6c84f70f040e592f484634bec5f680390b5208b439687530462450c51e8b61064e091c13d82eb0aee17dc300824116f201549708b6c84f728f400182410b722e1a119d2fb16c108c625584bd16f22e043008115086a0bb41b2931a843b0ee40b3821d09060a0401c85a9046208cc13d8b5d16862d8c5f6830b021a08b439687350e6e1d4c383813b034644f45c082ed094e18045bc427b84f609f4182830b176109f613d85a90072120c1738bb11aba043439687350f3a1c1c09d8483094212bc67d827d1a010b9e13d85a90072120c51e83c317261cb439a879d0e0e28e41938329021a04ec97c82e6865328f41e083c50e2909ee2d48039174e32bc18e8b930e6a1c1c2fd81a30ead08ce2d480390906199c194827b195e33345c987350e661c1c3e88caf174e120c4ea866f197a455c2fe82328cdf32bc5d3866f03da07d449a849d03a527561e08a428cdf068c337427b8b5200e41e38483078209ec5ec8d07021a2e4c3968737148628e41b28c6f18f109ee51e83c1078a09ec5d88715a63a2e7c1b28a19143509ee2ff85a9007228f41e1810d04f6357439687330ea61f441758625064e198c1ad8cd084f704342ff85a9007209ec5c943298cce16a401c8b5d16862d8c5f68b8d021a08b42ff827b8e5a1cd439987530e0e1f4417687bb04670e6431342318502087424183b902ce08cc13d832916ba2d0c1188b8c865309ec241866706521ccc3e887350e0e16a401c83c107860aec38a83ad075e065434c813b021a3334655912d0cc618a213dc5a900720f04502827a8eaf12bc66045fb890604ec08784a119790ca62d48039165628f2173c483094212bc66f8ce304fb146c630427b947a2d745a18b61021a0c2c193824704561cb43a982eb0c0212845bc423387720a042d48039043a120c0b3823316ba2d0c086830b04622e34173914f0bf508c62ff830b021a0e342d48039147a08c414f82b7045a2d4c5ab872d0e6a1ccc19482450ea61c1c3e892e905da1eec3138625040a09ea118ca3d166e08c2119c3b905020874241816705760a1c333871504fa08cc663427d85760a1c13e8a3d078a1d5c63c8ca505420b044db4757821a0aec51e85ff046209143a3c24b19411c56333871517a519be24e8cc08ccf29ec5d38323199917ee1e083c3045a08ac14f8243075e18cc1ac42e789060f041e1813b032a17ea140c21d09060ee40b38cb316ce2ed417382808bf70ec4319835a85cf04341858a3d05760a1c69585ff0cce08c2143c3c125a50a066598a3d176a0a041938cd5021a0c2c01a8cef05ce2e4c2b88573263a318c153836525720bb411787570e8e0a1a173ccef19662ed4086830b006a120c1e187350e661c1c3e8813b0346347c2578d2b06b6169c2ff9346850328f4333810d061600d439d8d2b050233bc1738c1504490b9e08684830e5a1cd43a9870705d604ec30081a31a32129c68f4281806a0c2c0868a3d05ce0da210ec3b902ce28f42fd821d19662d9c5da827d006a0c2c0868c63050219bc9ab83689377006c064473b8b4e17fc11582eb0ea61cb2337c66714790da61b4872d045615cc2b782eb0e7608f21b4d1430ea628da140c3b905022d9c0b38cb3147a0c9c66a83691a5619e4358863c86d3125468f81cd06d10b9e13e935885032d9c140816719660c2c1e28a1e850309f46319357147908c601a85a7050208aa10ec5fb0772059c51e80390b5208c45ae8b430616)) (q (ReplayFast.packedGroup 6 0x55410686d723ee47f261bc351229930863f48624983f128c58340078ab615742038c51009208640034b5b892e122c5ad8bd6982b127c2ac855b08f64724607c58326252fb633c91ca978f156c2ae857c978315fc99c4bbb8646307a5d8c5ad23f12e4e18785570ab248445c985410a8634a434c81950b4a189c8f687ba966f155c2ac8b3696db12bc5b64ba78d5e155c2ac84bd0a812e7e2ab81ef03ee15642a185d3039d2e4e2ad85590906125c2478d291ac20f84006847a970316b45bec4ad07bd2de62c8848096db155c2ac85408a8b1acc2a24b5f8d32151a5adcb071ac12cf61b783ae9603156c2ac88da922f011425a8146922b155c2ad84e8922747b4313419b8336245c48985271229245e28a851d122d2bfe3a48d50900308040f785ad25aa47e408347db83ba15a23b5c407080a00242bf91408b770b0411f45658fa21f6a27acb8b0b76168427a8b6510021dac5a3803715fe0f743bb87710e121cdc37085650cc6472c5808b3d172212bc5c281a302760c745a64b3d96ca0c841158b4c9603156c2ac8109021e04345be8b5f0c2612023b5cb8b16021dac27a855703de07dc2ac808103aa2cde35785408ed72c045838b7d171620042dd85a10aae156c5c8876b09160f743b886e10aca2cc633184e4960f156c2ac88dc96032e2c27a8b650b76168424184b1096e128c5c28b9116fa1a6c2fe876b07ba1dcc3e88627063e2d3257fc483092e12345c88b7d14db181c8e448dd823a11ea46dc3d5232913d627a8801969a096c5ad475f8d6a072c2a244f58ed616ec2d0875f0e921dbc3bb877109ea1e7439b86e1170a15943e78663168e20045c88b4d11b30c8c11548018ab2157435891ab235218f42c886070c122e142418b7d16be3184277842b16ed1ff62ab855b0fd3198c27447cf8962174a3b5c03916991d7e3a484f5170a174c24184b107ba00dc5a347498ab215742f8c5db0855174e2ab85590d6a15022ddc55b0aba10542078afd16e215f602d84068acb16842ad855d25c62dc45a885b90b961054203805b15f913d621a843b16ed103636b86a487771a540c88388869341dc74542eb9c6e3c5421b8f10858f148c33591dd23f90a2e2a785210c32159411ad1dd0cd5066e46c88dd11b5029e01f8045001a002c90087cf014e066c5858b07046a291c25683f11b86116c9578431087236fa142c29f0bdd08d601f80451b26043c2fe8483004a002c1428dbf086213b423287a70e1208d2142c03f16f108d68ab81a114d9066e3e785fd2402120c01282170b4e0a1411a83230be60a2c170819b05521f8439687350e661d0c3ce87070fa211948ab86270c4a065c0d086d50cfe1a8440387fd0ed61d8c98684f48337009414287cf0b4e480424182350be60c8c10b85fd007e0f3416387e10fd21cb439a87330f3a1c1c3e8846508c6455c31386250aa205540cd819703421b5433f86490d42200c40387b30ed6131c27a80870dd201440f284ad16610b1e1458025050a1f3c9008483046a0c8c05385fd0b5a010c01f804500160a7c17582c70e0e455c59e829b06de12b48ec42c78b4e1fac206428b804a0a143e785a72402120c11a8323014e17f42d6803f00160b1c14f82a905160bae14f83230b4e17f40d0813b0bde1c1c34c87eb0c4d0a2e241828b167a0a6c1b182ed0ea61f9c20642c7804a169c24185f30646085c2fe803f0fc21fa439687350e66450c3a9879d0e0e1f44232846322ae189c312855102aa066c0cb81a10cfe1b54324828b05da0bac1dd8349229a05cc38587590ec61ebc37587cd2546487426382c70b76092c1fac055047d0a2e2568df4846b0a143e785a7014e17f49008483007e0114012800b0516291c11a82af1b3108d611a822c8517002c022803f014e0fd414287cf0b4e17f49008483004a0a2c11482358e5a1e7423284ed086236942778234850b1f3c053803f008a00940058115021e366c142872d07ea169c114828b9b3209146ca4285821e011401f87cf2402029c1428319063e367c00581151b362c1458081110006003422d828b0d6a36a421c8da508624abc1f8c60d05f10a2e022803f22862bfc58185a7042e17f42d68025079a29ec6cb8d991b560ba412d872f0dc20fc439485c70ba619941458d9487e316e46ca42858016011401f810f022a366c1fa85a70bfa120c012822d0e661f4431382850d3608d2142c00b001a011401f85ad0bfa043c08a8d9b0e86169c01283f5045a1ccc3e88d9f0afa120c3138699000a0a1401f80451b3e120c2fe85a7004a08b439987d10c4e1a642d6800b0012116c2c5861114f6365c1f88da5086212b49578509030e0ec22bec4830b4e103631386990bdd0fd614f82b30552367c59b8d96850b0a7c53d82f91b2e36641b1828505823652145c23f048217c4325875e814f480401f80450bb6029c0878da5087208d62568da8814f48043e785db0b2217442fe8483007e0114012800d00120f340538d931b4a085c2d3808707ea1cb42be8a47063e0be46cf836306de365c6ca82a9051608a48b28749046a1ba21fac5890ba20f343ce87290db6118c26183f5081915f611682a90bba365a053c7cf2402029c5c085a7064600fc5c985d10bfa120c01283cd0f4e1c94231857d0b6e0fd498587e1055217746f0457d80121624261840b0bb600fc70e843916d9) (ReplayFast.packedGroup 6 0x4c5c39987d1061a17fc2d185570ab63082613cc1f083d2fae020831105fe30d461681c7023605221f3c5af07cd2f16203800922892c1e087810d160e31143098c2c977709842d18317260a000c9584b078ab61564084810f09023112578c31b26591e9621b87491a651c6e2ab855d19991c0e24786248de31d0461646c983461a6c21146c584c208aa2dac679122916ce963822a8af31bc438144f58392150a1b3cbc7187d08f62d882270b7216dc61f42278ab61574202411384c24c5a088cba5000e13d42dc8b51000e13d42dc85d30b6e315c2da85b30aee15e42d88575047a107c08d855900824c0c67186c9174e168c10b811b160215345788c45187e309c61a9199011a0a9c18f804900b62c5c587822700561cb439a87330dd21d0c37987d10222044c8d7828900e601c41b380d30416051c38b84830d8a199431246c98082001c2dc85b718ae16c42d185dd0572024c61f829b23320dbc024805b186a2c5c587831f005608ac39a86f322da01c227ac007047a168c20f811b1602174c5d282010ab213d45c88d6700824c0c6ab8c570496050c0a381c70392120c6b984ef0d921bbe15c8bba8d93342c5808d67079a085c36481f718fa0e242ea82a705f217dc394871b0e5a1e94114800108c9165e8a186ee89eb001c11e85a3083e046c36481f7160e13d40208143038e2fac14f82b901762f141c4859724ba012419285c90fae1f7c8a187370482089c18f8c3497d7107c08d84f50ba62fac65d44f5883e2e9427a891716d532ee08d86c903ee01040a181c9038e0e2435b82f9185316442c185ee97d7107c08d8ba503de07dc2ee9279052e0a646cd836f0016364a5a3c039247108f620f8b010ba62e940038201169a3094609859f0bfa08f468f8b47177746d493c4b478ab24c0c6068be50baa086c2cf8b01182617f41e6804102361c943a58b47174f071c0a14b4797ca15649818c0d17f62f7c5f5821b05460b043f2423d8ab24c0c6068b0118260f3436481f705760ae45f5838917ca497410d85d5064a2f7c2dc825105821c94376823c8ba7107c5d285590ba62d3498184bf174e3034600843518312c1e10091b48ba7107c5a385d3160e2e9c59b8ce505fe0c446628d050236071c25b9122960f107c5d28d9b1709174e5a380070b46107c5d285590ba61cac9818b071776338c68b8039090a0f743b7877722861cdc65f8c4119f2092c182822919760a7c153874118da0c942ee809318520a6265fc559260616ac3588c9505d229ec6364c29857e08f2583cb07096e2cdc67082ff062232fc67f811b038e448a59bc679166d2c5e12d8261162d2f1612d824b18512eee277841f0aae156425b8ac30a3e2b325cecb9d05fe0c446584b9d99a60c146564b938dea1e025a3c41f000e2d1c5c986630b4616ac25f8ccb191a096c2e587df0e6e089c15682a119e6244c6334b93968e198c20f8ba5000e156427a93031726096c12f8ba7193e15649818679086a33725c9c0390b4608ac39786e10b96338c5d3843517752d1e20f8b378aae156c25b84e0960f12ac583472b89ea2daa2e9c4bf083f2e940038b47172e174c20f85a30ba64ad45dc80391baa15649818bc507ba10d42418b3717a1174e67d8bb11771107e5d28b47000e33045dc8b9700722f6c6df855926062f141e585a3042e2e746ea83dd086a120c5e885d317660c7c20f8b930e55107e2ac855d0842107c5334dd58ee22e4e37085a3173a2e4c2e44dc98ab2157404a84329b7f156c2ac85fd0bfe2f2c46d8baa8acb18942b285c69b6b07242ab85590962150a6d2c1cb0101366e27a84bb89762daa6cbc1c7076d36562508a6c894f129c5364cfb99f6103c5df4d9383aa050a5d2c749174935e62ab85590ebd35b608d814298c300c42d182af04b608a25d2cba518c212c463c45c58b8a1dc26b0c5b9009a095411f4d5d8b4645a26a8c5a3045115160e585570ab212f42a24d3f8bba0a6a694c4a9160d347e2dc8bde9a3312b45cf4c61974a31845e24cfb8ab6157420a840700b62c12630c0a303de07dc63081cf19f612b42e94c6198c233ee21b8bb898c3155c2ac84ad0a852e966308ba4973b16e45ce4cd58ab615743b54c6198c212d463c4c6198c210ec66a4ce38b72310266fc5a1082a09842e54cd58872345a665c5b9187531866a58c79096a10dc6914bd7855e327a5ddc5b918952e965e8843917892e4e12d8ba49717168c018822c96b713bc63045c58dc2171259dc60915ff046c17c49138d6229ea15ac5a905691fae2ac855d2325001e0038c79095e35b46608d29086a2bfa003c5570ab615646bc8cc11a521d242d28d51086a10dc6b68b8b000e2d6c2a18541032a072434c8bd7006e2eec2118d6107aa46548e48ccb0bee2e4a211c5fd1226455a003ccc11a521d246a884351ada35e42d285570ab6120c66f8bd7177612746b085fd1842337c5eb8cc11a521d246a884351ada335459d849d1ac2043c6bc85fd005a120c2d283c70fce1fac3f6879d0eea11941ee84230822001a66fccc11a521d246a88435096235b266accc11a521d246a8855d0aae10dc5c58ccd82021162629c04318a533062ab855d1003200422c4cbd8856160496a46e58dce1b9265cc4ad09c532ae2418c798aae156c2714007800e34fa639c55922ae189c5afc19516bd31be25891ca98bb)))) (q (q (q (ReplayFast.packedGroup 6 0x464e90b8446a2d70554263916b02e5463e1ad826c898f055426351779f86096470c517583e20cea8b7c34f12f1131e1f58649098d307e60a8eec8fef307c3fb516d882a104c7de406fa2ea01ba8b4c5b7244545963c38162a297452c0b9513b8b7a0ffa7e7c4ad0eaa127c7ae810f22313e760158ce30826013c8bb4df782c20ce26bfcd7f1cf6104c73f4da589623692523c03904550bee17d872c87eb005403c4371841e15a40eed13b01e1076e2de83f4835b048c1b841ab948e36b41858df682eb06ac0ed81ac82e305d40ee8170834f07840d34ee58a4e2a148c781ac8acf1b5c2b34e31898613a2710c1890c851ce601d87390076366c164424d84ca09347b84dc7861e3b623fbcfcf1dca0c3c7ce479b812a032239cc0e101911c4e2098e588dc706441c544459b5e09446e242358b72358439c85c882ff291c6e341318c3608d42b4408b9c4238c42078e1a80c7186c36a80d50aaa082c33587f70fe21c4c3cd81e525821f340b78173088a042c045867f025a04c4031817f0dc50ed60c881870769457e02f84d108150dc61b882f88eb708343ad515b82a649223adc64b02a61b642b487c50e1e1d6c3f9832b02de0c3c33551519e8e30b47b0514f8daa186c335514780b20cea8a2c6d9227b08342b45077808241da3a2c153242508fe3a2823e9b2b002c6ca4969893e17ea4b2c96512d2258a899d2190ad125a61f58968a24747dc2b450b787d6131a856c1f9020d28264e48a0b0c36282283bc1c70286031600d80c49e4b07340654f2382421202745c9c30c3e2792712c9eb13860d3c4774931826624c270fc4af09d5387633c84ea9bc747742b44ddf86a223ba6eac1011b7137264e18dbf93ba0e4c4f64d9b81260322368c6d1027536560098078942f187c30e8a169b27079c0f981068b2f00b420a804d1ac2165c0384d5d8202355e01d80c89a3f08440e74cff881e3aba67dc05b081133e61088106981f303c3b847ff83e61ffa679c20d245d03de10580f695f3167c57c423182ce08c21b3c48906cd1cee186873a8be700c42f9428b8daa0a2a5f5c5132525159e1c985668a2b048c5f5417b8a2a05ea362c5a30d89174e01a85d2947f168451f4ce5878245ba58cc02f16311a0e06b922882fb05f43414ce38056357239ec2550e7933861cc92a8950b082454247f5878e1fd23f2c21b0fc91f8610b87e099bb0ae493c4ccd89564b3a665c559226531460888c50997f208c167882899770ebc1db81850715108e247842298fb4a6412b82651b8931ce27b843082931e1c0a44c6f807a051a1a9c24705fe0d4a625c53718950cae325832a98af024c04782c88f3347f43cc8446989711a4622c1870a1131060368345252130fe02f8406987707c40f481d088ef00540ad8476986b01741014c3184c609a494f40db8422036c1014c2d8922125c7ae4c27821a1882610c5b9047d307e60f830d06163d3a60fcf23064642b260acc15216e0c8c7924c15861a0c2c7b0423184622d9a5f5c1f703ea0fc25d3cba717d62934096890897d704d409788fc974f235c49a813312892d6e2f1809f0a7210c25a8c09305352c3e0bb81f323c105ee0bd8b0e966308240d34b0f841206a2583c6d9251d108e01a8323084529b6191830f17dd28fe20791f28fd30ae406446f18c1218ea310c03522a208aa2e9c317045504460898621174a107c5a88c1f188a04443788cc11876103c2e946f198ae122c2438c3b18a6312a088c621083e2e945a88bdf0de2307c62285a3042e044c1e4823d0fd2315c2fe8a3f1876103c58791f107ba198c3b78c6f0f3a1ca462585d11b9231040888b5b185928fe25a92108fd3188420f8ba516a22f7c37885a302262cdc618825f0fd230ec2078b0f24711fa6310841f096e2e949088b508de301043788c57061a0c7c6168c3502362e9a378c1fd0d9a2cdc618833905fe1bc2310c11319562c1c6608c3b0b42103c5f5862118ae1fa48ea8bdf062e2fb461847e98c42315c5f58cab0226330461d840f161e16841ee87710dc207f436687e92396198c33c92e318620ce41a28a3e8fd3188462b8beb1956044c6608c3b081e2c3c2d083dd0ee21b848e586630cf24b8c1a58c308c432fac6558113198230ec2078b0f0b420f743b987d10fd231142ab855b0bfa29b434c8b310c4129b66608c3b17d6155c2ac854114da312a5f5ccab0226330461d840f161e16841ee87730fa21ddc38487e9188a2fac62584af18ae30541918bde982b17f42ab8c7297d7330461d8a6d886a1d2462047e99956044c60a8c3b0b422c3c2078c151876156c2ac83d5232a30b42ab8a6d0942315c18785ff0fd247c2536cc151876156c2ac83d5232a30b42ab84e114da47243318c570bee0c3c8f84b0f80722f7a3bfc2170fc246743f246c98efe1cd223dc0292641044e0898bde86cf0c84364411398f211ec6228beb18ae17f41b38b0f005609842d185570ab6120c0898415187612d420f832304561ccc3e88c2082272fac62b8367161e00ac2d18c270d8a044c19181111859309e1b38b0f04c2168c11e9314981f1b842e44beb86ce2c3c1308c0f174a107c6558b51096e2cdc618827517d625f2607ccab06ce2c3c1308b07260a16d4618447b88f6365462b447b8ab615641ea9195185a309c61f8483092e11ec8e48c0f187530fe1b38b0f04c2) (ReplayFast.packedGroup 6 0x432a873c48509224472412d075104926d695e9258935729544d5861f13693fde12282571fed01ee007801700f5436688b911f09de4472706d0d921ce10547064a8b93ca2a2c526458f8b1e4b0a9c2ca49073a2a926e9cdd320f6425c24b8f18a707124c83c5371a0ca4dc47c35381a0f610546f74c8f9912323c650537fa0f642442468f18a6fb177c215413d8b52123408792e4826f04f40008136a6f7085c124804d26f34c1c1125377834206947875375923e266c1cc8988a6e7103c83550219d220aa4810508da0fa3a4421b908c8847169c211533b8db24cea5c9c65f1725482e2fa920a88ef195c23b46c580561b1229cc6890a7137de32f8df6a4eb0ea493a4feb9d523a842078e9e848f3fac1238f92a6e3092c7f151f5841a47d29b5c00d002a01f28e8c00f002e01f2809c039006638ca803d1e91ca918a62d28037092e401c314480fa6d6203c8e84dd19ba241c26e9cdd31e3a12447884dd3892a124c83f4dd19f12092c7f24dcb9ba2374c130824920252a060aa8a80888b11146e5536f9b06105474f529da0ca416c20a8de6a42f361c6c4cd89081e363a886c415082244327bfcf831ef6122c7bf51e99f6210dc7da4f71a3d228e2715c491090a38aa6e8cdd11b86092c7164dd39fba09547b745978582165a222cf71242e11126dbc5a51fc10d1e1a389d29b5f4a6c6e68dc51b5e094c6db4dcd9b9a097c1238dd29b9b3734701529b98624a6a8bdc261253937361258dcca2ab00b48aa459784aa165a6d3d17b1b42369c2458daca2f745ec24b848d1c5545ee70d848f1c2937c62ff86269b9745ec6f88dcb1b6545ee9b7917b1ec54dbe13082491fd54db66f8825f1b654dae8e8848f092e41e26e5c2610496372a9b4c5fd0c4d3fee7fd8e111b72092c6e74ffb9ff63ee412a8f669ff709241308ffaa6cf3bec94c5085a04241c41538f92a0eb41d46f88ded081e37aa83ad0850826105483a466f821e19ba9b2c6f904494d8e26484e2926324c4477530191ae4c02066c00f003a0332960cf5909163d12407c80f1e2d3b162088ec4a38b477c96091c488db13ac23684e89bc71e3c3e1446f88de152a583c64b068604c636c813086d71b646f18b0686570cac0f0836a8d3f1864290869ea51f01e41374649843e0af2031c34f0c920554031514b82aa452c9475361896213aa408c6d510214d7e29d86b6a6bb0e441c98948a3ab14cc8ff51b78a520f642b59102a29f46dc8a747f18fe2453a84dc20f23a93ca6794909b06163e9224cc1330c3e12620eec1dd23f94d3e53f91dca18b2a8c9a789049c0b381420890c4a6b70d3c1b8513b80aa44ea9acc03b00f10dc636c8069242a078c1b85357801e0074063534f869e292297fc00925fd4d1e0ea84b1039d4cfe2079352a67b103c3fb533b8daa2aea99cc43508763b2a996c4c109d54c8614780a09c4306347105133a266106298ec16106b54c6e4a38a8d07322aea98bc60905ed4ac61a792b091af082410688d6a627298c530851314bd4c464a1839f15494c3610880c1020d42b60f490aca6171304273530591fa235c1cf8910a60324341028946a5eb148c4a452f3a206447c207910a8fb70fac22387970f261ecc3e087db216d0246048808f04054ba602e8408a5c7026c101490987b22422970c3a114ad4b4e43882d111f519ae30d86d90cd54b3e3588640a587005c204447388e61852960c18d0531069e36b812d034d4ac636a82092561467e0bc8391233d069e29381a6a3bb01040a1466da3ba19b2958c39f2561069e10291fd0f8a1f0c387918d034e05ba958c5270c3619ae33591fca55310242fd52a38ad6434a94fc56b1e6145ae105916aa3eb47d40b64b9382c22e4c2fd4fcd873e24b25c9c613067524c699f89ea91eb2e4c0bf441787b2105a46acfcd08223f0a338c93111d623d409a88d48cdb19c435d866c98fb31f41319298a52b28a416888bc859f28ac1678992a527230c1688a2ca523061c23f52798dae148c2b049ad8c3a186c4d6466b8f8a1f0c3f987d30cd646de35f91b6a4e7025c14c524993da28c4167899a95932b4c564861d14c5490e0be9233a4661a0a620c1531881464e0998ee5841a054c772415781ae055c8c952398c3e29528f8ca2d059e265a3d6c61b23e1126e29483d90266187c351849b0f5a201a917c8e5059e23ea914c4db1325464e1f5864d232528be4cc82cf145d48764c782cf145147ce27491f309d548660a9920ea42f096c1228dd2a41f1b5c90951f78fa61a72163c6d50a46083434f86bf058d47ce23485faa3e31b54291820d08193dc6133824f04b23dc28f6c3d9088114e629c91fea2d701a48b551e18db20e7430d85230d49475636c8568925f02bc49751cb803600540754ee5a3ee158a598c12d04160e7c77280ef150922a659891cb11360b3c45451cb911e2cc659882d505a626e2598c96105a225ba542c12d073e2a1429387c50f861c3c8c6816d03c22cc28e4c50d235312742a5440da48610328c3c6d90c36461a8cecc150fee104c0bf519982ae13128c3c527150a0e7c8c34931a33224c44955199825a04bc4e44fa19f060a947314c1f841a082c4494b9384ce09645c94c15982a2e4e60f8fa11fc106ae02783fd172601c20bfc1ab02fd39d68cc8e53054239d28ccc2af054a3dda8cac2a51cad3e8618783231f41)) (q (ReplayFast.packedGroup 6 0xae45a84869913a2ff4443806d10d12ff6035806911bd22764b1889d00ce23c25eed05706163c72172c2e51f892f5e349838a925f24bc44e4bd189f64df25dac32908924504004800b261e10225c2c4430ead2d9e186831f06463c7a0d4c1a906160c7485141a99e7e0c14793417982f20e640d44b4384c23e7259ac19f163f24d49ae894095eb12fc1124a958582358250dc59108fd26de2ad922a86070c0c52a493f890602046e9491382c2197c19d44718bfa043c5ee418b831611c428348118b4e2d0a3f8c00b25d513c608785f3063a15cc278476585a2034c079475d861e3e52195c39306550a5614a809725c51d4e1b083388df3176c218423184622d222a6d16504050fce2ca85870bdd0b9679090a906163d2216dc5a11b6d0b5e018822d0df202d211dd235039d089664483c505b608946198c6307e60a8c4dc422585b632241e083c517fa08ec1f985dd05720a745b38225063e0c1498f422597fa00c400d8a3d048a0a7c112872d0e6a1bec1728cb305ae15340ca86eb8036002c0a1454d97fa00c41e283c107e64c646898087016a03b40778d95163d0da62dc85c885af0f141e083f32632344c04383cb071a28f410c81ed07862ed4808819f021a1b6c11b893e84772ff414f82db07820f142a68c632632177415c8d13053a2d9c1e5808716ce00c400d8c89147a09141728cb3060a0b5c11283690e5a000c8a1823a85cb0f041e182f285af2d9c64483c1078a0c1450d8a3d048a00c4182822505ca4dec58f82d701da365216bc7310e9e0b5a2a6cbfd071a0f041e28277057a028c0b38cb306ca0c1450d42db991228f4677864718c60fcc16d8b1f009a093c375829f05762d9c9aa828917f90b6e6448cef0c8e0fcc6318a3d1a4a0944375829f05762d9c5fe9345006231842a6872d0e6201543a1874f1a1a1f946898c890c8e0fcc16d87278892365451c42db81da0b6a375ccef0dd63224677864707e60f1463182a517fa0a1c6958727176a0c8c4db472787820f0c1e289b724ba4c92375c3c116ce30bc10e4647856e30ca2a6cc63147a0fcc122823e87e728f41608c6283cb0dfc28a41578bea055a0cbd3771c6e068c74240538436021436d4051983201440298bb11a45014e0298b3517a216a43238007276e08f498a8ce280a71c6c028d3b70ea62cd42ac855d1226348c0288cbd1a9501463a98b351226348c02885a725b635ca028cb850ea62cd44898d23178e34ec5d28cab25b635cc9da8647006208a439987d10e6a1c1c396879d0e86021c1e4821715ea155c2a6855d0fe20c8c37485f325ca04ec313923900aa014c0288d05040a065c375872703ca1f043b2875d10224a5c39d8cc519c22c048d78d5b18ea118c1b783f31529244e5c284370e92352a3a9c0610402155c0f7855d020e1162323c7530c8e16ac64f82ad122634125e8c415000d191e323875398ea0a8464f46478c8e2f5c5c246479ae62f4419187f127724ed414f80930c8e33149a5875305da0d8c69f534b864600d42d3872d276e08aa323c093053e191a5e8d3b9053e2f4464f82af269516ce2d385b326d14d2e5c2809300824d2a9dccd05055a327a3f8c10f021a1fc29dbc00704b6327a9dac5ff0bfa1fc66628b011ab5103636b840c8dbf043c247864b8bfa1192144c085047f192c2b8856f047e0a22325c22905f61cb42ba874305110d0e2d1826119c6488436f42fb85f608a2195c34305c6192c34087f10eb21d8c19553b3830e084c29981d2a76349d40c291bb03a6010491e47b98f721ec231ac6350c5a166a9d7c3c50da54e960c793a4a72b00ec9ca53ad818217ba9d5c5ab0c714ea62a8854f156d4e9e24184eaa74b062c011520983f2135a570c19124111a462aa855115c11a3634686910b35465e2d384870d360c7c9b44ae38b4a465a56fc09d08612b562aa85510a9e2b7c26c8ad495c32b8430c8ae2a73b4e745ff53a3893e48029d0c5550aa202342ea8426a73f13246a2539d98c2322a9cdc3230d8912a625491cca32f122c1ee9197273315442a985fd08bd4e5e0e491eea72b025401143f78aaa154c1fb45d384be174a9c9d197272315442a9810f08c14e3e02783f884f716a413d52b7804e01c2903c3c30caa1b4a8b6c5e7240d30de1058067186d28de04f8a36a083194c33d4fa19f420abc1508e80937700344dd4f21a56e0c8c1868f209d332ec43aa81d09bb7410482284131bb505ae034820b025a02bc0ba871d0e3e1c3c37f816b03c603c2495c92b113202cc43d492b815e02c4495492f816224ba6dece5f061a3a6246acdbd22da23529c4c88900d223826e2c8ff00ce22b26decdc51b76103c6de52d780da01ac43549f593ee271430d89f4a4d70ddc93552b79dc60c3c7cd4ac9a36a4e2416547678c1a0bd21b6c17906da1d9c95b4ac795922b3c52d861b158d48e62d392d6959f186491c460f959e0fac571460b8c1e182c369538d86461882792c2bb1e49038651c87a301c20b229c5c4a524010b661578c6104b61cc43a782d8a713038414d53878c0a180c36953718ca2193c2cd4f75a3d6193c315867a9ca338cc1878e509b8f371c7ba52c38422347c35a81d0a57f0744051821c95a7496452a861f15a5496630e861914c544769b88247848e097c1298f62a22f10144d6c5bf0da526ae4d689aaa1974afc5524e059c0a) (ReplayFast.packedGroup 6 0x13c241ac8351c0e104c86e48358822103c70848318b4a0f72416c4132179207e172933d1829206e6fd840f1c05205e208841521911bf632686fc89e7105482344c58caa0ce20f0c4c503c213ca404c56b25e51d968608ea68e471b1c35b471fa2023b0421c90f88e33083c84d80b10f8e1bfc3b246fd88ba46622c9c20d2245161629f84c08ac33b64781830d1e1114c673a85308a6b0d2c1a88a548a63405c7c382a91d0503c637e80f088cf47dc3e143d58d161ada144c60105110f4e21b90e487a32b842a343cf883a44d21b2d0b11d3610dc854435383ee1b4a19ac5a9148d0bb632a8334851304541b282ed227e46ba0eec185070506660e6917082f7154c2a8846681bf198c1a940d7a2b21412068c0310511007e2d482288033066488e401180220f4406b8859003e207c10485250ac61f043c980191062034442a86831092037c6b940d181ae216400f881f041214942b187c3231a034442f83d307aa2b8454b8535101220f200fc011003e1154424401f81a2217c00c801f0b2605ec41e91bd0bda0a620bdc01910620f4c068885f0a72215406b885902f3144492140d788ae0046068885f003220c440b80d30022143c0bc8859041e21142b187c70dfe05ec426853f103e02bc06b417b90b2143c10785630f861e3c068885f0bda20b405891ec82f30044068885f08a214c442440118022034442f8019079e0f4c2f68d5b06910046068885f003e00446a340d78e3203c2068c17b10b2148c36b80d7103e05e400c88310ac2358442a87230f821f0c3c987d30d061a84424838d08aa36dc40b884501a2427410780a30e3207722b0c69902f6158427685410b0a1c7c391c17b24f2216238fc17b10b2148c36b80d7103e05e400c88310f821f0c3c987d30d061a84424838d1b6e07cc0f593468b0b1a6406b881f0b0a164c051871f275a205a38fc17b10b2148c36b80191062034c10781dd108a1c66034881a8ac321540bd88590a461b5c0bc85610f861f4c35083d507a62b8441e8393106905ee2b580d7103e2144228884882f30f4c1ea86811e3d035e0bd80d708ae205a06bc3d507a605ec228884916ce2b8441e80191062035c2978207015e05e438c871f0f261bfc3c8920b01e23da4220417b8a5e0f4c1ea88591d861b5c1048455102e02bc39191fd107a1f0c570918d02f53b0e42c82090dae14bc00c883107a60f5442491fd0f821f0c3c987d30d0621545708f2710792d9e42a852f003220c420e923322692026426919f10690066166801883532d9c0d443bd82a60ef440492689d7b3f7c18590b49b7b36f476a4d4ba0a6425c1868f90952f0f4c1ea8a96961f1a044b347639daa38bc077909680333b744248f6b10b2006441e856b07aa0f4c5708855083a205c3b18d4b161e21126a5c01f0022031c6a5885110bd1d8e05180af0162207c416821324c100667b58859102e3b74424876310be211400c881f1e7e215420e8d4b161e17b4058882c961f0f3c1e883d31d863af42078eca8033211440b8019003e0f3c00883d1032a02bc063881b00f201a490b47639f3a3dac42c88171dba212400f801107a61a04428881f018e081c057852f073205e47648719083a1d8c587925710a921461e783d107a63cfc42a8845083a146487b910707b20fac42684d910a13e767b5856b10b114c640b801f079e00441e9853d0a6214ec40f80c710aa213442280af083a0f6475e4179815e05e27b5c55f1dba11620bdc855106a0e7c0bd4f698822211279fc5331ac13c9e1cc92049e3f20f433f8ae110a93b761e883d31a7539be0f881e903a5380686884151c0136de1e88d7387a6113a6b0c18724ad356e40b882d05a220c26a5c01f0022115c6a3c5ed019134ee074844e98c749542be424d98c60932695cd2b063e06a2695cd2b1dde0c2476e4d2b860e0c847d14d258da613fc5534d05856e0eda677c6ab0da5318e8da80dd00fd30be2248a38849b093403f4aa78c1611fa167c1cf030a4d0a126caa7059e018412684550afa0d846fb88e513324a344c14c19899213025fec6ad17812a9e1268457132d06360c6932092cf149c10491889213244c1ab424d9212259c6174199833209345fe496780b611242048589251210ba484c1010f06242421b8c629213016c945479998c630bc21b87838f06091460c47839cde096c72542cf88aa47ec96a8457059d105e21d84371a8d0b3e2be84db00c20fa416785ed082e25bc4c8899b11ca1e0c4cb441787d2318c20b879912120f645538ab10f062ab23cccaa51542241454c87838a461e6220bca2907b228aa167c41718c61e0c16789e48f071e0c1ec921c8f070f644f0441799de341410689670a3e158c3e28783082e48744b14967859e259a691c4ff09810b9679082e48f331b5c10687989a270d044c14d0d8bb21b4a682d22f11bd1e6606b85f50f3133be8f8896a997b16a465e440d8c3e1032670c5ab0c0e1902206c521081933162c0932a8c631e4c905462b8c5618c42cd4cbd807248341ee4cb3a4aa1e8a655c39f151d327e32f835c991328ac16988be96a317745a84c75856e49da631cc631ed209447e14c6384b609148024c2f985e096c122900c985f3f541288f6a983309447304bfd83323d941288fac8333096c7fb410b8332042c09d4b519a7e0a5c04b91b4968f16a45a3489d8bba))) (q (q (ReplayFast.packedGroup 6 0xa4591431386262ddc5d7831117652dde18b831d19a50c4e5fa8b9706262fea580c98f06962412576c03d02851cae3958d0b060a333a219cb79086529b62198d16900300c491c472b861a0c7c65841ef8ab2156c08888db03de2f2a307c5a7061a37c22cac5fd0bfe304c5808bee8b270b44515442b82aa164a0f7cd670646304a088c11117b62e5c1868baa822329b4667830b184901c60f7855d0ab20444215855700e2200468b407183de15742ac811108563254003823d0aae10ec2d08b7708b203b40808b29082a00b413385c90fba1bcc0388113809a013c08941ef886a10e400385570aba33045b58459180232340808b2301da07bc6338581859a33720f7c02b05420ba45a1872d1eca044a035c06b14ed04462ed85890b2216546958111044e34cc0f7855b0ab2157429185110c1e2bb20fbc009211507be2c485950b2234ac71085db022217746368c9503de001c2c085570ab247e468b840f159a146456841ef8a1e155c0f781f70ab22ddc5d282a5025206840e88957126504462ab855d08720444400872a822316048fc81109ecb450c54a42018b3e168c6124111886a001c10085dd059216242c885951a56319c64684350aae156c2ae840508b234440808b2308263d941608110996f17f42ff8d1d160232da7b2ca330a4628d2327c6510c9e388223fc47f0c0e1a1435b4f278782155c34589ac9a470f841ef800922c5035610580d4906713ec691481d8dae4852326c64d233105f60be87b70f8249e240ac26d00fd11c618d816908e101ee291851914e501ae49d851d14e5005e419881d00f6005c03588151e4d01ae40e882300d62102427c82f0442213c7b482c11eca3fe41868fee9ed3088410f90251eee0c348194f3f92260d6a793c2211e3d213e11090671f0e0c348264017819a166442780172355213e42788228d7319e413640f3841e03ca00bc017001e19e435c4f1f9b66499c6f24f0b89be051a784cf1d1e160c3476d4815902a20bc1698822879f48cc1e74f0383ea07b495f4edd8b564b3a61ac05f18690e1e0c88695255e11f41c34ed99ae60742765ce7703a1178e04f85e305312aa67dd830f1f311fa607380228d3f083c34f47b981261fa21fdd34107f51cfe08784648b9f0de41d845cd943a29245258a3b02ae293a223caa9145a2a0c0ab8ab281e3085c9bc40d581aa0554034844701e115be2e7856f0b991bf62de805505820ffc39f81da8c571ee437e4011802218aa31ac0110c693b0e00893948d1b00443464e9b80224e9211dc011047526d600889b49cef004491a4e7580223dd2728c01126e13886008916c85df00441774dcf802238826e6c011246d36de00892aa9ae700449224d2b802247aa65fc01123352a16008919083b300440ec40cf8022033a42dc011226d1ffe00887fe82bf00440af46438022190a011c0110045166e008859a90af38d41918e8090a73944731475d8eba3e12427c44504864742426c5ff1099212e1af87ef0a61211e51e8c5104050d4e0fa8352879f14641e7419980760662235c38d1a5509ee01c827a84f309e46e643bd88d60ef200fc039003d2046018881085b716a416d45d38b46174a3e4c4b325b91e5e2ab93ae8eb732fc417464980220afc41791e6898f082454241a7873e069a1dec58b255106ae20981aa84f309748bd4179869e1d6a0bbc6d70f910336417821f0f2e0ef43248279203220bc1de8649019a05dc00e859505a22054263885708aa10bc423853902f11926324882882f305e44294797877a1924414838f1065131e0bb80cd105e00742ca8451085e211c420853910a61a0c92187970a2e1ecc42584df09b2216c40c84c7109d20ee73982a71c9d207600b800f251d1ae603c8270819b033440e42e3820209ba066c649105205dc0668221043e477c171883a8c9317b40bb4587922613a21dec221043e05dc8ef883a85c70e5435c417782ee0a7c1f94205a60e1b120eec02b26f505de3248221043e21744148db705c620ec35283831ae6077442981771072154428c881d105e008400788331032050c102812d077a3c3c1618ef485c7373c2c3883905c620ca2c3c58704420d5417645879066217441785990b0e087c42d863b0c3641cc7fe82c1207d373e4178221043e409c82782c11fe136de42e8db7105221740ee881d073e20ca6dbcdcf107519266db885d105220ec3248dcf872620ca324c6491046005c73a8e771ece09643b68dce9cef20bc10f82c1048a3de273acdd1104536de42e8221043e0e0c0c2881d105e088410f8383030a208c6b98839045e1a9441488530a3a0af43528853105e4c0c6db900b1fd20b4c40a8455083a211a6dbc54708ae4d5a6b9c221043e0e141c186c722e915a636b85689027244c273406b80d601b440947f989be0d823dcc7b90ff120be95e882e8d73087c35c88451ac339541528f78908b0a841578e768d73087c93e41dd8442087c1d381dc8d4b064442246a38d4a1ae4351444787d61e4c3d784470d8642da6adc38f1311351e33986d28ff74cd4080915d00b2015c3fd4b6795a2253c28e8acc952f07ac0f9853d0752074a523c5b90b46092c2e5485f8b5216847c948598ca2170242ac2551ed9214685d9072909b0c3491c4197832e4792424c39914ad2116110821f0d2a0e2a41ec50d0a0e1a242a544f1833e) (ReplayFast.packedGroup 6 0x7b40e845058d1a141252fc2d314392966365850a944b0c8c5ee48d98b4e00d446c49db9f1a40741548e88937b3d441918fd0935b119417b45038a060d4a48aca0f13ee280c4de815713b5236e346850a8fff0e0414e47fd8b16016400a835707864a9c27a83eb06fe0be23fdc80d0f7a236a3f5c31d063e3c723f3ce531f56068476f47cf8312008a3ddc0db25091e9629b87fe831f006c0c791590a191e1e108841e835306a45548ee08a13142412c8b728ee70dbc40646498c920b223b3c41504c22d1a3a4c02f0342455a3a0c4970f76469c41847299a0e0c3465747258e4a1ca47ad84911e851ca624284871e911c969608f5e8a133e5484c82611be510b6217842d0bbe142238dd12f12f1001e0038c348dd3001c4d646d3800e3b62366c0070ff51a1e0038d468c53001c3b3460d800e3432305c0071a4917160038aa68b2b001c677454d800e15322aec007248d0a5600382948ab7001c9d743f1800e0fc2048c00701211566003860a8aaf001c9c34545800e445a27ac007240d0526003814881b7001c06d44bb800e3392253c00714491196003860c884b001c93d441f800e4a0a090c007024110760038d7287df001c91243eb800e4582183c0070d0d0a0e0038cbe8493001c8c1423d800e44aa113c0070f0d081600386d28407001c1014113867a30c463e936c8223001c3058f2280e3001c0d7912a80a3001c61a8408800f04440288007040a15742ad81130afa103c3d28b7080a32454331811100e201442ab855b09c6120c2588007083e08f42d0803703fb17141ee41119982089c0fe81110aba29642ac841d14bd089e3a48d1683fb01c402885570ab6138c2588bb9093a3474087848309d2198c0898bc71a2207f41248d2f196e04442ac855d044e30041f683eb07de085c2d3803514ce18943f387290db61744041842514d9089e2ad8111149d081638d8113822608146008307169a2e9409484a6840b0c1c0898b4d16160a0c08889150cc619e40038ba5184a10542ca849722a9044e2328545060e01c40288113174a12ec20f411388ca00ac10b8307022201c402885590aba04a42f884a716d6345c1e58087044e127468e810f000e044c1024227860e04a411344a780e234640284465860e01c402884a70252119468c8b2288cb0c1c2328afc894f0c1c5d28afc88cb10dc3a48b28860f044403880510aae1564629846516162c8c2d480390e822c142538c79095e12745a08b2f021e13d439a87330e0e1f44183813a89eb1194038805118a62c8c5858111066a2c5c00344a780e2014424b848d1682129c597446585061b340038113047a01c40288c530222155c2ad874116ee107c31482170b461b1427a872d0e6a1cdc3ce84e3079601c40288483095e12746978d1d196e043c2328725084a1ba2314c11100e201442ab85591802168420a8629090612bc24e87f5184a304c3bb87730b2a043c38487d10c4e2d7c09d4629822201c402885570ab6156427285410cc619e434c862918491d060388db500a11b363f5807100a2314c5948d17181a151600384f5882a16a4088823d04c24c5436243138e5e1b849a9430796be4da217ec02b24450a0e03880510aae156c27184af0aae156c366867b09d109262ab855b0626138a113c071173e0142100c58b0c7d07f61e383c91a2107be12882fc8223044403880511b4a07f4038805103de089c1248c25172e123c48a8663000e08041418b8118010a0e11e8a3f081e1712124c2490646107a124c07100a2155c2ad8cb903fa001c124825b195109260fe84f5000e089c5ed830723a628fc3b886e1081e08f43fe91b2844f0c1c0fe82270e822f1c6288007083e1514124823d04020c8c66a84f523a60bf2113c1fd03de0f34088807100a2156c2ae8c250b2a301c5ef8b97178e123c08780071616080412a811300520a0c3b787f51802089c256857f17890a0e10c86db010608f410c91430e521b6c6108283057e31d45f2474183fa2efc1918d428a8b07f45a08323160913d60fe8d2f06462ee20fec1110a8a07f2088c11100e20144257811117da07f2189c071095e0142088c313184a342c18e8111199e2f6c08d807100a212c497b8ba517210c4e18984f48b6b00ac026824900e513d65fd8323176601c40288ba5272e2d92189c07100a20c7c1908b97174a36d45a6430780e2014422d84a71a5207ba17ec415181e1fd20fec2fd03fa33b41838cd3063e2fd2183c2fd03fa33b4038805117ea0c8c3e78bae83fb0bf40888cad00e201440fe86cd06721d0418986b30b5618240388051060312bc320411182220c1c1828309184a01c402885570ab2107c5d284bd09ea2d32088c2fd06020c3c0888cd30b6a342a088c30102220bf41878ced00e201443598b6c8ebf12bc2a04111860204a41708071022201422a2c07104fe0142180c2e105fa01c4028854506022ebc088c27f02211cae00492508a8b15143958bfa8a8b2ecc17e8b3719a50c462588c6e860301c43e7805085fb0bf419e831300e2014418886b3095e107c18b830117de182457743118622309418d8b9686230c5c18c8bda85fb0cf436681fd067201c402885570ab20bf4258854506320c443af8d0a8a8b0bf40388051184a0c546bc8bfa85fb0cf403880510e8215145ce8bef05fa2fea5bbcb77006e00b45824b779772)) (q (ReplayFast.packedGroup 6 0x36ac2088f4c8cbb197420a840f1b4519766d084131e81196632e86590b35156e33a855a8bbf177c1024bb3a3ea44f25d7c67504092eae5d582af1fd52eae7d38fad081e3ea25d2c03b0f712e7e3568b4c82ff0b940bf841518292e765a882ca972f0afc417835b0596197432c85dd0b352e4600d816296f33e041528e6090af0a84157885696ef134c2744b73857e20bc1e2829b02be2d925b8c425037a06c43f84b6d86ea2dae04d8d3e96cb0dd41014b638d5a08125afc35b169b19dc1024299a5120a625a0c6110d2d23de75b88f71d590d065248a7d0682241219bc33709d12cde6fb84e88b1b101c67d84d10b1a080a597c5ff0ac92ca63218db701412c8e0e1821309d230642754b1782be30fa279cddb162e13cc6ee4b17881e10446f04b0b8bde1a142cd48819ca219ea43dc0b30162220241ac83510f6435257ed36f1d512a5e30685950bdd1a463488ad4907b027451c47398caa19ea156c83d0a850a8e818902d086a40ba142c2a3055a0a1414f8bb124aa315c166873908b2032406582cb236a0024020826f113a0fbc54b88d51782102257bc1f303d6074a3c1c6c70cf506de0e181b704050f5625d91810a810ac6001813a85470a141668af705620ab457e85dd053e39841518d7d0f06105472b85ad25d621ac3e483df001612b41ea8d3e8f072c8c151c2ad15ee0ac47308afd0bba0a1414f878325da395c2078e5918c6133c92a8b5123f60a8a3c1c2ad15ee0ac47308afd0bba0a1415f829f25da395c2d092551c961e0c2dc8ac90b921f5c8a181db1cb247ec67d84591e4e17ba57bc28524aa0ab457e85dd078a0a7c7dc8b0b162e36e457b84131f623ecc43591b516a21a2c37492e8962f2c2c1568fb925da3ec42078b171f652c2e156828524aa395457e8b0b1f624bac01f8b2384de0fba58bc2ad15fa4bf47da84371ca92c2e1eb87a323d11fc60b1820287df263c16a88bc855b1fc41568285053e0b340658d9b008246d40f99255059a0fbc22c4aa9821e4e3243dd0e3082a38221f7c21326910ab615682af1cce091414291b501ca07cc92a87f10bba0a7c56482cd057e3adc2d183ef10f611645548d85082610547578ead080e13649004aa9819a2aa42f48d2b25aa3c9c67f8eac955321ac2f78ead23f633fa43dc5b90b9208d43eb8d852286076c7578cfb0b7e21ea553c11b135928be910856e91ef10546c2486b8b5a17ba422c25b04b23842141ce5105051fc615082ad050a492c42291db176240d49999039086a4aec81d459780860322151c4bb0bdd0a1647b886b050a33745d88aa90b2e0a8c7c08aa71b61165e47b886b050a33745d88aa90fe203b47dc8db91ef2165c7b348f7850a04043f842858fe221ac14f8a2f15fa49dc005828525d623dc1588d7d154e395a142c86b11ee0ac4142829f15fa49dc619809701360414101800b25d6395c2ee8297002611541f78b0b1782102472c840f27092c2e2ee829724ee006c00980cd238a12ec69583310cb6058a47bc29f10d62bf493b800b11ed2c16268840695fb358415182b11c991fc694a886b053e1fc466e8bb1155225bc57b82a31f0210546d84af79f7210546dc496f9b2a35723f8c86b053e28bc4b787f105460ac47268d7d24ee105400592eb1cad1fc6435829f1caa36e415284151ef23ec43f8927692df21ac14f896f10d60a7c72a82a510e63de2554cfb105463dea517cfb9056239824b7c2a3056221cc726486b85420ab44b78cdd207a2ec481a886b02022a9c6ec486b92de0a841568cdd176240f481a9295081e105481b8dd900b621aa4b7c96f055a0abc14f884524ee002c9758ead1d6e28bc6c28aa7882a09bc90e4a2f855a211414f82af24ee026c2ee829707de115400592eb1d5a025c00d85e31d62096c5b181050406399c2dc8a2f081e3abc536c4d10af928be01c85a30b921f743ef87750e6e0f7419a843509063ad40a38af71c7628961918eb892df0ab4157829f108a49dc00592eb1d5a3adc94a84151b2a361243dc4bb17811f6e02685b923810a163ed8cdd0fb60a7c43d927700160a1447bce550bc64bac8f4487b8fb6337414282af10f60a7c3ed927700164bac7568d8504ea3adc20a921c90f71f6c66e829f0fb60a14157927700163adc136824d243a3abc20792eb1d5921ce6ca92768fb709b43ed486ba6b221123edc2850fb63de414282a51caa21ac7dc921d17623ec420a8dd48fb70a14150884510d640f490e8bb1206a10540808dd8850b1f6c47b82a3055a0a141588e4d020209d23edc8f705620a8c15682851c9a3e040808db1243a2ec420a8f7a8ebb02440644285819a0a7c66e8c330bba0a5c47b84550eba191413682848c8b1a2c2f482c39ca20812142c45723e20ac4156829f24920a1436b85ab0f0619ec8208e4b12de26443228995243a0b0c16287da8ebb0a7c47b84550bba0a5c93b809b19ba1d7413682b1055a0334517887b050a12ec1f78d2b0cba196c3c18983132a25bc439899091ef09b443548af8b5617ba43dc5ab1cc219a4731487382ae4872435c29f11511d763ae82ad05460ac47bb8cdd1ca5219608d80228ebb3e9415082af2056337474e4135944a1d72097c873025e21ac09a8864825f04bc099887a90e721cc457812d110523c6096892c91db0c5c18d8f9491d323b447488f111e6055c47b4a6783ea) (ReplayFast.packedGroup 6 0x1d6e2c0829f04da1d6c16685dd1866087c14b9273040a33e41ad8d050bd219623adc2cd0bba0a7c9398457052e2db46198840852b03fc14a4661993e13a2320d26d236911be32c833a86ef155c5e3437588de151a152c16112260a860d68202852b03e41138642812b0254227413d82d204f2124c3c1040a09241ba40dd89d237dc89640db853e037415088a90c82036a142cb650529036e15080dd01b60934142928918ea198490e42a1853e0a9406d896f05410abe6b484351a990a8615782a5002e036c06e8285053e17a435692d5054221cc1bb866125291036395926486ef016c168c75b04090abe15280dd252a036c152829f01ba21cc33082af1886036c02d829f050a037415292ed05422dcc22882d125250abe06d82a5053e0374439829f1782037415280db25da0a8414283770cc20f6402d8b7325de114426d840c85430a7c15042a581b6040414f82a501b601dc14282af0d621ad435692eb12162b84150cc3305412b8622b807725d603f4102884117ca0464576490b853e115c06d80fd050a1ab435a86b101ba0ea490d82a1040a21040d88be4855f0a7c15280db01ba0a14157829724ee2db461980d908ae210242bc957157614bc4a34841840a04145bb8202855f0a7c14283b70422115414f82a501b601dc03a828501fa115c97584e907e60a846e68a85040602845bb85f123020eba152c0db02020a7c06e80db00ee09b433b8841054a0a142f28c3315c10a9614285e90d5a450410282a1855e0a8415283b8855f2f841578b52908309b433b80db01ba0a1414f83af10ae0404420485787820a5c1024841850a0a7c22a83af0782036c48386611082036c14f828504da0ebc1e083b7042211544838661030a19dc33c835500ee03f45af918106e617c4594822710ae2922483c07516e5198606d92ed0cc123ee481890b11f6055c4834b799b9a074214bc5e1052d0e2e6e7838b14db080c3bac11f13591a4e6e7815f04050e2e1e08dcf04060e2c36386930d1e166c53685c08dc71a5437146618cc20ddc2078774962f183434b48579f42215c42982a51b8d1dd63ba82a1055e39ea320c10101b5164e2d585570c811036142838d0b261032463c55724e10b4696991450f861f4c46382d11462478450e48c79156478446340db81b6037414f826f11512b8614b82049573004c5c8497d899e13a23fbc5070d2d1d6e374840b0cae34aa1dac379076a46821bbc7f705420abc73c429786ee0a5a38dc559238519865bc82a1055e39fa212ca530c362ae21b7caa5036b292430d8aa281b70a7c142836f08aa06d45978d93215a036c5b980dd19f2036463a826f084a48720dac36f08aa0a1405180b7017a06d40e3826f1762087446080dd053e1d6c90e8b1712f90dbe1378ae108ae0374142829f076e0eb43ad91f10d6a1ac42f485e50976394432c835900321c6c298836f0cc225e2570c28504de0a7c1db83ad0d5a0f049428ae096e72ee45fe8408965f07b40ff810695c3037422a921d17622ee44be4ac9800e102a527c21103a125f606e88d50542337427948c5895a1522460c10301f6080a06ec0dd0595109621282af054a2de43ba84131b6120be15f882f078a21c62f285e90d5a1e5e32c820487df23046c484151d890ece1d982d58a96151c24e8ae084470b5410240dd8bba0a7c56480dd050a088c35685e90bba0b0c1b080190d621ad41b783a905860afc41783c5040a196489680dd06c20a7c4bc82cd01961e5c4cb845107de01fc8da80e517722eac1f1919c8f2f0a7c0658661923e02cc2928dbc85ab197c2744223853e0a142ee80dd075e0ddc2f785ab059a198416a88ab118e088c455887106961e5c1b088c50c363eba3cbc4f506ae0062330c29f050a2db41d78377059a17745ee80dd13360a7c5e08285076e0f1452782130f2e0fbc03f845100a2235415786610cbe25f2330c0dd053e01fc2f783ef11aa0abc228899b0b56160c5e086610ca625f644788e5132a03544c8466186ae1fbc3308e0509b22b3c4d5897c949f03744cb8285071a293c27a87ad933225e43d688e4949f037436b888f12f223944c1915b07dd0b0e15f882f078a0b0a4dac525123d1ef63de91a915c1082610482071125230675d8ec10826361a3fbd1951ef51dd672c82a51ef9037606e82ca8e27124c392459d8e4a125c8eb44259afe0a845bc87131af90fb62ec83758d1e166a06ec28501ba1ab413785e90bba0afc41783c5040a39445cb82cd10290b964db865b0b35066646388c117d6230a06ec285053e0ebc1ba8291076e037413782bf105e0f1492a91b503d603949ac8079001a4aec36940dd81ba0a1414f83b704de084403b83af05260a445b98c6308aa1e8c1e289b502421094084837706de065422b82430bde2f742ce85ab094e13a424184c10cc60664172881f149e0fb415786211c8e38f42078e3e87db207c3ba8fbd1f8a3e6c7e183ed165d1dd63ba840f1cc210dc7ea47759f8e10dc72c42e59492305417287f70ade1f743ba83dd147e404a206c8bf118621c446388ab041a10325f2c9df0982132c274469f882a104c87890f5090e43ca145c20f0d3e1afc1454bdf86ee0eba5eec5ad14f52f6e106887082fb148c0be4bcb89ce15b42698202978f156426044738d1a11ca5e2c559177f04848e14bb98dd2102232ec65d1e8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeba123c45708aa01b432a83c3048601449448105020203f4123860d10d628e43cc424784864dac0308655078618342f78c2909ea091c14b8dd10ea624b498289e913da131c4e14297876a0a5a328c4db0ca10cb66e9880f045f13e42a0406d88ae090c02888ef13a627844f4834502a601b462092130e161aec3ac832d045e0b344dc4ab587aa46ea555c1f506a6061458b4347868e27aa3f8c6590b8116066ef89ea853330fc9538404852f0a5c4f0806d91de01b44b040a190b21efc05042978406053414b89e90dae27b214bc9e9242623ba0d5cbef1209014655582990356014414b87f10b02476a3f8cbb101b6337484287f101b62ad41538adfa03610546eb4ab59f1610546d94aab83562ec414c805101b603b48388b911f1237a42d1802b0fb63f9214cc1010357014414f82ab16a22aac2f4829908ae014415585dd019a0a5c25d868b1ca219640d54aab8532115402882ab0bba036c14f886b17822aac9c29075059a3084204429980a20aac2ee8297053e0b3414c4aab80a2036c74282ab0bba0a7c2f785ad20d211543d18a6d886e41b252cc0cd03aa075c01e8e7694633a6c28349af83ea29624d3cfb71c1e098487449718766265a491c1f10142216a487c83b126923ee1ca89349067148c487438990664c0a1c2c389031226b41c2423184620872473c161187e2162425c3c310b6008c1018123067515262a384df0a91209674d8ade8ea71d4c8dd81850622073a3a9c3c307e21a5c8a38187237e073a2c7c92111ce268c4bd81a7134114d64cd8345150d142e5528aab150e2ad40ab8a30876746244cd411391f62412028c3b3053e163c5e08113052e036c2858455176214d402887530cf608142d588728ea71954329840520ea4d9c4c74051853e163c1d98bb10a6a11542858113052e036c33b80508a6b028c29a40519762040c5e0820510e60ed402842878b560a1c3a9450b82020ece14f858f1852044c14b80db076620942d68bdd10e617bc8ed84f50bb6115422b92eb24020f8c5978d93088a0024006820516e6194c4c784ad0a160a94527895710964252412c29f0b1e2fb41d9829f0b1e2f0414b80db08aa2cbc6c9805180a241d43f8c445131d1d4e4398bae8ca30fac3f843b380c20a7c2c78bc102260a5c06d845508ae4bb407e8105251233ec5428a390ca2183410285ef24d616ac5fd867b067a303406d829f14da05341a4820303720eca328c455052e4a2451c829f0b1e2f0467d92ed022619541668c750cee2fec06d8531181a3bea2c7c7530b1e17a408986ad0bca1ac414b80db08aa2ec427a8445258a19443298e51080a20923a9c1010b1f163c35681130bd2179414b80db08aa2cbc10286510ca63944202800f088a4bac412458f8bd217943588113052e47445428b9f110114d66cb821c854b261c4b889af02ae269a111c5250a3e248a089c457053e044c2d688730a6a0f0c11141138b1e0a9414b811306c24a622c7c535054a0a7c2c78bc1052e036c22a898f20ea457c202865f0ea5163e2f285e90d5a0f0c14b80db08aa263c10290750b1e1962610c01324ed243e2978926909737bc20990828a6b0a5c29a87ef054a03b41af80db20ca3e1c2d18de700563f8c3ed929d17622f74425453588ae1ab4152829703570d7c14b87ef01b603b46f3929920ca3e1c0158c8309d2130c0d5905d099e08121a8c0371c650d3629a8351069a243a1a8c35114a930665dc83791609304e32b8248981f196c2e0450b8a16143424e91c286a30d4447e4c079d263e541549022854b040408280fd08ae2a146038583181e0a942744c0f852e4a243f782cd18ea303a603c455052e4a2451c92ed08ae2a1406d829f10e608146038a7b09d2197c4254c0f86ba14c2606d08d081e3a2421b9080980f1ad41a44c019f1641fc186905097fb0f041014bfb81b63a1c7c582a9203501be015806e97eb4b6c33d47db84aa1f6a238c02908e12fbe1a88aa297db08441db4a6d920a2a849078aa486f70f041bd8a6c978f16bc8a04b05800e2c141014bab8f0641042a24b9786c22cda5c8d0711bd210548344b7190b6107a5b3cf8920e209846f44b659d223a1c2078e8896af3c3c1919072852f09bc0808b5700ea0a5c14f82ab150a17741368355059a49cc2f192772436006c04d845701b60414976820302c6194c26d83d506912d4e06d8f87054e405a41dc39b073a2522155c0db16a620ec15982ab1ee520ee06d883a96af0a5c06684570202041407e8a85231e13a448981610406373c28a4a85853e30cc5424b5381b649f255fc0db20b23a0c1598f86920f17942f480cf0f2d21ce35685d90bdd0a8654c8aa515422a240be8a9e852f09bc080826f00ee01d40308297150a476c15080db053e115422b810525da03f4483826d067a0d545cf83af07e60edc0c2841f029a1dd437185f10cf221cc59484e316e2497c2878abf1542292453e8905026a3b9255fc81f088e23f49078a56852f09bc14f8b6d18660a8403a810501fa080c1368355059a0a5c93b820500362a46329816294672afc5198a9124862b32150c2a104dd2b864ab8b6685430404150826e8eb717c459442a1853e115403a875b150a2dcc13680fd020a115c1ad84e902c2244c5c982a0950b036c62c927f16ad242e2d885b90b6e10247f3487380ee01d46e680a11509) (ReplayFast.packedGroup 6 0x220430b928926d64c040a59343269a0bcc15f82c30cfa13f40a69375132e19444b8414da60205340bb8a83067e294a0bbd31b07623ca4529414d852e05dc58f814d0a4e119a0bbc14d02ee259c97a429787620a5c58f87e7032e096c86881a51d510a5e82c90b91d3a0b647d2415780da17ac2f3806b02ae364c5978daf02b6208c440415b82b6164a0abc06b0422115403685eb0bce4744944936b1ca222040ab86cb0c0a164c1da84af0da5055e102835303f6055c0adc4af096e293a0abcaef19c2138c2c58cfb09ad053629a891080d701b42f6845700d50366295852f15d102864c389b312fe26c4195898c80d701ac171806b02020284222899680d7115c035835702ae0d6c066826f08aa041407e814c80d70d5c13781570142056c036835706b60af416693430036036457682f3019a01b42f382cd0e9a11543d18aa125da01dc03a931b0cf2041403586cb0b1a207c529406b8cf22d343a28bf71a0226bc394806a82b7055c1ab835b0cee0844050815b165e364c9a38ab5169a19f4529890d15422aec5468aad0726126a0adc06d04220af4166847882af0a0c14b835701420ec41ad84551542055c26d84550cee19e41e092ed01422d3408280fd06f21a3c582814d02b620da0abc0a115420d6c33b867900da4bb42f582cd09c615f40ab82d7088e2bb440f917d0981111e010878285af0d6c33b91810a910a5e22a835b052e136c16680a1088d0a5e1ad83570142138c550806d0422115433b8663032a17ac53d92ed00ee01d4121805101da03f416b86d90aba31bc99b8225052e006c01084770dc228e471085b10b8e0aba36cc2111d96293c2cc83b485af03f403683a7042211543c286770cf2198c2f58a7b25da179c03b8075014206e40e5854105ae1b623c2c2f308ee0bd216bc0ed00a2090c1128195052e1b8410e933703f6115403b82d709ae207c27b8475106e2ca216bc6cb032a132467d8a050b6210bc2e38083182a0b5c60d46d98cf218a45a68b05103e20dc36c478390b20922152c2a51341111e2238aa08e9b373c3ad415794d22904510815714dd1c4603683a7261a1a5c3d28537028244e20a6c06d0bd6193c8c082490be221640a6857c8d271a3430a40a180da17b405082e306ad06364248a42829b01dc1e0818d0d2502861ad8357014209ba090d35d1955044e3888e0e8143115433b835700da0284066855f067a018403a807725da03f408282bd059a11e408984db0102152c4aa874d0b1a048404d814c8e9b08746808bcd07822cd20a6c8d709b625542b187c50e1e0cf45a682030cfa05343a681732609044e030811288f301b42f380cd1b9a347c0ea9347156a11e418845058ab21412050c0a10c870aec036412180ee190c0af812109ad0286050835a8db31b1c74d868d160a1702050c06d01420adc8ed40a181420e3419e8455165e2d3433e86f709b61b643a6c17712222a1c52b919315611bde285838b8a4605da050c33d00c2028440c885d243220e2050c33d06ae041407e845500ee0184331806d0bd64bb453d811301421bdc1d883c107151bde03a824300a203b40ca8dcd0406089499b82970e9a1e0c16f890b19410a5e37b872f003e0a5c5a447838dc21d342e382df194102860f881fb09a2057c0508b5e8eb7026c14e459da3ae16748f187248eb30df415e4745a392151a388d0e91f6e0d0c870470b82421712328c5230a4a252227ec5470a9613f43284417844a105c10e44678dae119c8fe41138a16044c36b920f0e8a2a0236cc5230a3e2ac220cc5e91a56033c4db43f3820a03f4101406d80da09b43c142e585ca0812170c3c3120d04d6094813480db01b41378782850709bc1ab423b9f9a27b20a2c399161d01b6082833d00a201b422b80fd0f060d5447789e90786018402889eb0db24a1c679814d040620a44e18dcd11e101b61ad8051067a0184166878308ae278433180fd02021154976823b0bd217944148e510976486c33c806d075a4c040a284db0afa23a42e089d71a56033c0b986b70e161c3c287849d0eb21f1430a856305c227649298a0c828b17942f480511052394425d83ad0cf20b3490d89e100ee138c4f281450b8234ac14180cf08ee07d40fd86b71652135c27b8542828b138c264814507b208920a2c0810cf22a5c338872480db01dc03a806d00a203b473b92c307e614fc09f84a3028a1d6a1f9c129032a018419e84e318de045c1138477023a4cdc1128d2b09ae16c41f488ef02e21c443c284190b8e1f743ef86fb0e6e007c1dc829797c200cc994423b80a20cf403089e1178230a467d823b0cf219dc4e1815b09b623a44eb829682b7138c040881f22fa0bdc0ad84d6852f2454474920f13d108ee028878307e62f0467d833d00c2278403b80751cee19e411d84db268e245447483af052e275c1e08775241e153440f89ce847719dc1f9807700ea138c11d8b7914b231bc08b829684770f541d7823b0622045c08e84d68f0f1724910801e8f0701b40288960860f0dcc17a40bd816e02f4011419389d213ac25185fa80db090c0c98457172e01b2123c37307e1064e03682470caa0f0c18382430bd2115427a859509761ab43538689019a1e0c141819308891d4e0eb892c83270f0c944936b020a040407e87fd14b2064c5828858848f091c22243b5830e2aaa14bc3b70f0e)) (q (ReplayFast.packedGroup 6 0x12d44bf458d9b8e3e0a2c3c30b06463fca1f2d0c10eca0f9421a8ea286970d2c689458198c2096c99145499dce3f5c1878f9e8a6b036c12d8cbc8a4f3c442428f168a17140c38544799e2611e484341238246047c5fe82f48937126c7c38f0d0646419a27ec5df086113c61a588ee867f0d2c19f890287333e2465e906885fb45441cc82fc896b26040a2891a893723b476d83191e3911e61918f8c88ef0c847ca4447888e3e4a238c60f20990d361a688e522de266222bc2c101a111565ab8f88888f3c6c1919098884b0f0c32a860c826b04d478443e5a1823a7a1b6c03906d90ef67ff9003087239a21ccd151185a124c88f438188924c3c67d437b87861e5a1bcc37912c10c1e01c830686f3274c1a288ee86a300cc1a8436d806200d471e4337830a1d6a196c5ad096a0f92183c0331c9d06ae0d5898e85fb441424a9100854b0a947c242ef803a01fa171c46501fd0b7e83f908f086e3a4a0fec5a103f90b7616e82df1f8210e472b42df886a10dc72f42dd9cb63efc21d8fd285b319d4306863485af07a40e742cd84c20bf2161c48f08e1034615480d0847720ec11d42a5806e1d020c7c52f031d0a8606d8960852f036c16f427b81b60b7211ac611060d08ce06d827a84470adc5b641e58bd2179400e80170b3506b61d493b0832300d4278418f87320db20bec255046905de76d8f01055238da07fc01d002e170471040d981b214a44ac40f992aa03644a940bf81d6080a05cc58112c101b6644899280d741fc7c583231e21014645e82d31451007622b806d0bda01b400e81770caa014403580bf01720aec06680ed90b60cea03ec0ed157501ae00e81770caa014403590ad067501ae00e81770caa014403583c300da115427a82cd00fa162c07c88e707e503e68a3876d076a173c07f80f880fb0b3400e806b00a205dc8e88655228e1db427a810508aa01f401e928900da17ac96a936b0bce0f0c7108cfb052e1a342ab934306760ec40f8817d0da6143c529881f146505f6150881f02f906261a58a5282fb292c52b8a5102fa290a0bbc05100d600741b0833682b710f46f191fc825b1b6c3b783dc81ff0e0415e4077920a04b44a1407589121c4c87f405180da014400e80b9044202fc42d85eb0bce19641e188c103ca0812028c45500da007402885e7044201d42f586590cf613d403583c301fe01da0a5cb01149103fe304806d0bda0dcc0d6815b076103e6944934280ef01dc856833880ef4dac15e837d07e101d60288b3700390146028801d00ea0b3403685e70bda0f0c23284f502ee1d6403b40ed94a60e7c4a34077901a1a5c0c7934280a301b415b806b003a01d42f585e70bda08841e1832500a203b403b8d93088a119427a8e2106e6091c2d883b1101a2bfc006871122823b744c98ef7065a369c026926f0466450c160872d1efe338c00f904480ef01d4035801d07864dac12384f480eb0d84035c06d0bd6007403580cd0bce196403b80b9017e09bc07f80f900ea212a03bc26f00ee01d4136801d06aa0b3403684e91226088403582bd05de4d0c00d845502960be2035c26d04de00741aa84e9122608840b0806d0bda0f0c03583f282ef28e42f8801b22b1055e1aa8586829b109455d414b89d20ef42754103a206442c2088e2e80d737346e783b0803b0074035826c803b01b42f6801c81fb209410140a18246080a00ec10301fa028400e810100d636bc1e088c7029a0f043ba89ad03122302081c0fd019a028400e810100da02fc05c80c123620f0403585e70bd60ae472888811b5e0eec30b8455020603ec102867d0322081433e870b09c6057c0bb40fd8c86007600e87ef01fa01ac6d7806d0bd6179c22a80a123620f040a580cd1ca222048c082050c2e19f40ab85930323136c4cb930112ae119c2854177932e4c0427182230ac6135c23387c107d226a43188972829717ac2f383c1071a208c72881771101007607e806b1b5e208c00e80fd00d636bc03685eb0bce02841e0814b057a231c1e084e905ca0df40a6cf9712f1052e00e80fd00d636bc03685eb0bce02841e0838d074e13a44cd93010299007607e806b1b5e1154050806d0296003c00e80cd0d4a4bac51c8190829703f40358daf00da17ac2f384550142394444091810f9217c40ab814a83230e9c0a5c547131e430457e40fd814203f43f7806b0032208c03685eb0bce39441e084550296170414b40fd854a01ac03680a1003201841e08191057a041407e88c706f63e5c52a897512fe4a34470419180da17ac152806b014200641e083a708aa041407e92d5118e0b0c16b82d906f206240c8835315da151c5f242d980da17ac1e0820310822ddc2e083ec85af0f0402d8c188587213c41042a580d60064050806d078201ac2f385eb08aa052c42c8823052f3944124414b975615f426d8592814301ac0a58297020202840a5806b052f36bc15240a1829601b403582cd00320a5c05042a59332260c4c4899b065625e214bd28926860e343d6899a829b20cc172867d12e1052e035806d0bce17ac0a680a301820aec15c80cd23b639444408455020247e46d79375029608740bbc2050b2619f426d86f70549053622a806d0bd6179c03581570762033415e8e5111021e8c0a68d93165e08142c98557095e12843fb414d80da01ac0ab810501fa179c2f583b1019a) (ReplayFast.packedGroup 6 0x37ba1bfc099147101761e184050532151461f84070b1601741bf418d865e0cc41bf8353040504860c68121163d06360c68b1e87a7401c89486a5086e0f4c18690a08fcf038c3f447dd9ee217c23edc401181d1eb6045831f11a90f4e1e98eb88f3313741b041b3837e06cc101479780162c323c3c5a70c4608b23b6c81306bd0bee2dc82fa8e9b02bc72246a59f62427c18690de8c8b4974898861125010dfe101837f01410bd617a81a8834b476430281a5082a3d74316c19f1da518ae16d85a70b464412305c5170c5518262ac91c68c0b383c86d841521d116d687385b48513429c82190fb051243da296ca630a5a24da2dad0fd090e44122cdd11f2202122c88c45899c5638542438e1a8a1b45646224441887210ec86b43938726294a20bd1011da610dc88a43db80f629da1dac1870a0d0de6866833b03ae46ec57f42e78f1e1102166ce3b086e3ce2161c6c70d9e0b92091c12305ed03f62ed844b01f90abe6be82691cc10a8e0dd875c8117022c88690f508264412149c68d0a190a161e288a91905099648f80af111d098e45180af126502b60568962847f26ac4bc41ab9c0e03bc75640c5801a0312070d273050901f608d83f080cb007400b807d00ca06ac2f382730bd603844408e5108a20cfc1e186a50aae03fa0d5c06500fa007400b81ab08a209cc11f8e7510b21a9419f423f84e601f422881ab09ba01945e08405047e19ec32a83791df6036c83a423f9782007400b85ab0ce617bc12484250c1a2e7477d88a9191d06ae13981aa83fb19a42cf82c28357019403e87ef017206ac06d845103f9038613980e083fb1a9483a419b880a101c2c482e682fb137420340e1869a019603e845100ca038457e856b0ada0f9451c809d013205f421d8e0081c3019403e845104e600742b583e501c2014482d8e830876418a032d29900fa11440cd82730bda0a7c00e82b926661f9c165929d11ca15ac2b682a303fa01b41ec8df91fea1d3485f8fa700ca0b04046823e83fb0624999848309b2101461f84070b1616c42df805d25fe0ed40be8007108e0abc1ed81ef1635066e03e801d033606242288273253a22a42ce8b9d25d23c9c5e0419b80fa007422882732532258c448856b01b602c4831905b1d0610d4999905e83131db440b881a82fb08948618df9160a20b20acc87b125d052e265860a81bb03bc70b407d803a005c06e807d04e6052c2f585ed0bce220430b817d067e0f0c17684c50c1207a40fc8aef014213d425b84af0cfa0dcc737930102b2062413182650ca238b20bec0dd00fa052c2f3801d002e17ac44092990bda09cc331817d0b260f1451e822519ce2fc4036823307b228ba0bec0dd0296179c00e80170bd6220494c86171ca217b4139862d096e12bc07f84590892239420b8c1f0d0e19f40acc9970eea266a0a5c07d04e6036c06e801d002e22a42ce83c505962e740fc82930c8a13141bc92990f2d01f606e801d002e09cc0be83c305da131432a8df703d207e40ac867b0c1207f42f68e2101fe1ba427184b7095e02848ac83731cde1e640a5819b172201f44ab8def082a42520fec2ed0caa19ec304801d002e10942d5859b0c0a2f020bec27301ba198c00e801702fa17ac2f685e711020cfc641906520b6379c7f1929d005a16e40fe84830b2505f613980dd0cc600746d7833f20ca416c6f38fe3253a1e1c7c385a3005a291c2dc817d059a1f6c3ee81fd057e02c43798e830b6a33740998b531e1a41dc82c479984e64a643cc415382a62072388c71112c11a5e20084e286fb0df434b479792ba21a446f896b243225b22efc5df23091e0e26d837724b509ae74884151b01037606e826a812b023c04a419ba0f6066c6f581691e2109ae00e827325321fdc94e845909d237dc3c18afd04d603bc6fc8e03081e1eb42248dfa84d713a46fb826a8f07007405187970f051fde1399299131d1f9e00e82b90f0e0b2c028426b803a4a641358783912a219c449878311151f7e06d89e08f5b03bc6fc84371bf91e1e82d8fe320ca3e1c42f85b90f0d1e964498879112e05144464799a53a263a3cbc8e513320dc44cb4785a62229223c1c17911111dd629184668edb430c4168df88ecb07e4491474d9bf201347fa47458aae1a9c37481e48e231c444cd4741925a02bc44d47298962152a392c5c104911c4e09f81af000e008a388c39d12f118de00e80172632304c8e7462f8c5e18dc2cd470b85da0cfa028c051131d0d2e004840a867f0cfc1a592ca868f0d1c4b046f7816602c444140ad912202b449046978bc21a5a36cd23f089d1b4e00e84588d1f1b4c6c14643a24a190c34790728da73aa41308e528a17142c10146a59bee101461f85bf067116be05980b110f115e601680371b390d162bc8136867f0cfc47e8345147506260c4890c897316bc25c468f86323e22050c0a105f113c64e184f112c1190e89290588b1b12bc2a545618ac216341858323205111ae2ab846a8c6318c42054513954a2a842898a9e87272a341c98aba8c6b3f04881830d214d11ae34b8bae86130c2418f830521510c267e283091f3506a623581a8834b069475f81a31c7906960d2819f1e8918c68d186e88c0b1a9c1bd42d783e20b5a23bc1c50372080a08fc4771db5028608f80a08b3b46d445440758b3a1c9424a807486970d2c47244b592ee))) (q (q (ReplayFast.packedGroup 6 0xf4a1a0c34107c9008626f856d0a7a00843aa867313ae07d40ea8939020201924ebc67b0b56275a339c6730e45275e33d860d13ad0fce63783f307e92766935820493af12dc35382e50d0e139a311c5a70632188c11549838782036c4738c848db307e436c48ad87d649940e848a19392228449680af1305063605888ac8247063409142a5826a0a92460c4f5152103ee07d80711181051e25180808043003c01081468e171c2c1a6435186da0d424e6c03126ca02d2314c205066218a24e0c031045126de2ee821f05ca268c93b927300260b4422749a3909234ea240c55905ca12024c5c56b0da5017e268805e924313246074891882e16dc2dc83bd20110d1602d9264831f262c4908891031e268a16dc02906890a9616d9075054926c63ed8418935f21a44b28dec935b1f6c34649ab9c4e029c6c6469f8fbe162449b459b9c9e36041308e908b13162434f859a8f0f17fc3c349a980d216224c6d07f1be6105484c49899c26437c20a90ec91ff23fc5308a632626317452e49878e460de24c1ce3b144a3952337c0db13d1058e1e6866e80bf017c0b1497d80124baa3b5cd2309b21daa4bbc56b1ba525d626084c90ff510ce4738433119d25ce03a890f9516243a4b8c4cd177d24665a6897c86fb11941be8204905b036c47748198b7209023ffcb6b05551c7e374840a8bc320b440c4417882e4ce438f409b81360d4c2f087fe921f41bc834843520d923b65678a1713a1199e3548352872b199c8a9438f872a0e3c476891887230e444ee42018afe080226bc2c309ad08ee11d890e92bb27841cd8942920f241c4ae490f921e270a4afc8d509e60aa41f741898312235418c808a886727741c8892c824b049421948e791ce233a219c09d0a0210ca4aec93d0a4a29da4accfdd223e0c348594957a1563f2c186910a85cf0b9c3e1490d921a082c46146938d2622aa4aac53703ad254e08891cb0901253600b80ec921b24ec486482d905a45da42fc85f1f16168c83e4947a0423e4a4a0c0db13d5235e1ce8850912f235c155475d8196070c3ae47f18bd217943f882e08d4b225c6f9430986121a92487d2e1121d0bd61d782f49277083c5ed49399376228a1b2c36513590ef61de8435087639aa49bc0db13c90a8e065804105450a961528f8b1e22309c82842a5968e0a947ca442d885a141a499c85903c924be2ca807492471244242909290ab21546e0491d8b5630a431d491b9da636341308e5e871f0e6c1c7891c854b2d1c1528eda922b0f1c1e490ee87b7370c717830d1be901ee03d83da9223153c2a9855515b5242e3cb842e91fb1cdc17448a38082051a41dc8a31275144636a869c83df16840f7407b80f6144453a4839906623f449447cfa31620ea13ec61501fd03e61c1827d0f9d036607c895501b106ae0d584371071241e291852f1275056e107815a920708142e0868c91fb14944d9469394be25e21bac54706ea1a4a47dc075149916d6848848b212d166e2da859a91eb44b41f242cd859a3cd2437c5d5249905de06d81768f771eec0fb407183ea01c2432d2ff10dd0e761ce8dbe8443088443248f1803a005a2b2cbcb13bd0fee2cf856483cf0f241fd407183ce01c20f7c5b903dd204e4788f8a8b07204c2c191c681bb037475f48d181b62342478d06905663a1a476c39112bd23a673b81d491cf0e6c1c7894091c30ce40fc82c8873b0e3c1ce8a8e8047050409f8022818b03148ee48dd815e228246bc5dd238a486a153cf91054e407a469cb471c9d0e5648d895b072a25da468cf9520e60acc74948cf948623ec4e148bb81b6270a45cccb30bc5182e15583d39382272c4e489cd0c1626fa182c3d3060a0b72167d011059d16262c491a4916f4284872830d1f6922d679d8fb7064643aa282c58b135e1412451c5110a4a24e2446c5ad1119225e1918db2912b3af47af43d187a20ec2449cc5705922bdc063488d89be0f7a445cef106463d8a067c0cf26bd22268488f19091e425a1a1c3432129204e46e81871025220e2ea906c868737bc7c88343210521f60de81b107d521ee01e8f0a8c574384874840f21b50fd600683f485b718ac16d8fc50b3e3f0a285c4cd0996142a43cc2cb236a0ae40e7437386620dcc102436587820bca182c31f060a0d922e7c3b10782173a43bd303057921d62d185f290df005c53f8ec284d709ac743486d86f60d5a433d18914a5217687b9115081e441a427c05d06ad173e10185cf04090a664898298909709bc1b047ad8f5a20d240dc81b03ad21268da80e501d2101a423d3812129210626c925a8e270dec1ad432b83761c4a0bcc1790656233a41cc0ef1c150d161a280728acf23d409a432b910a234c2b388ba82f320e4195817910fa4ac445b4825904a3c6241dc7a305790cae46888b5065622e241cc86d10ea21bc19588768a2f145c561851b1295145e28b852b129920de2b58074905b099c12d8dba904b36a40778e4490473a1453690688eb7084c0ea91bb0eb514b604081a90a5a296a410d07920fe121c83d481da6fe12249c1481b828e04640ea451f8a56147c4a748199f1641f41308dea901706cc40548178176030c01147d99f1241c46f4906b19c6013c3ec4813a38e23742c588da8ffb112c1a447f784fa03b23f7ca790e791fa6662846f06b5073e0f981eb039d15167c8909504c2) (ReplayFast.packedGroup 6 0x14ec2f18e4904aa2ec47a445e39dfe14ec12a8f490b5a4bac5be800b1ebe3c740778b431e9e30bc21c8f5684ab09540158d510e5e1b842d1841506d1161622493328a77036c78e44f78fb61374369434b8bb613dc1a58c728947281422786c7241107fe0ff844e890326ac88c841322110e460658e8486a72fec4a3840f13b50d164d682e4861f4d64579805700b206da088c1110bd24b54137411182221ad418785e50bd2161429f853b0d561abc2f684b1003a005c1bd912d09d20b0c17284bb19a233ac5d68321119d0c3e088853f0a761aac35a86af090217a42f285ed003a005c1bd84590962495418783c1070a178c4db430fa4360d141a984a3125a0c3c1c888ce861f3a1475c8e951c760c3c45d44a381b6239c7424353855600743a04345803a18a44c1874102cd044613684810bd217942f6801d002e1b3422c92550cae044493b91bd068a18bc0eb90cd0b162bfc011826f254e016c42c835a868b12042f485e5003a005c35686b106f60d6c728820506a607b40e8826f24ba128c1a286151265044613685ed02220f0c1e086cb06b60eb48bf4111803a1b3422c8111003a005c4d84111803a1b3422c826d0f0611343a281110d5a24645b141118d6e1a2410a8111098210341374783803a1b342f485e5002e1e0c3f5ce5109d11b3613685e90bca007400b84510042136436687f10f0639441ad47838bd217942f684bb075a170431746cd8afa09ba32bcd9504dd161600e80171ca218cc33d44818bda120413e801d019614fc5d88f02890317b400e80c5019614fc0fb89bb0bd2179400b8bb10cae1ab43588585090247fc761826e8caf195c00e85ed019614fc06281f7002e074c73b803b04dd19ce31987828caf2ec42f6801d018a032c29f89bb0382195c31990010f05195e00e85ed019607ac00b85e50bd22ec4062802109d20b9435383891646113c22c44738cae11ca324c1f303d60742317c01d002e18bc3244645946e21da321c4b71c3a02040108a2282bf057c26b40c584fa1b3432180c504de1fe2062c6430c8a01043cd80c509d2032c13e81bb263a0242321d07704fa1b3425b801904ea0a84321464580820322062c4db09be09f436684b7008241dc06281bb054603240fb8d9b0da607e455c844f0caa09bc205859d0cf611145e086450ce646f44b08d5b10a110ae36b842a8d3f47e483a40f981f203948d6427d803a1a7c36586cf00821fac6a9826f24ca016c0fb922d04f91fae34f92c90eaa1db60c480648d3f1a7c1e18703067e1a7c9978ce717e228f458d8c8308aa2bd2381c2ef0d3f4bec136467386aa25e21cec49d188d0e5e1ce8a570d3237241cb8a428c87190c4bc412388ca048a322c09101260cbc322466d8bfa1c0a2f8c6af095e30a45e093310b5617c434346498be21adc2f745f18bb22c2a148c01b00160a44324413d84ba0c5c09e45b58946471a2a6c5a700560c6412e822a8a7b00a419182610b6511562dc82330e5e1b842d48245082a1722229c04f08224ada189c5a304c2338c209831280e31cac02b800900e206ec1f543f3803a22a21cfc91f073e25e21e9c2e50e3d047e22a87eb023d054e4df89c513a2273c44c815311d50eae27e834b803617121a0c2050d0e48ec0ec42e1896e31ba142c66d2289088e4348de684031dac03241e587be0f842bf834a8043080435683ab08a215b429e801d0bca17a400b837b00422ec474c920125aa1dac0f9822309b2137c164835b225a09d46d78531115226ba010c0210a7a3c0c2f482010d5a007400b85e50d62079429c80210ada14f45b182e51ca20b840e881f302220a12170c2010d5a17942f4801d002e0b945b18e510d620eac0f28539004226ec24082858b0a139a100c1e50a7200842b6853d03ae074c0f981f5030606140c085ed1aba2ec410086a70d0e212c03242018ada1adc34280a1108206a423f88bb12e50796010856d0a7a176c89381d108a2462a010c02103ca176c10084531215080601085db224e07942b6853d08a20dfc999842f03aa002c00983ab0d621574932834107864b64542827512620a120f8c821124616d20f2c0210946332c22885f0835b0fd4637418984da0bba010c5ed004103ee02080b706b60f0c42d80fa80430074010853d068206240d684df0cee24e45b190cc835b06240fc81f10a7a00841a080170ada06b40ea80411272032426c8ab908a22c143f841ad83e214f41a0856d038e0d84456826e831306b426f8189004207942c58aff254e0d6a0f2c1ad09be008400b82e106b506b60108341035a19e4100855703c906b6010932724ca06b43aa853907a61a148e686850ada14f4356845107e605f44c3835a87e71a7c1a443d3a64e49940c4834100fa2d34137876c86830f0c997835b09be4c9c140d26504dd06b60e38939054612dc365935e83130f041518280804300742f285e9002e008408d836507860dec345807c8043007400b85e90bca11443aa856d0a7a062401084b70d621a9c0ec835303a900863aa8021003a11440c480170bd2179429e81ad0d5a0dec47a41ada4ea15b429e81d51f2e1ffc4e141898032071c0208939019207dc26c84b71b2a101c7cb88bb20ea09d44bd402180421ab435881b1038e137c2b6853d035a1e5c69f932709ba1d5429c867b25b219542a6871f03f20fcc1a0895f0312)) (q (ReplayFast.packedGroup 6 0x1f440b38c97189a31fc2ff81db0c4a12549c58c9a83b7198c0248167192e127c0688c8307860d7c920826e82cf28f45f38ca1049603845d08323006a1f2c39a87070e5a1e7402485fd091e16cc39f91570d3213b428e8195118a326a070c7550091034665083c10786034463f8c2b01a231fc6a98ba1189a325c652859f0cd20c6c33687ed0e6e174c5f340d18092034425f833d194a4b64334830281a328f4193833d00921b3c5d080d117ea1c0c5788ca481a32e8451e8253067a076a024ca3d043a01240688c8304a603840b341db878609cc4718b1281c3028c02480d117ce2a140c48049044a087451e8255162503461188a85009228f410e85b9044a16841e18be70496093400f404984621db400e80d1009207ec1e081ed078a03845a88d9526850346137932e80930f0c0688283043a28f412880db0b7209f45f082c104821f5c3a191430fca16ec0ed8c090092300c1c0800b003a01e2120ca3d01a2087412885b9044a16841e1824084fb034410e8a3d04a216e411285a1078608cc126c72f0dc209061ad86630b8d0346120821d147a0944136806518be2d845f8824d05820342120c33d0ed90346068805519b1087611283c1078a08741208231170e10dc6a69319057909061e08a3d16a20f146508c7701b634d2118c0a308b508761128231043a10ec6d28d688463087411283c1046210ec6b486b5075d08c651e8ca1183609145e9821d078208c46ba8d63198e0c2c4bc826d048217b41d84241814609fc5334231947a08946508c1b04661cd4383824517a6087401981fb078207b41e28323092e03842f68c7707620b040ca82b101a1087622d8b8682cf087413e82310772059c18c8b8c82cf28f42dc822502ce08c41dc821d00721f2c13e872d171a2d748a18327048108c6118845b84fa0872156c56b095e138c4c5844d0d9a15ac25784c909a2133c200845b055a387c22e84770d0e033435485410b560a4a22ec4af0d961abc50c445b8cce287a21fc4c926a110a6190869b12790f1e8da869280a70134029412d878e013c208812c816b03bc05a43cf9a061b3467b424f809e16f412785ba877f0efc0d181a11d6d0efe31690e8872b043c1ca439d8346067c76a41818302140450d9126870f12b479d42418e76000c120423586aa08d45a643858906203c4bb936286df3b6c1b78f1a86a315ac0e6835086df090c13082ef1b310dae080830e80df4b94001806e86a31acc2c643318cc60e72038c07124c90a5613e82948657354c553407184fa01c2171c5a1267d0a8e13e82a280ef166403b42c5803a1672145c1011749091e1aa82ee84730f5c1a84237927624320ffc6cb048d079e00e87b883c30f2c48a41b58de21fa20bac33105c505be367856482db0104195415b819a1fda0aac14b0e3505161e08384817f033447440778b1611ca031c68b0a7e0ea48bf4051803a1f7c5148051154617b45528077128602fc0318451153e0f3c54c40bf9542461c524407780a22a8c3ef85ed154a22f405f8a9f00c62a84145820f00ed02fe3ef85ed154a01445518a29117a19fc28c80bf15321144550820f08ce01443ef85ed06dd02fe28c867f0d061e543e981b50a2101de53e8b07149101461b58aa500a22a8426f84dd00c6241454d8a9d153e14a422e8077017e126452440bf8cfe1ea43d587af0f6e200c0f086bb0d3901de30f8a4880a31f7c1b58aa500a2005c32788bd041e148c03b8a9f0cfe2fac3ba86170cf60cf41aa890514fa29241908ee480ef22f4107836b154a15a43e1878f0a46157c05f8077128602bc0a2843f1512106c3de40bf8a4619f434a90cb231101de45e87df041e0dac55285690f821e4c3e185230dae153c2f385eb002e193c51483bf107e01dc20d922702b62a64214918106f60814617829d151229f451e868105820b1411c82370eea1f342eb8c690bf216940f34077917a1f7c107836b154a15a43e287b30abe179c2f580170c9e281422d837b040a1b4c53e81ff0992193454e40639492018c05f84df128614bc45e80af0d324c4403b81750e42201c54d861f0d4502fe45e80510fbe018c482820b14921a6426f84dd15362a741c3861f0266055486580bf02de05b419e806104e902fe294870d0fa61a8a031ca29077e22f4421883f14921a64551836f0a26061c109853308a22a642fa8905218a018c54e84d90c7a2a6c29481331ade4a8c29d835b0f2e4c9c0b080be8a2722f44a180af0a5e1a6452493111546431403b81750e3a1c843f98807229d0e1e29983a7070d0dae2f687de85170f0c34c8aa3149222f4550836f041e431414590cb06d62a7432f9181040a144c33e8466851722f4550820f0d322a8c1458a9b0d86144c33546c3917a2a841078aa30daa061c29b836b153a11a48f985070262106c22486c324c62a622d7c5af125a02bc44347eb898223ea3cdc4cf1091191e92a86d2873f0e7c4cd42c385861faa070c5dd056e191c0704783891e14f2079d2cd01e51d16222826f12c51b36224898a8a773bbc314853b1b5918a69768f49003a0f5c3668f4f00b618a49ac8e488c53007400b86288d9b3bbc7a48f611e3a18be01c85a301b6096c6a89221267d099e2d082670eae452499f462997b210ec21b8f5f1eae0ca42ed844917a20f4a29dc53b1ec1185612182ee8bc700ec3cd453b9dfe) (ReplayFast.packedGroup 6 0x15542a9854f0bd60eec1728a6f08a229921ddc5510a9e2f4427d845114e50cae2f585db02360cac0ba859d08922f42169c31f061a321c64085eb023607fc2ce423f847e2c241348c1c847f097c12e8b3883bf124424b8bce8127024c055801d03be316c65182d3019607dc11f802108a24d645e08bb126662c542048c8b192632449d0878907f10b4e5d882bb17d2322c64380390faa1cb436e87792742324c2c28c9104cf103c1fb423f8aa2153c55b81df0126007406580ab047e321c80083bb072d08fe00e80cb038e2e8c7928c9d19462ec46458be9092a0c8c3b38b150bc610d464941df8a9e036c0ef89e903be1b4c2a9854f0bd6179c9d48ab3003a005c1a241df81b602ac2aa85510aa6114413385ed03be2b6426e869083bf036c13385ed0bd60aec2289333003a005c04980a3015615540ef86bd0aa60eec169823f12a22a4c9508adc847f007497f84d909ba08743f1826f047d0b4e05d8533030e4ecc21688db0a0a24842da426788a24ccc00e80ab0aaa15442a980cb13fa27ec29c84d909ba280c4fc86191401079e4cb82d31459024e05581fb003a0ae404985970516079c6458b1517d2328c0208ba3092e0c8c3b341fb81b6337444e82b9003a15542a880cb03f6114499983ff13f907ee0c280db0aaa15442a9854f13fe283450880e90d2a4604625865302dd02ae2aa85510a9e16f459f80ab171e2ec46968ca701b635dc20a82671a8216141e482b9113a07ec4f989f107ff1a548ea43c998f6308c0558b8f194e036c5d88d2d0b7a2cfc2d482590ba6007c6a0872d0b0a1de49d08d54815702ac611425597a2114a055c5f11aaa16f459f821704aa31ec97e8d4107fe34b41e480a501562d0c6bb43ff8be2355412a8c7b25fa0ffc6a04255810a0aa410b83c91a5a16f459f8c5504aa35da1e4c5f11aaa16f459f80270eaa48045da853b090635041e4804f0bae4e4408786e48be3154421b8d2d0eaa16b4900853b0906308c21c8d71271635949c881910f4234243c58b2b0be116f62fc8d770b7a35549768d2d184600e41458c7b2742329c47e878c8bf32e3c2de8d5525da10dc69645bd8b7a17d661784490132027423286d28b7b308c6a092ed1a5a0ffe2aa855318aa01542de83ff0f021cdc1198ca68be34e8463d43f98aaa154c027841107f1177e06d82590451175e24f8d64849716dc2aa85530496015411486c907fd174e06d80390aaa154c12c804f082208a436483f8848b15542a982450df9028620f80a08b8b141c225842c8b77001c203417380d2082c3e287c70e1e1bfc0b981e301e9041e1dc803d0082041a232c56d08c916963348622846b222411a8f17090e14ea2cec37b06c91666313859f0b4e3f747308eed0e923f6a238cfd903423ba2115cde71f0e419c01585a70b6608ac830873322fa1f442384207925a081c44d42359112122424a90928093012411a434b80920d2a1a2c0490689052602481488b2b0124339430f80920c3a2c9c04910f90d0602483408ad301244ec43d380920f4a2b2c0490be10eae02483aa8abf01244db455d80921c7a091c04902451566024897086fb01241be4557809224ba1b9c04906e5146602489528a27012443845118092240a285c0490a15052e024814a82db01240b645018092182227ec049101506ce02481b281fb012407e41558092055203ec04900f9134602485de836f01240db44bf809218c2235c04908d5028602480a0894f012427e4477809211da20cc049083105d60248174893301245b142d980920b62239c0490b250b9602482e488cb0124582445d80922b221bbc04906ed116e02488c685a30124168445380922ee220ec049152d0fce02487ba800f012400343f180921ba21f5c0490d0d0f16024860c878701242e243c1809216521dcc0490ab90e1e02483f081230124048436b809215621afc0490aad0c4e02484a68617012423243038092107217dc04907d508f6024823c844f0124113420580920812101c04904050b9e0248bc4859b0c6429d40f5841603d2158c5fd0bfe3a5c857843721490a5651385c684ff0a54177427d859612ec5a842738b460bea129c35b04a301245a6424d8a6e138a120d359057908c62b5862a844b01246f98f1f064601f46cc419b8892066a10ec24305de11120fdc01d243d07d6024803b0eba032c2f186d900421b4a0edc1db1b3e4bb479a8f0f03ea3cec21d84351c763ce401d81e70b0a04044498f371e7a103c02841f59dc23cf40ed8d9f25da3cd4787862f1e6e07d436682cc83eb076c6cf81ed80920daa0edc1db0b5a0f7c1c381db17623b8471d8f0f01b610e479c8bb51e7a0c4c79b41db9e1e076c12c8ee083b7076c79a8f0f01b63cf420a89e083b73cd40ed82b91e0a3c3c06d8ee1003e1cb48a1874303da3cdc1278ef483db0ae47828f0f01b6161479c87e505823bd20edcf0f01b63cd4770801f0e6a1bcc71d82bd059a03bc22987a308923cda0b3c95d14910386057852505ce158a068c6f711ba24b2024c0d125e20122068c3c501a2059c1f980e100920f040f681f50bda4bac0059343095a3a641d8416797620122070d2010091034651e8be70e8e0384652804925b6059c33180d11096320a0b3c0d119060384652804925b619e4137899881c32f9c0708ba1006a012451e85a70646328412587cb0e66)))) (q (q (q (ReplayFast.packedGroup 6 0xcc21b8093015605340198037168a041c2488b830ad6122c5bd811d0a9e2e241888afb082a04144f941078a9e10d45c1856b0962281c082c0db16b100ce01b81ef04ae024c0558b751a2a2f0c0cf8d3108763524019856b131612c42268d4f03be1054593805b24ca041408341df8aa6153c571939f1595067e12b814d01262dd40f78d15087635242a7856b1a9e103c4f980b1003a232201bc1ef04ae053404980ab053600dc01781df1a2a125c2168d31033e08be21d8d48833f143c094856b045e0f3c0cf82d301b6324a169c5510a9e28445038955125908be4c5844d0ad6153c35a801d1782324c8af80db08ee098a0efc0ab0126053412b81ef006e154c2a7843703be120c24784951a3634842b582d30d6a08bc645820501b6132c50642d3815607bc049814d04ae00dc21b8cf10642077c24a8d210ad6153c1698c8a83bf0a6c01b843703be0b46399939c83bf00dc14d8437010e04a42aa85510a9e1f4437386df1a3610e469081df0f1a4e842138c650af60b4467887731e42322c2b582d381b6273a168c59f06420cc431241df8e6e10dc9ce403785362da45ba80370e662d6406d87e1169500de24b8037085a2dbc2a885530a9e1b9c36f8b7b16b2036c0bc8435170613e410283f109aa077c202429b9712353c21b8d2683df02ac049814d03de095c14d8b89183a0b443f080db19450b462d685550aa21cb43bc8ca31a9e092c04385d1084d0a6e2d683e317a907be2d6825701261d540f78bc3168a10e45be8bce83df02ac049825724024bac007800b001216b496a814d17020a6c16881ef181610e460b42d1964e10e459941ef8aa24e6c396879d0dbe07bc2a8872d0f3a1b7c21c849f1ab10a6e2aa8b7516962bec9cd872d0dba1de43ab93a116de2d542ee829b0bde1a2c1684257829a024c055825705a616b41948b5919462fa46458c910062103c2168ae30906124464c834b19390b4e2ed85ef16b2328c34c82d3162a0ba464587552402127c5d18be9090614f464c42e9804e007465185510aa6153c20a815915c6008464c8acd159611a423a815485a7007400b85db0aa6153c9768d9519161be451c83810d12114464882e5081e2b2a12bc14d0bb6092c06d80ab0aa6153c2f48257141a285412c8a0709b6284c30d89ce84b3187c4e74257803a05342ed824b0b5a036c2aa855308a215ac2b6889f13de27ec41e842f06fe080c26c8d9511e613344d489f88497036c2aa85530a9e17bc47881790d120b944fd81df88a228320bcc5550aa2153c4fe84511421053600e80ab01260b4c0a681df049616b496a85db176a4bac900849f04ae03bc00586f9095a4abc51c800f0eaa154c2a784510bda233426d84d70bf630ec0bc88b084af029c596424b853e16b496a8afb176a2dbc2a98755168a2d2c3f0872d0dba0ff45c441df829a02ac049829f0eaa480424181df168a2d2c3f0872d0f3a4e6424f8b7a83bf0534055920109061d5414f81df1786302c3f0872d0f3a4e640f7c49f1a89077e0a680ab05a6480497585ad25aa10e40ef80a7165a129459941df887216b43aa92010906077c24f8b7d1ab1077e043829f0aaa15449cc87a70f421c2439b878b2742109c2b881df172a09644e041df853e2c643f08bf9056e2f8a0a6c1df05a60a7c04980ab003a05341258b6917062e2421a8b7503de2bec5a5862f0e4e2dba0f7c1ef169d092e00e82571a4e348421c8d150b3e2ffc018825b1aa21cb43ce93991a36066c61c824b1a1d095e21d84371ad6352410f8535182d087e20784151a721c9c599414d8bce17b42f581df015615442a9854f029a00742b580170aa6153c3698345156505362b58ae715d6136c0a641df85a6024c05581df16d20c4c10f801d002e349c12b82b717fe319401882e90e5a1de49d08d1507760c8c1868bb7065632d212bc0ab01260b4c0ef831319e22ffc0ef8d270b3e0a7c00e85ed16d215542a8854f0792096c18f872d0e5e0eec3bc86e11a2a021c21385750b8e18642b58a76843f0b4c055809303be2da414f8cd7062a02bc5ff8257043e1cc43a78296862b02ac04982d303be2ffc055809305a6077c66b848316d20c4c21e8cf1062a0a7c2a7821f0e661da41d283a30d320d8c2b58392887b143c14f86c10d7a0e3415b8bff18ca00c412b821f0e5a1de49d08d15087a0d2c3c88d1b100a349c2fe86a10b490c4e04980ab05a6077c5b484831a4212542438bb71a36047421c81551a2909161228c38843f169c12b89c083bf124410f8b830922122c6ac81df023a120c21b81551a91066e264819a843f122c241829f06262dec2b5834b16ea0f6410f8b5527421e343a587e505822d3a10fc5510aa6153c10f85dd0b690c4e2458497090614142de83d9086e0c4c638834b18d50c4e06685d71a8a19142b584fb0625175e2ee85510aa6153c2b585b5959a2b2c2f584f905c914162458497090614142da85bd8d6a10dc2eb834b0b7a2f222ebc6b5178616f60e58b988b6b33f41a5843719ed141613b838d057910b6207883107ff459c1fb42d3803a024c16980aa87930c7c40882b516d10b4e14f855516b22fa41698c9d087210ec6498c8b25da2ed42d683e3162a32445d187e10e5a1b743ab8ca285a7005c5ac8b81191610dc64985db07920c8c1698ba287932e046458b59086e324c1ddc5db002e) (ReplayFast.packedGroup 6 0x1c01d8001006634dc0808679094201e427584e700ae15b428541078002001c0198093180a07b43218c3d1a722ef4648829b261208ca082c0b50312031e0008b25029a2ccc00384350b0a2c9a05ac001000e00cc05a92db1622343a05ac00700664ad45904099891a4e4c3fa40939622001a01bc09319c500a601985510aa61fd43b791430f3a118408a810917524c5c1928178803f168401683dd0ee21b843b7879d0aa2154c13085351932117c2bb85c88003007c04e8007006e0a2c0008c8b18ca09145ff400180660004250801f148a00a42078d4f086a35aa014c01f005200de01b840f08222ce201bc09d020d00a6000800700661284080886503024c0c99984ff08960fac0b782048003007c04e80011a36103c6af401f813a0004003801f1a3632640148d4503f631c46af93a10f12099a014c007003e0004608809d1a3632642d485d3165a04046ca801700760fa401985530b56176c0af8a9c803f027400f8029164204143c086ed013a001c64581fb18ca093c61c4029803e027400381011b2a00ec01984a10c0e031c014856d26b20fd494882fa805300a4003803b020236540638017006612842a885530a9e2b145688acb0da62b3429484cd08ea34843f381b68053001c01d81011b2a031c01984a10aa2154c2a7802115962b3423a81550a71007e0038029020236546ae829f006e00a430a8c1d003e1cb436e8098805300dc01480330942181c003863f0cf233a40f78b390f021bd411f847b17aa010496f4037805200cc25086070b4216dc13386dd0fae00dc31f86630cf2172c11f8bf319be2c7201bc2670dba1f5c30a82e2805316ac0194001800e00040218bc700650006000803300522edc25b819a805300a40008037272100a600080070066120c0cd80b5021e1224690835119e2087c0f681df16421e043be80290e6e1b9c0bd857317fe08b4019800706a2033414f8564843f0c745ff41df800e154c0f68b2107fa349a0cdc0010336045401bc79f0ef600dc61c419b825232d408d812482f31cf45cd4125800e228c05ac00700660f9c5db4001800212142468483016a049408a40b5816a0fe436e87d702f2066c5ca826105c5066e0038041272e48f46614179800e2f549cb8d6a816b066c00380b5000e04041fa81788337001c5819397166502d60f68bce800300043b786dd016900062a88553024a4e44230845f000204242b983dd081e104459c8bd502f30b8401941258f3e1dec05ac267013300dc627400783be15ac04c80b50876001c09280b5179e066c10f8d3902f235aa10fc1df043e00cc224805b0afa47ec0be845306be136456a86890c71066e5998c17045e04945e78007043e02d439686dd0f3a0fe49c88d3903363562117c0b5193a08cc6244007816a08bc249848d1ab2001c69c8d6b081e0fdc3c087370132305c6308c9c845f049405a809908762f3a003c007043f08bc2b581df843e077c01986af0b19087e0ef80b50132153c00e82590496087c4a742598132007405a854f1192087e21d822f043e35aa125c0af0131077e2a7812503be00cc0eb86b106be16ac2a98aef0c76136c55941df80661abc3af80330b561b4c05a853705a20d7c4788259068904960ef86d304c6077c092822f006602d43578a1f0a96092c16881cb019a16ac52282930802128a125c1250066092c25e822e849715442a781df15ce02d41ec8acc845f02d404c8437045d077e09280b5013210dc21d856b1a91049601984b70066176c2d581250c0e471c666824b09fe0ba2092c0b5006604940ef845105a2176c2d582d30d621a9c174c0cd05c90b462a9854f05a22b2a169c4730065077e3ee8472824b15ac01984bd016a176c09283d903bd0b462a9854f07b22b92131c4b70065092e25586071db902d601987c91a4e098c04c824b05a60b42013c0db004e02d2169cd210dce00cc25b84a1176e0a6c68d424b991600cc2d582631a42026421c8d150bb6092c2f68472853712249c842598bb20962131c03306be1abc2d5830084b31abc25783eb27550956224805b04a9061e29981870426074212bc2b3063a2e2a0f7c3f7020a2ce208ac601022a05ea0efc0330aa2153c566936109f60faa0cfc6a70409026601985ab01322d1425b819f0d4e1ac40668340833f00cc04c8b45096e11ca092c0330b5615542a9854f0ad61abc431854115ae0d1457240998132120c01981250dce4e442508b7a824b1ccc5a58b59024a2da41198b4e824b0264259803281332e240928b8301322dbc04e8b69092605e204ec7c9006502660928b8300660264244849316f62da430384c922e62f1a04cc09915f604945c18033013a1f245b4409d882a067a04cc125170600cc9738b69092600cc9738b690aaa153c21a8b750702112404c809d08ca2b5a0cfc555157a10d42248b74824b00cc09284b916d10496092848d16f629140194125824a2da40a68b6f171205e620783ff147d05361568032824b12e401941058aaa154c9c740ab800e2f0a049c0db191500de2aa85532275001e2648449080e2444092856d000d00ce04981ef006e00cc0828b69176e067c05584b106d6140425484cb09f20812055c14d03de0414055803301262da401b8bb7033e15ac258854f003a322c06d817904c6281c66582591429067e21c8d20820f349c2098b20820b)) (q (ReplayFast.packedGroup 6 0x6c48b84f10f2e14fc1f240738bda018c03980790752071c03e8b510e1614c203cc0730bda018c00e809300f207e415181f905562afc04b8d3f24ea046c0478364812706bc0c287fe80f3018c2f6801d00f2024602081bb018a0ee203cc07300c62afc03c81e9067e023e262834c80f300840ea822704064d1c35583c109a64c9c46084e480e717b4031835706c2195427a849907821a2c03e8007213a46d444b406380f2018c1d485ed00e620bc90d4073843a023c03c807301b6251c177806300e605dc00f832501b60ea48908979026a0c8c445880d1c9e3dcc6d982190b723e3c042804d02c649ba047c07900e6018c1d485ed003a07040e6821d01b625e409a849b101a0cbc11a80910b2e13044c9407980c61ad403983a90d3201e403980db0d3208741ab82ef067e126c1159067092a3c3203cc0db032a3c647c890970846424440683570e16418a039c063075217b400e8073173a22a2039c0730bda00744b0886906de0bbc35240738bda270a031c06305de2ec404740638bda018c0e782c500e5018e031833d069a1ce419f406380c6143c57b807901b6001c1b090590dde2d4a031c07901b6024c29f906320de0d8415380631139024e1779211011f0194045c00706c101e62f680db023e075c0e782ab11a214fc5ad807907c2002c8da927680f3036c40982eb092e2932039c11f138500ee40e852726fd00de06d8828803f036c6034007800e16ac8fc80070cf2007c1778064803f1ae4003c037000e007400f80c900822ec44b7806504a226ec10e82a112f204d40ff811e806f001c00e803392de09ba00fc01d000e25bc137801d000e07dc5d8896f00ca023c00f867704a2032c0ca89bb043a0a8401980370ada1144204897702460a9201bc6d3012a0e14914840a806715fc27b8bc110e6107401090010b2a138a00fc0c51271001e00e80170bd6179c15d8881000e1b4c26e84df003e2bcc1fa8247035a21e41b281a90b99007e00e82b90bd6179c00b8881000e1b4c26e898b0576007c26f856d266617b45d8829f0cc600cc15f8c570592039403980370076044a01bc1f321961e141c1803715ed00ee0f98c570076171428b8af7018648f407c90cb00f20c2421a88b680f3298c2948a5a80e7028c04588d5106a0c7c039869b120222cc53580d514e101ce18f84f310ba1dfc3f2865d0e860104916923d0e5a0ad41444033803a17ac2f380171102001c36984dd13160aec00f84df0ada2ec42f6829f0cc600cc1aa807300a2022c46a8835063e1732039c69f068600a401dc50108fa0b9c57b852c806700742f585e7002e220400386d309ba262c15d801f09be15b499985ed17620a7c331835702ea00ec34f8343006614b42c18af705cd00ee02887ad0d2500ce34f802983e22a6a00fc6d30ada2c44137884e800f00742f585e7002e220415d8bb1003e2c44137844d000e08744bc898f023e00cc0dd934e803f0ae4221801d0bd60aec2f68095005207cc0739359003e0a7c34f87d91492432c3c2811f070600de0618220800f114400e80170bd6179c7288b110b0a09bc22680070572492c00e8bb1002e0144349803303d208541ab81bb06760c2c4ba86971c4100ce00b812302fe01041dc934f017605b200fc2b924962ec415d8051003e022a014c01d002e17ac2f38e51089e1444268401f91aa20d418f801d04de1a4a003c98b0ad64e5c12882bb0bda1614137844d043a001c2a38a7f05aa12d48ac81a8800f070c1e381230351000e4fb88a700d223e2000c001000e00cc001801f256a343a00fc0010006301469e803b000e10540148bbd00824e5c69c922d003d00a601480010006301469e803b0066026469b84a1006e34e42498767063a288c3588cf4806f00cc2508607005219e4998402980760f5c0308064803f34dc242801e800701e401b8029007601840198555029a024c0018d6b19d2357c11f813d090a2f5425b84351a9e112413889a48007024c0a68079006e00a401d80610aaa105413080ab0006327422a8c488007098420a802d0aaa15442a9809d090a1fd43b3876f0eee1dc43bc879d0dea1b84230845f000a000c2bd857700e6109c8d9834f19b502ae22482711339027621a8d448127053403c80370076001c01985550aa2154c60e8c11182e105404c8485172a010425b8abd10c22b045618403089228c203cc037005200ec030855300f230745f984c9082a09a4049407980760184014827900f200dc2a9814d099202746b54079806e00a401d80610aa601e467484c9013b1054049c271133d01e60198079094210fa03cc03700760474093809d066a024c39984150ec22f54664807902d2037c627409d862e0bfc5d44093968e124c21a80aa806f00a401d80610066154c04e814d1a4e2ffc66b8d2104c200dc68d84a1099210fc23e827118720ccc65a8327130900de04e8d2700762ffc13085a30052335c01b8bb70126046c65a82ff022a4c243624093806602745db84b7024900de18b8169021e12249724029807600cc0148679013a349c5ff814d0c8634845db80791a360a6c3d38737006d00a60a680291ad6001c21a85851a9d00a60198643029a19e401d8079012602645e784850051024e01d8415179230446ac84930a6a326203cc079006500ee05a8105018e024c01d407989421324273403b820e) (ReplayFast.packedGroup 6 0x120c7fd8034809701bc0258e5508722ed47da406f9cc610e45da8fd6809744840258e3308722ed4773404b86ce167c7308439176a3f52000c3cd0b5a450400591212402120c4d580011cbe3edc7758fdf1fba2c6408785fd0b3e1c043ce86df09da1be47e98f6f010e108406e4001800222d418e831f0a75000689083e90002076c4d390eb21d2043c46c85b30bfa169c396873325ca1e743e886df08c619b433f92b30cca45e43d84001800214ec88f8ed5021e21d2000d12107d2169c025810f000217cc3828ed30e661b12025ce451eba204413087330e621da43a7804b1c8a0acc1d1836300de177414e8f19104a0afc13d406f83ae391415982bd1259012e72288110e621d3c0cb8825052d00062fe83cd021e455c58c810b02720efc0ce8b7f12360594362853d0e5a0e843ce92390dbe118c27692b30df21ed4764804b000100c6044808d1d9a1d547ac87c922363f64191920109064bb42d69141135644649cd87350df609842cf8bb5221e00c484883cb010e01bc06d802702560774807408d81121f2406f8ed11cba4bb46c58ecf0eaa390c9cd87350e0e0984191859f0b5a45040069201090602340ca81d70c4204dc08681691d2e01cc752408d8192110c06f8089176a3b1c3e48ed11cba4bb46c58ecf0eaa390c9cd87330fa21cd4383872d0ef2450c19185ad2282003c00692010906033c071851b0a5e1664307857b0bee3a5c213808d13aa39f2071ce8d01b624b415b8e7d152a39b2067ced11cba362c7678e4327361ccc3e887350e0e1cb43bc82610646167c2418eb30d36068c2cc860f0c4215ec2fb8e97000a109c27681a3107610a417c8f27019d037e3aa80890872038c5da8f510342480424192ed0eaa02243e48bb51c463f447a89113137a422406f85a301b603bc31080051399038e5da911081bf098442a40898992127c0f2404b8096022407840dd8432493a064c76b0da5031e5da8e408187030c1918bb51ea5030e5da8fd28173096c2d18294814b02e40528b811e55029676f80a51b3a3ccc78684551de502e605c8e391e62030c76f80b91c723c347998c610e5a1b7479892eb001610e479780a51b3a2ed451c8b851e59030e21d8f2a81732ec47958f31086a3cbc2c293331e5a110c79980a51b3a3c342bc85a10eae1e0439b85df1dbd02960528f0d04da00da052d2ed1e563ccc14f881505de040478682431c7210ec21b8f311e5e0954796840f1dbe160465e866309064a7c2754067810214ea01bc01d00ce22a401b85e50bd2029432c827c814b0294033835901b60d1c0318011115200dc06184191092036c92a821d0171030e03180db0022495413e821d0cb616fc05cc9650b5e3a82052c067115200dc2f285e91ca209f2033c067014a24dc45484df0c8d029603380db13da258444d80a513d21b5c107852123fa1f1438787df0172274c62088ee8173036c44d820f09ea19f429080db08ce187c4e140a581b6226c4f6848300ce001c90087df0a520f64177856b01b9019e06d88ef01b627ac052889b12c2019c177848324021f7c1ec85c31c31029649b80db01720294496820713da23bc06d89611136019c4f586d50fbe170c8a689e709b227a459889c2814b036c4b080db10d21f7c0ca80b9126e25042e180c30daa20ac413889b11de30dc4f384d913d2484c679828506e2053c0a8861b005e029436840c381b627b205fc01d02b20e4205ec33d04da0d34177833d003a005c05e85eb0bce22043e48064817b0cf41a68011067e195421288af0cf502d61089231019a02f40eb8141017d02ae27f83aa813b39441e0409983ce230a04bc01d0cae49da04ac05700b213f2049c56b13164b444d6854080c700742f680628123007400b84f706ae09241c38912811f06a40a9407d80ae113a03cc2050d1a129a031c0110195011e0618046806b00d4031407386ca0dcc1c3406391b21cd4383872d0f3a0c8c2d986df0a3a455a00dc763104a006c46c872d0f3a00c408785fd1c62118a018d09101de3b3200dce5f01de3e4200cc3170599004600d86b10d4e1abc03185ed003a005c03981d7219a00641ab8361084a18cc2ad801100622cec953401980361a9c1f5801b0d6201cc03185ed069a006455f896080e7018c177801b00e64ad403240738116018e00d806304da180c2d58675022218fa031c19f003500060008716806346f43cb9276803700c4136801a806300c4031801d0bd2179424c80170cb20d6a018c0730062075c355853f00c6007401085e90bca005c03e407380c600c400d801d002e00842f485e5022201cc03c86ad00fb0b9427040798036044490885ed003a26ec3919001260611fc25d8557126e243a039c01b003a17b42f4841d03ea09ba031c0630cee00c4003849903ad018e33b83c08063006c137801b003a49940889326803717b400d803105de01cc00e802108b2038c074927710d246f46d98225138500c600e8021115203a422c401b80c617b400e80910bda0b1400d807300c617b400e835706c2195403c8499006101e61ab82ef0366270c19788691e3d00c61b0866305de1a6435b86850d162bfc4348df31b663c7c6f28d8100621e1a00dc0730bda13c400e85ed003601e403982ef044501e616488a88037018c00e80170bba006c3459275023617a42ce401b80e617b40318d3f2372))) (q (q (ReplayFast.packedGroup 6 0x223c10586d512f2186c8a58069131d02d626f834c811726d44cb801d123e14ac4c9888f131e099426c88e5132a0354228899080e3255c31a841107b501060388041000e139a038c1c7019a07240d781bb246201c406280bb060609bc0454071838e03340e481af018202d405b827f07e605741414041838e0334038804109b603ec0624041838e0334020923d01ce02dc13f80e281cf01c449c4029a0ea00a2038c0710082136491e84dd1e7d01c605d81c7019a01c426d816d03260d6a038c0c100e2010491e80e384de2422070c04f05b5037e040812f03b622ac44d839b10fd014e0fc805281bb032c45040438086120206bc58b06e9033e2f4855e81930dac28c403f807e26aa063c0db128d030e28783bc817b142c173405383d2156201ec32d24ca004c02d805700a601c401e922d0e56164c05e8011002a190c8da80c308a221ec51c80030691030e93b82ab0022030c41689e900a222ec04689ec818700441a486f913864abc28688d6817b005c2f582bd0bce46d43ad829d05861c92057c01d002e01f41e9844e8123024430e892a8123012c45280b3110901ee1079202804f009c6e2897a80df104c5dd40458d160dec0a24031875e00441d64025804a14bc2958ab0804b25242948944801f2f5c371843080130024057803d1095002603780af053e00c401e80450082009400586630bda00248f78081028e24fc26f800f131a211c83a806d10ae241c617884d00f63c7c600841520a9003e137833d0b1e17842cd843b0a890026007800b0012008c04884dd08a228e49688031008a01041a44091801e002c0048023007a010402280af003a00c400684e30c8e02446d281b1037a09bc1ab816104061ff407540918c8e179c2f58e51268609bc271835707aa0d24617814b0bf501be32180ae80db3e2c6d984151f2500c605780bd00de00f4007800d0bda17ac2f3865904de00c40368360806308143208031059501b602880bd015e00f4137800f00de179c2f58659008a0074006800b0012190c04880c308a215b42b5817d09be03ac173858900d9030e01e826f043a0074472869300a202bc03785ed067a04a404c84e302820e7c44780c30ca205aa05ec03d04de02f205cc0b905b9030e4938925085624a205ec357015f011401e806480df00f40374085810a27b204ac05115c2352c47f402fa24208e4976836d1cae00bc771408d8dae021434c809500d2456c95280f7011a131c3e380a3067a389449686ff13a603d432a81e301a62ecc4dc81290672238416b8b3d05d9025600e889a811b05cc9524085812a186c1a7808d058e036c04a808d041a00741a7861b0daa0e3444d92ad26b604c405186bf010a119a046c0db13d2023404a861b01b61a6400e800308b6032c1db823b0e823ae204ac08d1281019e3388066811b023426f80db012a14a44f24095811a137c06d869908a22f04900847309ba10147458808811b19bc04a801d0119025636b803701b6456c4e9835504d9000e06d89eb017a11443ef80db105a247400e809513a2229c501800322d6283c26c80872402282c1ec81331c3606b43144095923a007404a8899138e45ac4e584d9010e48048db89c8812b007430d889b13c645ac4f384d9240246dc4f2408d81b6226a044cb8103ad021e4768a08810b04a428781a10ea501f602d807c80f7062c06b4077863219a48b4405389620252026c7ef0fe9012e05780b1125900d60d881bd040500c68ac837c804f4b5c9c4401b9d4e3a9475580351ca500162cf8aa880032ec45c085ad228200243e4875524024bb40078001000a009c064845117ba02244d5838d0062003400d840b0aba13a46e5826f0b6219f433181ff009626041c5897e80970f3444a856112b217f4061821b0b3e21bc2e3401b804e114424184db099e0f142f7801d071a100471083d3061601dc33e804b0ace006c11b81988097007411b886714ad00162d691410012000400280278d5a15742678498800b16b48a0800900024bb404483d7004e00740028407043a09bc2288bb500964abc1da87a5106624a44d9820901c1012e25f83a710ad00162d69141004e003c002800b24021d543e484cf09b2012c20080c880973884185807700f201ec2a4843910a5009e00085ad228200244398bc10816133c10240058f921d54002853b000200c42d6914100164bb4890802718ea0adc3cd8568804f142408783cd003e012c05381a1009a3544396873508721bec013902300a63fb2013c027010a2ed4824404da02a4264825804d08ad012e2848d911dae3a4c7408e71009a0b041394005806248042418005043a00d2002c0310eaa012c9768001010e39042778d7b0b4e17f42d691410016448490084831c6e177c39687790f3a032422f864b0886130c00284271092175463a8e34810f106c063404b976a00c4000804b0f9216b48a080a70eaa4bb421c8f1518c21cb48a1806f056e3c1c54a8ef880df09bc01b404b8eaa2ed421c8f54800300c42d6914100161d5497691212402120c04487c90002012c03780870b4e0c7c8cb869b06ce1fb42d98737102235ec1308e46810f14ec1ce810f063a04ec3828733010e02340c8825709da1be486c408d9b22098476b4087863a4ae43e582b31dad01be3e4875525da00c40448001009648040ed806f1d7210e45da90e480df) (ReplayFast.packedGroup 6 0x11601685ed07620112031c029001a012c33c835522fa05fa02ec67d120e295c529838b071a048434a89350a8e069202ac02f082d014e00e80170cb21902026c02d0bce17ac00e80170e26012c2b6802509b215ac228802d0bda116c00e86c7009a00042dd84c10a060322026c6c7004a012c2b5802d001a03fc13792ed06ed012e00692f1005a1b4c2f6845b004a179c2f5801d002e0b0c27480470fb63882023c2050c22035c1bb404582420332012c02d004a01142f684732402007400b93a7106e0dac710892109cd0116012802d0bda11cc900829f003a005c3278205173224fc17e807506d602ac71085b1005f001c331802f01710096016801d008a001c45f85ed17322e9c012874d12890116526802d0bda11cc5578045174e14ea022c02d0bda186c558402d801a011c088801d019617a42f280170102011401680db125a019c33880530a560134048804b0182037a026c01d002e39142b5804c80a700340238111126e00b600e8047001a0444065808100a6034471b802d0ce1014e00e8017008e17a42f2800d02224804022808112ee013449f4047803a0edc11d8053005200840238451178233ec02a906920e24dcc05f405584760edc06d89e101b624b467d823106b6103497c84df0a560372029c00d25e208ec1db804708a22f04029906920e203ac05f840f19f641aa029c00d008e2f04228801d06aa116c11d83b70196036c3ef892d010e033c26c856b081a365467d862b098228e429787fb060a2742023c33d008e036c49688ef117619bc0d389ec808f007411d83b7019602cc742404583b2067a01dd2f9026900de8358fe5209e41c483980550b6e086440c85ff0b3e1c52014d2ed004309bc006c00d08a200ec01b8021003a005c018836106ae03141b980c10caa10942b5833b053230a426f886b00a601fc014403b86ae008415b801d002e17ac00685e710da1b1c22882bb0bda15ac2b6879900ba170439281750f7e0ec419d8765001230ea010c03b008a00340108c29001a084c2b5836106ae001c33b8378808b0034109856b06c2137c003881b0012075a01dc03b0bda0bbc006821d073e0d8444680e280770bbc00e803701960d841ab80ad09ea020c06a40278cb20df4237400d86c2003401382ef0076372c00e8063006e005c003859b06ae011c2898459002201140ac404785de0f14435843b0bc100ee006801d00c608141e282ef008e02344358361000e00dc388898f00762f7c06a40638cee1982023c037002e17942f4806300220b0c2d784bb09320e3c7424027804e003401b801d05de0d841ab8007084a21ac222898f12c209ac058888e804f1aac2f485e5003a005c04e837b06b9003600e85e70bd6005c03f804717620f8c1ef9141001a0d5c1bd80e7043a022c5be80010f92127c01f898f233a009a023c21d003a17b4045804700fe1b4c2f385eb002e0cf41ab823706c20dec003867d01320e341cf898f132e075c09488e50ac61f14387817100d2223a04cc0990766492c4d082b70c0902661d989a10132211a023c01d0bce17b42f58017008e21b406c854706c20e9c0e581b9038a468c2358b4106ae244c22e8979103e263a06cc01d002e17ac2f3886d09f213ec36983450bda09341e84047803a1b4c2f385eb002e0364023853701df0d142714047803a03641b08007057a17ac00b85e706ae196403f86d30bda15041be80ef051e03c4023815a81e300240df813f0fce2dc2077c5eb003a005c2f383570cb217b41b08007057a0df42a0846b096206a44bc40d9803a01fc2f6833d0b1e0e7c06640bd89d200044b4408388661a2c11d403b85de01b2016c29f0196036c900802d007615ac1a48d9508a228e201dd201002e01347478349007617d45b2404d809a1b4a016d201053e005c06580db04d600b4369803b1d1e01365cc85430bd2179404e834509c100ee28f8ac50a4a252a016c0db053e032c9008d810ad60d242fa8e890ad615b4743802d1d22168422887a314720dfc739800b010602f410d81491d1a00ec71b810f0259001606d856b1d1e3a442b6848309b2114402687c925da1d5424f80d91d26393c2cd8e371d1a14bc002404d81b60d24743883d14720dfc1018d9515723604192804d1cc903663e492ed0eaa127c7498e4f1b0238dc3c18e8c813b17a42f2809c819b17ac2f385ed019a1b4c06c800701e2181410e80ee81e3151c1a284e881b31b4c41a84491722036447b84410c0a151c1568729093a13b44c481db1c1a087436f87a70ea206ac14b40ef84de20e206ccb9901b21812071c0cf053e03bc00380e308b601448398b6715a60e62077c4510bce007415e87cf200e09dc411884500a20a34137818e81c70a7c07140cf88a2007441a80cf040209bc3cc40eb972202fa073c1ff0eb20e1a071c74505720b2a067c98b0c0a20d42fa840708824bfc47b40ad82ce02b2022c5e50bd20354219868b008a22e406740b3809621fc059874081ab37a48388b910826000483540ad9d0a2d9c0564087810e019a062c6b1050e2472060c5e90bca394424c406d818e09ac03682a915bd02364b588df12b625b4046896281771644178829c806b00d439540b5855e097c12e8d8e8117022c00880b50a52266a05ac0b5132502de09a8007123902d64cd8523132e266c00e84df016a13644cc88e5132a)) (q (ReplayFast.packedGroup 6 0x3bac006c269001d00260b4831b001239747ed8fc908e209a420980e080130c6c0b481fd072a3f7427684ef0df23f52003c003253648049768003001e12b4003800321a2447c2d384ad0906001c3aa80191eba3f3c0b492e4800f00ac976875500022ec400182610b46004c9d19201090612b400692eb0012001c2fe8015003215349638af8802b029400d80a91551004e13092ed0023000c007c27501150036869910b00de14ea003c009000e02947a5841300ed001e10b88d9000e1cb2004c043219e01dc8844007879a043c0fe86db009e431a002c0b50d1d000e0048003001a004c04b40038052001c00a8025002200246148bc1003a00b400b80210006010405b89bb00e6047a001c00d004a004c0048011178230a400a8007000600b400b8021001e217c00e824317f6031c00f8307158e120c1ee87710dc215bc30d8a3511961c64058800515a1005e0128011001230a45e0802d00060054006802310be0044121800f13ea41fc84c8f95007208a439786e106d23fb2007c00f023e111c035840f002e11e2011c0091385000e004801d03ee000a010c00714aa0094008800918522f040168015001a007412180230082000c5fd801f24ca01b492c80208047002400e800d0066001c0128011001230a45e0802d002a003400e824300062fec155801f02ee125c0108353002f457c00b4021831a234a00bc4090816114422684c908ee4cb2003c00d002a0094008800918522f0400e800706aa00b4001826f24ca0fd417b8135002200744e18bfb0556007c0bb8497071a32ec33e88ab14ae293403d84df14a500560098009004a004406d80511176021441640138012009492a800d003a2e748da826f052206140f580e524ca355c4c581d0801300740068029001200f41374009804a00243698213131600742f385eb002e004c15d80071cde074c1ad81850a2a11ba009c02500121b4c109898b003a179c2f58017000630ec32481d10246060c237835b02fa0052004c009000e11442758009000e0074012801108b601045d885e70bd6005c006801300420e241bd8252804301f413740138012001c00e80250022116c0208bb1001a114400b8817002611b42604013803a0c3c1374009804a004c013802100260af40018025003a005c0178009013e28dc0118954801300c401784db00260af42f38025134600d419b89550a6e141c004922c8063495400984510bce17ac00e8017057a008427582c309d20d6c10287db017a1a3431b80348043009401080a305760ae40038041249611440128011003a116c08f8a552676294c4558a1d01a603ca010c02500260084013c755011100860098003001a114401285e70bd6004400e8017048600bc241802124ca365415e887905ae075c0e7895505861be49a1837d004e127425780af07da04d41ad85b10cc6423401882de806b00d492a8050806b00bc2418013004a179c2f5800d08a2000c008801d002e090c010806124ca0af443c82d703ae073c11b82c31b2a0df419d850f093a12bc057844f26860d6c0d4867d07d20fb43318a5314ae16c436b913308ce00c615883fa805f004c01285e70bd6003422880030022007400b802f0502075a017c0ef0a81004e01285e70bd6003422880030022007400b82b72496003c009920108e613ac1aa804904a2138c049826f1b2a0fd41a283c30df201d43f58a2b0076158416e82c10b0e030c77e4013801a00941d38451003a00841fa838702ae009400e80211b2a4bb400680030bd6003c14f801706b6193c10280130a221a3429b8c2f0b6201541a44013803a005c006802506b6193c102867d074e00841fa838708a24bb400185e7056e003c925838d002211ac8d184db0816004c01d881f00a1004e529838b14ad003e00e82808007008400980250022007400b800d00ae016402d91b512fa003c1aa80030bd6179c0da865908de03fc05d861317260af401a84772615000e006800f06aa0c944be805700b60164009800323e61be40224003804a004448e8c29236a49dc006824308a2084c0018a39083e02840f08031072e00dc4419018805b007400b927105b22bba007c97d00ae016c02c8013003a00f4007835b002a016c009801d002e0d6c42c864f0bd601e40224015853e46d40128451042628e41678477082e22440178348801f007401e8057236a01640098025002249dc614800f0426107c0c3801106b64be401882f509be1374305400f802a00940088c2905ee004c02b91b524ee007401e833d25f200b40c2800f008b01f4369402d80620bcc155808e804b00b42f685eb003a005c01283e3001201140238081042a1cac0a1866309b6045c36980fd0012007410a823d0da603a42268143023a046404084830dd635b4206934f02520a7c19e86430962171404a885707de040c03888d505622002023c02d004a002400e85e70bd6005c6b686eb06b619640764045805a17ac2f380250012007400b808109be35b4375835b0cb22532012c02d0bce17ac012804509be1364026884906b605d40294045804a00b42f685eb003a005c00686d30096193c1aa8679042a011497683f5008e495407f805f00b6113410185cf01360902022c04b04a219f401685ed008a1e14552894312ce2a82022c02d004a17b402580070cf2094401480450d2a151c260806300b9) (ReplayFast.packedGroup 2 0x5000601943e48000800b0bbc001826c80032e0400092ed1762000c90092eb093e00fc0088005014e38a46e0825f1bfd0006900800725da1d540008bb10006120c24f84ad25d6002c0048fab2536003a004d1210006004c0048fdf001a3f82009c0031dda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29342 : (runProg 6 (evenMask 217) (s29342,get4 s29342 0) p29342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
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
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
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
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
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
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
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
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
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
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h83 h88 h90 h96 h100 h102 h104 h108 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have good : Claims4 f s29342 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R Z7356 u83 83),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z5395,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,(R Z6196 u82 82),Z1808,Z1808⟩,⟨(R u49 Z2932 49),Z6825,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4758 u100 100),(R Z7531 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1038,(R (R Z5602 u32 32) u96 96),Z1038,Z1038⟩,⟨Z2135,(R Z6351 u88 88),Z2135,Z2135⟩,⟨(R u63 Z3128 63),Z6945,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4978 u76 76) u90 90),(R Z7763 u116 116),(R u104 Z392 104)⟩,⟨Z1291,Z5958,Z1291,Z1291⟩,⟨Z2339,Z6518,Z2339,Z2339⟩,⟨Z3412,(R Z7068 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z645 79),(R Z5234 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1493,Z6086,Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R Z6717 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3651,(R (R Z7199 u82 82) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4198 u90 90),(R (R Z7408 u88 88) u116 116),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5427 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1879 38),(R Z6230 u82 82),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2986,Z6855,Z2986,Z2986⟩⟩,⟨⟨Z244,Z4792,Z7580,Z244⟩,⟨Z1077,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1077,Z1077⟩,⟨(R u108 Z2165 108),(R (R Z6390 u88 88) u116 116),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3201 u54 54),Z6973,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5063 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,Z5991,Z1307,Z1307⟩,⟨Z2360,Z6555,Z2360,Z2360⟩,⟨Z3456,Z7097,Z3456,Z3456⟩⟩,⟨⟨Z689,(R Z5273 u100 100),Z689,Z689⟩,⟨Z1520,(R Z6114 u88 88),Z1520,Z1520⟩,⟨(R u49 Z2544 49),Z6738,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3701,(R (R Z7224 u82 82) u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4514 u32 32) u96 96) u100 100),Z7444,(R u65 Z66 65)⟩,⟨Z941,(R Z5517 u90 90),Z941,Z941⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),(R Z6264 u83 83),(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R Z3016 u90 90),Z6893,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z287,(R (R Z4854 u32 32) u96 96),Z7648,Z287⟩,⟨Z1130,(R Z5768 u100 100),Z1130,Z1130⟩,⟨Z2187,Z6434,Z2187,Z2187⟩,⟨(R u63 Z3239 63),(R Z6998 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z503,(R (R Z5127 u32 32) u96 96),Z503,Z503⟩,⟨Z1397,Z6028,Z1397,Z1397⟩,⟨(R Z2395 u102 102),Z6599,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3506,Z7128,Z3506,Z3506⟩⟩,⟨⟨Z711,(R Z5328 u90 90),Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6138,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R (R Z2645 u83 83) u116 116) u119 119),(R Z6758 u82 82),(R (R (R Z2645 u83 83) u116 116) u119 119),(R (R (R Z2645 u83 83) u116 116) u119 119)⟩,⟨Z3758,(R Z7253 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,(R Z4562 u100 100),(R Z7506 u88 88),Z141⟩,⟨Z986,(R (R Z5547 u90 90) u100 100),Z986,Z986⟩,⟨Z2105,Z6306,Z2105,Z2105⟩,⟨Z3068,(R (R Z6914 u82 82) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4923 u76 76) u90 90),Z7701,(R u79 Z340 79)⟩,⟨Z1235,Z5830,Z1235,Z1235⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6472,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3320,(R Z7042 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5197 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6054,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6664 u116 116),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3585,(R Z7171 u116 116),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5363 u32 32) u96 96) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6174 u82 82),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2744 113),(R Z6790 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3803,(R (R Z7291 u82 82) u116 116),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R Z7366 u83 83),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z5401,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),(R Z6202 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2947 113),Z6830,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4770 u90 90),(R Z7540 u88 88),(R u1 Z207 1)⟩,⟨Z1046,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1046,Z1046⟩,⟨Z2143,(R Z6362 u88 88),Z2143,Z2143⟩,⟨(R u127 Z3153 127),(R Z6950 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,(R (R (R Z5005 u32 32) u76 76) u96 96),Z7783,Z406⟩,⟨Z1295,(R Z5963 u82 82),Z1295,Z1295⟩,⟨Z2344,Z6531,Z2344,Z2344⟩,⟨Z3420,Z7081,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5247 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,(R Z6091 u116 116),Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6722,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3663,(R (R Z7204 u82 82) u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4270 u32 32) u96 96),Z7422,(R u1 Z37 1)⟩,⟨Z887,(R (R (R Z5454 u32 32) u96 96) u100 100),Z887,Z887⟩,⟨Z1912,(R (R Z6240 u83 83) u88 88),Z1912,Z1912⟩,⟨Z2991,(R Z6871 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4802 u32 32) u96 96),Z7596,(R u38 Z256 38)⟩,⟨Z1082,(R (R Z5728 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2169,(R Z6400 u88 88),Z2169,Z2169⟩,⟨Z3209,(R Z6979 u116 116),Z3209,Z3209⟩⟩,⟨⟨Z459,Z5072,Z459,Z459⟩,⟨Z1356,Z6000,Z1356,Z1356⟩,⟨(R u38 Z2365 38),(R Z6560 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3465,Z7107,Z3465,Z3465⟩⟩,⟨⟨Z695,Z5291,Z695,Z695⟩,⟨Z1536,Z6119,Z1536,Z1536⟩,⟨(R u49 Z2551 49),Z6744,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3707,(R Z7229 u82 82),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4524 u32 32) u96 96),Z7467,Z88⟩,⟨Z973,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z973,Z973⟩,⟨(R u104 Z2004 104),(R Z6279 u83 83),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3024 63),Z6900,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4864 u100 100),(R Z7657 u116 116),(R Z296 u102 102)⟩,⟨(R (R Z1176 u83 83) u88 88),(R Z5773 u100 100),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R u108 Z2217 108),(R Z6439 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3255 127),Z7012,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5147 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1404,(R Z6034 u82 82),Z1404,Z1404⟩,⟨(R Z2399 u102 102),Z6615,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3524,Z7136,Z3524,Z3524⟩⟩,⟨⟨Z715,(R Z5333 u90 90),Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6147,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u56 56),(R Z6764 u83 83),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3762,(R Z7259 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z159,(R Z4735 u76 76),(R Z7512 u88 88),Z159⟩,⟨Z990,(R Z5562 u90 90),Z990,Z990⟩,⟨Z2110,Z6314,Z2110,Z2110⟩,⟨Z3086,(R Z6922 u83 83),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z346 79),(R Z4937 u76 76),(R Z7727 u116 116),(R u79 Z346 79)⟩,⟨Z1256,Z5849,Z1256,Z1256⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6483 u116 116),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3325,(R Z7047 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z579,Z5202,Z579,Z579⟩,⟨Z1464,Z6063,Z1464,Z1464⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6690 u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3602,(R (R Z7178 u82 82) u83 83),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5369 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R (R Z6179 u82 82) u88 88),Z1765,Z1765⟩,⟨(R u120 (R u118 Z2790 118) 120),(R Z6795 u88 88),(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩,⟨Z3847,(R (R Z7316 u83 83) u88 88),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R Z7387 u83 83),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),Z5408,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1822,(R Z6211 u82 82),Z1822,Z1822⟩,⟨(R u113 Z2956 113),(R Z6836 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4774 u100 100),(R Z7553 u88 88),(R u65 Z225 65)⟩,⟨Z1063,(R Z5668 u100 100),Z1063,Z1063⟩,⟨Z2153,(R Z6367 u88 88),Z2153,Z2153⟩,⟨(R u127 Z3164 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z5011 u32 32) u76 76) u96 96),(R Z7805 u116 116),(R u1 Z421 1)⟩,⟨Z1299,Z5970,Z1299,Z1299⟩,⟨(R u38 Z2350 38),Z6536,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3436,(R Z7085 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5260 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,Z6100,Z1506,Z1506⟩,⟨(R u113 Z2534 113),Z6730,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3675,(R (R Z7211 u82 82) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4328 u32 32) u96 96),Z7430,(R u1 Z41 1)⟩,⟨Z925,(R (R Z5463 u32 32) u96 96),Z925,Z925⟩,⟨(R Z1922 u102 102),(R Z6248 u83 83),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3002,(R Z6882 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u38 Z263 38),(R Z4822 u90 90),Z7611,(R u38 Z263 38)⟩,⟨Z1090,(R (R Z5737 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u108 Z2175 108),Z6408,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u118 Z3221 118),Z6984,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z473,Z5081,Z473,Z473⟩,⟨Z1371,Z6013,Z1371,Z1371⟩,⟨Z2377,Z6571,Z2377,Z2377⟩,⟨Z3491,Z7114,Z3491,Z3491⟩⟩,⟨⟨Z703,Z5308,Z703,Z703⟩,⟨(R (R Z1549 u90 90) u96 96),Z6126,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2594,(R Z6749 u82 82),Z2594,Z2594⟩,⟨Z3718,(R Z7238 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4532 u32 32) u96 96),(R Z7491 u88 88),(R u1 Z101 1)⟩,⟨Z977,(R (R (R Z5537 u32 32) u90 90) u96 96),Z977,Z977⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z6284 u83 83) u116 116),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u127 Z3049 127),(R Z6904 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z300,Z4900,(R Z7682 u116 116),Z300⟩,⟨Z1185,(R Z5785 u100 100),Z1185,Z1185⟩,⟨(R u108 Z2224 108),Z6450,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3262 127),Z7026,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z517 15),Z5166,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1414,(R Z6040 u83 83),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6620 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3551,Z7146,Z3551,Z3551⟩⟩,⟨⟨Z719,(R Z5339 u90 90),Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,(R Z6775 u83 83),Z2700,Z2700⟩,⟨Z3771,(R Z7266 u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4740 u32 32) u76 76) u96 96),(R (R Z7519 u88 88) u116 116),Z164⟩,⟨(R (R (R Z1020 u82 82) u83 83) u116 116),(R Z5576 u90 90),(R (R (R Z1020 u82 82) u83 83) u116 116),(R (R (R Z1020 u82 82) u83 83) u116 116)⟩,⟨Z2116,Z6327,Z2116,Z2116⟩,⟨(R Z3097 u44 44),(R Z6931 u83 83),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4942 u76 76) u100 100),Z7735,(R Z375 u40 40)⟩,⟨Z1274,(R Z5890 u83 83),Z1274,Z1274⟩,⟨Z2312,Z6495,Z2312,Z2312⟩,⟨Z3352,(R (R Z7054 u83 83) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z589 u44 44),Z5218,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1479,Z6068,Z1479,Z1479⟩,⟨(R u49 Z2510 49),Z6699,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3633,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z747 79),(R Z5377 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1782,(R Z6186 u82 82),Z1782,Z1782⟩,⟨(R u63 Z2821 63),(R (R Z6803 u88 88) u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3858,(R Z7321 u83 83),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R Z7400 u88 88),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5418 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6220 u82 82),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2977,(R Z6845 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z233 65),(R Z4785 u90 90),(R (R Z7565 u88 88) u116 116),(R u65 Z233 65)⟩,⟨Z1072,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1072,Z1072⟩,⟨(R Z2159 u44 44),(R Z6379 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3177,Z6967,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),Z5057,(R Z7837 u116 116),(R u65 Z437 65)⟩,⟨Z1303,Z5978,Z1303,Z1303⟩,⟨(R u38 Z2356 38),Z6546,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3451,(R Z7091 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z677,(R (R Z5266 u32 32) u96 96),Z677,Z677⟩,⟨Z1510,(R Z6106 u83 83),Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R Z6734 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3684,(R Z7216 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4426 u32 32) u96 96),Z7436,(R u1 Z45 1)⟩,⟨Z935,(R Z5509 u90 90),Z935,Z935⟩,⟨(R u38 Z1933 38),(R Z6255 u83 83),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3012,Z6889,Z3012,Z3012⟩⟩,⟨⟨Z276,Z4845,(R Z7640 u116 116),Z276⟩,⟨(R u118 Z1112 118),(R (R Z5748 u32 32) u96 96),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2179,Z6414,Z2179,Z2179⟩,⟨(R u63 Z3232 63),Z6991,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z483,(R Z5110 u90 90),Z483,Z483⟩,⟨(R Z1392 u83 83),(R Z6019 u116 116),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨Z2384,Z6587,Z2384,Z2384⟩,⟨Z3498,Z7120,Z3498,Z3498⟩⟩,⟨⟨Z707,(R (R Z5316 u32 32) u96 96),Z707,Z707⟩,⟨Z1553,Z6132,Z1553,Z1553⟩,⟨(R u49 Z2598 49),(R Z6753 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3735,(R (R Z7245 u82 82) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4540 u32 32) u96 96),(R Z7501 u88 88),(R u65 Z116 65)⟩,⟨Z982,(R (R Z5543 u90 90) u100 100),Z982,Z982⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6294 u88 88),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z3057 127),(R Z6908 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4916 u76 76),Z7691,(R u79 Z328 79)⟩,⟨(R (R Z1204 u32 32) u56 56),Z5823,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R u108 Z2269 108),Z6458,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3270 63),(R Z7038 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5189,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6047 u88 88),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6659,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3572,Z7159,Z3572,Z3572⟩⟩,⟨⟨Z723,Z5348,Z723,Z723⟩,⟨(R u38 Z1723 38),Z6166,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6782,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3794,(R Z7279 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4751,(R Z7525 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1025,(R (R Z5587 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2130,Z6346,Z2130,Z2130⟩,⟨(R u108 Z3113 108),Z6936,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z380,(R Z4951 u76 76),(R Z7745 u116 116),Z380⟩,⟨(R Z1286 u90 90),Z5954,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2327,Z6504,Z2327,Z2327⟩,⟨Z3375,(R Z7060 u83 83),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1483,Z6078,Z1483,Z1483⟩,⟨(R u49 Z2516 49),(R Z6708 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3642,(R Z7191 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z751 79),Z5390,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1787,(R Z6191 u82 82),Z1787,Z1787⟩,⟨(R u49 Z2914 49),Z6819,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3866,(R Z7342 u83 83),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R Z7358 u83 83),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),Z5396,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,(R Z6198 u82 82),Z1809,Z1809⟩,⟨(R u113 Z2940 113),(R Z6826 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z194,Z4761,(R Z7535 u88 88),Z194⟩,⟨Z1039,(R (R Z5604 u32 32) u96 96),Z1039,Z1039⟩,⟨Z2136,(R Z6354 u88 88),Z2136,Z2136⟩,⟨(R u63 Z3140 63),(R Z6947 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 Z394 104),(R (R (R Z4980 u32 32) u76 76) u96 96),Z7765,(R u104 Z394 104)⟩,⟨Z1292,Z5959,Z1292,Z1292⟩,⟨Z2340,Z6519,Z2340,Z2340⟩,⟨Z3413,Z7069,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5236 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,Z6087,Z1494,Z1494⟩,⟨(R u113 Z2527 113),Z6719,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3654,(R Z7201 u82 82),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4210 u32 32) u96 96),(R Z7410 u88 88),(R u65 Z34 65)⟩,⟨Z875,(R (R Z5432 u32 32) u96 96),Z875,Z875⟩,⟨(R u38 Z1880 38),(R Z6231 u82 82),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2987,Z6857,Z2987,Z2987⟩⟩,⟨⟨Z247,Z4795,Z7587,Z247⟩,⟨Z1078,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1078,Z1078⟩,⟨(R u108 Z2166 108),(R (R Z6391 u88 88) u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3202 u54 54),Z6974,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),Z5066,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1308,Z5992,Z1308,Z1308⟩,⟨(R u38 Z2362 38),Z6556,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3458,Z7098,Z3458,Z3458⟩⟩,⟨⟨Z690,(R Z5276 u100 100),Z690,Z690⟩,⟨(R Z1521 u32 32),(R Z6115 u88 88),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2545 49),Z6739,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3703,(R Z7226 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4515 u32 32) u96 96) u100 100),Z7449,(R u65 Z68 65)⟩,⟨Z970,(R (R (R Z5521 u32 32) u90 90) u96 96),Z970,Z970⟩,⟨Z1977,(R Z6270 u83 83),Z1977,Z1977⟩,⟨(R Z3017 u90 90),Z6895,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z290,(R (R Z4855 u32 32) u96 96),(R Z7649 u116 116),Z290⟩,⟨Z1135,(R Z5769 u100 100),Z1135,Z1135⟩,⟨Z2189,Z6435,Z2189,Z2189⟩,⟨(R u63 Z3241 63),Z7001,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5138 u32 32) u96 96) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1398,Z6030,Z1398,Z1398⟩,⟨(R Z2396 u102 102),Z6600,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3517,Z7131,Z3517,Z3517⟩⟩,⟨⟨Z712,(R (R (R Z5329 u32 32) u90 90) u96 96),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6139,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2667,(R Z6760 u82 82),Z2667,Z2667⟩,⟨Z3759,(R (R Z7254 u82 82) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z146,Z4658,(R Z7508 u88 88),Z146⟩,⟨Z987,(R (R Z5550 u90 90) u100 100),Z987,Z987⟩,⟨Z2107,Z6310,Z2107,Z2107⟩,⟨Z3071,(R Z6916 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),(R Z4924 u76 76),(R Z7702 u116 116),(R u79 Z341 79)⟩,⟨Z1236,Z5831,Z1236,Z1236⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6478,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3321,(R Z7043 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R Z562 u76 76),(R Z5198 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1447,Z6058,Z1447,Z1447⟩,⟨(R (R Z2476 u40 40) u44 44),Z6670,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3589,(R (R (R Z7174 u82 82) u83 83) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5365 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6175 u82 82),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2745 113),Z6792,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3823,(R (R Z7308 u83 83) u88 88),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R Z7373 u83 83),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z5402,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1815 u100 100),(R Z6203 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2952 113),Z6831,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z212 1),Z4771,(R Z7542 u88 88),(R u1 Z212 1)⟩,⟨Z1048,(R (R Z5656 u32 32) u96 96),Z1048,Z1048⟩,⟨Z2144,(R Z6363 u88 88),Z2144,Z2144⟩,⟨(R u127 Z3154 127),(R Z6951 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5006 u32 32) u76 76) u96 96),Z7793,(R u1 Z411 1)⟩,⟨Z1296,(R Z5964 u82 82),Z1296,Z1296⟩,⟨Z2345,Z6532,Z2345,Z2345⟩,⟨Z3432,(R Z7082 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z657 79),(R Z5248 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,(R Z6092 u116 116),Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6725,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3665,(R (R Z7205 u82 82) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4271 u32 32) u96 96),Z7423,(R u1 Z38 1)⟩,⟨Z888,(R (R Z5457 u32 32) u96 96),Z888,Z888⟩,⟨(R Z1918 u102 102),(R Z6242 u83 83),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2992,Z6873,Z2992,Z2992⟩⟩,⟨⟨(R u38 Z257 38),(R (R (R Z4815 u32 32) u90 90) u96 96),Z7601,(R u38 Z257 38)⟩,⟨Z1084,(R (R Z5731 u32 32) u96 96),Z1084,Z1084⟩,⟨Z2172,Z6402,Z2172,Z2172⟩,⟨(R u118 Z3211 118),Z6981,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z460,(R Z5074 u90 90),Z460,Z460⟩,⟨Z1364,Z6006,Z1364,Z1364⟩,⟨(R u38 Z2366 38),Z6566,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3467,Z7108,Z3467,Z3467⟩⟩,⟨⟨Z696,Z5296,Z696,Z696⟩,⟨Z1546,Z6120,Z1546,Z1546⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6745 u116 116),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3710,(R Z7234 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4526 u32 32) u96 96),(R Z7487 u116 116),(R u1 Z89 1)⟩,⟨Z974,(R (R (R Z5534 u32 32) u90 90) u96 96),Z974,Z974⟩,⟨(R u104 Z2007 104),(R Z6280 u83 83),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3025 63),(R (R Z6901 u82 82) u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4867 u100 100),Z7659,(R Z297 u102 102)⟩,⟨(R (R (R Z1177 u83 83) u88 88) u119 119),(R Z5775 u100 100),(R (R (R Z1177 u83 83) u88 88) u119 119),(R (R (R Z1177 u83 83) u88 88) u119 119)⟩,⟨(R u108 Z2218 108),(R Z6440 u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3256 127),(R Z7013 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5150 u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1408,(R Z6035 u82 82),Z1408,Z1408⟩,⟨(R Z2400 u102 102),Z6616,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3525,Z7141,Z3525,Z3525⟩⟩,⟨⟨Z716,(R Z5334 u90 90),Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6148,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2671,(R (R Z6765 u83 83) u88 88),Z2671,Z2671⟩,⟨Z3763,(R Z7261 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4737 u76 76) u90 90),(R Z7513 u88 88),Z160⟩,⟨(R (R (R Z1017 u82 82) u83 83) u88 88),(R Z5565 u90 90),(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨Z2112,Z6319,Z2112,Z2112⟩,⟨(R Z3094 u44 44),(R Z6924 u83 83),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z349,(R (R Z4938 u76 76) u90 90),Z7729,Z349⟩,⟨Z1259,Z5853,Z1259,Z1259⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6490,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3327,(R Z7049 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z586,Z5204,Z586,Z586⟩,⟨Z1470,Z6064,Z1470,Z1470⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6691 u116 116),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3613,(R (R Z7180 u82 82) u83 83),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5371 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,(R (R Z6180 u82 82) u88 88),Z1770,Z1770⟩,⟨(R u120 (R u118 Z2792 118) 120),(R Z6796 u88 88),(R u120 (R u118 Z2792 118) 120),(R u120 (R u118 Z2792 118) 120)⟩,⟨Z3848,(R (R (R Z7317 u83 83) u88 88) u116 116),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3974 u76 76),(R (R Z7392 u83 83) u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),Z5413,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1828,(R Z6212 u82 82),Z1828,Z1828⟩,⟨(R u113 Z2958 113),Z6838,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4780,(R Z7556 u88 88),(R u65 Z226 65)⟩,⟨Z1064,Z5681,Z1064,Z1064⟩,⟨Z2154,(R Z6371 u88 88),Z2154,Z2154⟩,⟨(R u127 Z3165 127),(R Z6958 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z5047 u76 76),Z7807,(R u1 Z424 1)⟩,⟨Z1300,(R Z5974 u88 88),Z1300,Z1300⟩,⟨Z2351,Z6538,Z2351,Z2351⟩,⟨Z3437,(R Z7086 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z669,(R (R Z5261 u32 32) u96 96),Z669,Z669⟩,⟨Z1507,(R Z6102 u82 82),Z1507,Z1507⟩,⟨(R u113 Z2535 113),(R Z6731 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3680,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4378 u32 32) u90 90) u96 96),Z7433,(R u1 Z42 1)⟩,⟨Z926,(R Z5469 u100 100),Z926,Z926⟩,⟨Z1923,(R Z6250 u83 83),Z1923,Z1923⟩,⟨Z3003,(R Z6884 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u38 Z267 38),(R Z4825 u90 90),(R Z7627 u116 116),(R u38 Z267 38)⟩,⟨Z1093,(R (R Z5739 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u108 Z2176 108),Z6410,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3222,Z6986,Z3222,Z3222⟩⟩,⟨⟨Z475,Z5084,Z475,Z475⟩,⟨(R Z1388 u83 83),Z6015,(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨Z2378,Z6572,Z2378,Z2378⟩,⟨Z3493,(R Z7115 u116 116),Z3493,Z3493⟩⟩,⟨⟨Z704,Z5309,Z704,Z704⟩,⟨(R Z1550 u96 96),Z6128,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2595 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3719,(R Z7239 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4534 u32 32) u96 96),(R Z7497 u88 88),(R u1 Z103 1)⟩,⟨Z979,(R (R (R Z5538 u32 32) u90 90) u96 96),Z979,Z979⟩,⟨(R u104 Z2065 104),(R Z6290 u83 83),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3050 127),(R Z6905 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4903,Z7684,(R u15 Z308 15)⟩,⟨Z1188,(R Z5788 u100 100),Z1188,Z1188⟩,⟨(R u108 Z2225 108),Z6452,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R u127 (R Z3263 u119 119) 127) u128 128),(R Z7031 u116 116),(R (R u127 (R Z3263 u119 119) 127) u128 128),(R (R u127 (R Z3263 u119 119) 127) u128 128)⟩⟩,⟨⟨(R u15 Z518 15),Z5174,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1418,Z6042,Z1418,Z1418⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6626,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3553,Z7148,Z3553,Z3553⟩⟩,⟨⟨Z720,(R (R Z5341 u32 32) u96 96),Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6158 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2718 49),(R (R Z6776 u83 83) u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3773,(R Z7268 u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z165,(R Z4744 u76 76),(R Z7521 u88 88),Z165⟩,⟨(R (R (R Z1021 u83 83) u88 88) u116 116),(R Z5577 u90 90),(R (R (R Z1021 u83 83) u88 88) u116 116),(R (R (R Z1021 u83 83) u88 88) u116 116)⟩,⟨Z2121,Z6334,Z2121,Z2121⟩,⟨(R u108 Z3100 108),(R Z6932 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4944 u76 76),Z7737,(R Z377 u40 40)⟩,⟨(R Z1282 u90 90),Z5915,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2318,Z6496,Z2318,Z2318⟩,⟨Z3357,(R Z7056 u83 83),Z3357,Z3357⟩⟩,⟨⟨(R Z590 u44 44),Z5221,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1480,Z6070,Z1480,Z1480⟩,⟨(R u49 Z2511 49),Z6700,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3637,(R (R Z7188 u82 82) u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z748 79),(R Z5378 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,(R Z6187 u82 82),Z1783,Z1783⟩,⟨(R u63 Z2824 63),(R Z6805 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3860,(R Z7331 u83 83),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4080 u32 32) u76 76) u96 96),(R Z7401 u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5419 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R (R Z6222 u82 82) u116 116),Z1871,Z1871⟩,⟨Z2978,Z6847,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4788 u32 32) u96 96),Z7567,(R u65 Z237 65)⟩,⟨Z1074,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1074,Z1074⟩,⟨(R Z2162 u44 44),(R Z6386 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3196,Z6970,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z440 65),(R Z5059 u90 90),Z7839,(R u65 Z440 65)⟩,⟨Z1304,Z5982,Z1304,Z1304⟩,⟨(R u38 Z2357 38),Z6547,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3452,(R (R Z7092 u88 88) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z682,(R (R Z5267 u32 32) u96 96),Z682,Z682⟩,⟨Z1517,(R Z6107 u83 83),Z1517,Z1517⟩,⟨(R u113 Z2540 113),Z6735,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3686,(R Z7217 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4470 u32 32) u96 96),Z7440,(R u65 Z62 65)⟩,⟨Z938,(R (R (R Z5510 u32 32) u90 90) u96 96),Z938,Z938⟩,⟨(R u38 Z1942 38),(R Z6256 u83 83),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z3013 u90 90),Z6890,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z281,Z4847,Z7642,Z281⟩,⟨(R u118 Z1122 118),(R (R Z5749 u32 32) u96 96),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2180,Z6420,Z2180,Z2180⟩,⟨(R u63 Z3233 63),Z6992,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z484,(R Z5111 u90 90),Z484,Z484⟩,⟨(R Z1393 u83 83),(R Z6020 u116 116),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2386,Z6588,Z2386,Z2386⟩,⟨Z3500,Z7124,Z3500,Z3500⟩⟩,⟨⟨Z708,Z5320,Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6134,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2607 49),(R Z6754 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3739,(R Z7247 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4546 u32 32) u96 96),(R Z7502 u88 88),(R u65 Z118 65)⟩,⟨Z983,(R (R Z5544 u90 90) u100 100),Z983,Z983⟩,⟨Z2083,(R Z6295 u88 88),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z6909 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4917 u76 76),Z7693,(R u79 Z331 79)⟩,⟨(R Z1205 u56 56),Z5824,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2271 108),Z6463,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3317,(R (R Z7039 u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z551 79),(R Z5194 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6048 u88 88),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6660,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3575,Z7162,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z726 15),Z5351,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1724 38),Z6168,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6783,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3797,(R (R Z7280 u82 82) u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4754 u90 90),(R Z7527 u88 88),(R Z190 u100 100)⟩,⟨Z1031,Z5591,Z1031,Z1031⟩,⟨Z2131,Z6347,Z2131,Z2131⟩,⟨(R (R Z3119 u116 116) u128 128),Z6937,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u104 Z383 104),(R (R (R Z4955 u32 32) u76 76) u96 96),Z7755,(R u104 Z383 104)⟩,⟨Z1287,Z5955,Z1287,Z1287⟩,⟨Z2329,Z6510,Z2329,Z2329⟩,⟨Z3378,(R Z7062 u83 83),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5225 u90 90) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,Z6079,Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6713,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3644,(R Z7192 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z752 79),Z5391,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1788,(R Z6192 u82 82),Z1788,Z1788⟩,⟨(R u49 Z2917 49),Z6820,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3868,(R (R Z7350 u83 83) u116 116),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R (R Z7359 u83 83) u116 116),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z5398,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1812 u100 100),(R Z6199 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2943 113),Z6828,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4766,(R (R Z7536 u88 88) u116 116),(R u1 Z200 1)⟩,⟨Z1044,(R (R Z5606 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2141,(R Z6358 u88 88),Z2141,Z2141⟩,⟨(R u127 Z3151 127),(R Z6948 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 Z397 104),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R Z7767 u116 116),(R u104 Z397 104)⟩,⟨Z1293,Z5960,Z1293,Z1293⟩,⟨Z2342,Z6520,Z2342,Z2342⟩,⟨Z3417,Z7071,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z647 79),Z5241,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,Z6088,Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z6720,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3656,(R (R Z7202 u82 82) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z35,(R Z4214 u100 100),Z7411,Z35⟩,⟨Z885,Z5436,Z885,Z885⟩,⟨Z1891,(R Z6232 u82 82),Z1891,Z1891⟩,⟨Z2989,Z6862,Z2989,Z2989⟩⟩,⟨⟨(R u38 Z251 38),Z4797,Z7591,(R u38 Z251 38)⟩,⟨Z1079,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1079,Z1079⟩,⟨Z2167,(R Z6398 u88 88),Z2167,Z2167⟩,⟨(R Z3203 u54 54),Z6976,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z5067,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,Z5995,Z1341,Z1341⟩,⟨(R u38 Z2363 38),(R Z6558 u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3460,(R Z7104 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z691,Z5285,Z691,Z691⟩,⟨(R Z1526 u32 32),(R Z6116 u88 88),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2549 49),Z6740,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3704,(R Z7227 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4516 u32 32) u96 96) u100 100),(R Z7450 u116 116),(R u65 Z70 65)⟩,⟨Z971,(R (R Z5522 u90 90) u100 100),Z971,Z971⟩,⟨(R Z2001 u40 40),(R Z6272 u83 83),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3018,Z6897,Z3018,Z3018⟩⟩,⟨⟨Z294,(R (R Z4857 u32 32) u96 96),Z7651,Z294⟩,⟨Z1136,(R Z5770 u100 100),Z1136,Z1136⟩,⟨(R Z2212 u44 44),Z6436,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3247 63),(R Z7006 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5141 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1402,Z6031,Z1402,Z1402⟩,⟨Z2397,Z6607,Z2397,Z2397⟩,⟨Z3519,Z7133,Z3519,Z3519⟩⟩,⟨⟨Z713,(R (R Z5330 u90 90) u100 100),Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6140,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u56 56),(R (R Z6761 u82 82) u116 116),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3760,(R Z7256 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z156,(R Z4733 u76 76),(R (R Z7509 u88 88) u116 116),Z156⟩,⟨Z988,(R Z5560 u90 90),Z988,Z988⟩,⟨Z2108,Z6311,Z2108,Z2108⟩,⟨Z3082,(R (R Z6918 u83 83) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4926 u32 32) u76 76) u96 96),Z7711,(R u79 Z343 79)⟩,⟨Z1247,Z5839,Z1247,Z1247⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6480,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3323,(R Z7044 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z567,Z5200,Z567,Z567⟩,⟨Z1452,Z6060,Z1452,Z1452⟩,⟨(R Z2477 u44 44),Z6671,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3591,(R (R Z7176 u82 82) u83 83),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5366 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1762 u100 100),(R Z6176 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u118 Z2781 118) 120),(R Z6793 u88 88),(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩,⟨Z3830,(R (R Z7309 u83 83) u88 88),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R (R Z7374 u83 83) u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),Z5404,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,(R Z6204 u82 82),Z1817,Z1817⟩,⟨(R u113 Z2953 113),Z6833,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4772,(R (R Z7543 u88 88) u116 116),(R u1 Z213 1)⟩,⟨Z1051,(R (R Z5659 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2145,(R Z6364 u88 88),Z2145,Z2145⟩,⟨(R u127 Z3162 127),(R Z6953 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5008 u32 32) u76 76) u96 96),(R Z7795 u116 116),(R u1 Z414 1)⟩,⟨Z1297,(R Z5966 u83 83),Z1297,Z1297⟩,⟨Z2347,Z6534,Z2347,Z2347⟩,⟨Z3433,(R Z7083 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z658 79),Z5254,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,Z6098,Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z6727,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3670,(R (R Z7206 u82 82) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4272 u32 32) u96 96),Z7424,(R u1 Z39 1)⟩,⟨Z889,(R (R Z5460 u32 32) u96 96),Z889,Z889⟩,⟨(R Z1919 u102 102),(R Z6244 u83 83),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2994,(R Z6878 u116 116),Z2994,Z2994⟩⟩,⟨⟨Z261,(R (R Z4816 u90 90) u100 100),Z7604,Z261⟩,⟨Z1087,(R (R Z5734 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u108 Z2173 108),Z6404,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u118 Z3212 118),Z6982,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z471,(R (R Z5077 u32 32) u96 96),Z471,Z471⟩,⟨Z1366,Z6007,Z1366,Z1366⟩,⟨Z2367,Z6567,Z2367,Z2367⟩,⟨Z3488,Z7109,Z3488,Z3488⟩⟩,⟨⟨Z697,Z5297,Z697,Z697⟩,⟨(R (R Z1547 u90 90) u96 96),Z6122,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6747,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3713,(R (R Z7235 u82 82) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4528 u32 32) u96 96),(R Z7489 u88 88),(R u1 Z91 1)⟩,⟨Z975,(R (R (R Z5535 u32 32) u90 90) u96 96),Z975,Z975⟩,⟨(R u104 Z2010 104),(R (R Z6282 u83 83) u116 116),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3037 63),(R Z6902 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z298 u102 102),Z4890,Z7663,(R Z298 u102 102)⟩,⟨(R (R (R Z1180 u83 83) u88 88) u119 119),(R Z5779 u100 100),(R (R (R Z1180 u83 83) u88 88) u119 119),(R (R (R Z1180 u83 83) u88 88) u119 119)⟩,⟨(R u108 Z2219 108),Z6446,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3258 127),Z7023,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z512,(R Z5152 u100 100),Z512,Z512⟩,⟨Z1409,(R Z6036 u82 82),Z1409,Z1409⟩,⟨Z2401,(R Z6618 u116 116),Z2401,Z2401⟩,⟨Z3546,(R Z7142 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z717,(R Z5335 u90 90),Z717,Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6154,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u56 56),(R Z6767 u83 83),(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3765,(R (R Z7262 u82 82) u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z161,(R Z4738 u76 76),(R Z7514 u88 88),Z161⟩,⟨(R (R (R (R Z1018 u82 82) u83 83) u88 88) u116 116),(R Z5567 u90 90),(R (R (R (R Z1018 u82 82) u83 83) u88 88) u116 116),(R (R (R (R Z1018 u82 82) u83 83) u88 88) u116 116)⟩,⟨Z2113,Z6320,Z2113,Z2113⟩,⟨(R Z3095 u44 44),(R Z6926 u83 83),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z353,(R Z4939 u76 76),(R Z7731 u116 116),Z353⟩,⟨Z1260,Z5856,Z1260,Z1260⟩,⟨Z2295,Z6492,Z2295,Z2295⟩,⟨Z3328,(R (R Z7050 u82 82) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z587 u44 44),Z5207,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1471,Z6066,Z1471,Z1471⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6692 u116 116),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3620,(R (R Z7182 u82 82) u83 83),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5372 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1773,(R Z6182 u82 82),Z1773,Z1773⟩,⟨(R u120 (R u118 Z2794 118) 120),(R Z6797 u88 88),(R u120 (R u118 Z2794 118) 120),(R u120 (R u118 Z2794 118) 120)⟩,⟨Z3849,(R (R Z7319 u83 83) u88 88),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4006 u32 32) u96 96),(R (R Z7396 u83 83) u116 116),(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z5414,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1834,(R Z6218 u82 82),Z1834,Z1834⟩,⟨Z2961,Z6842,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z227 65),Z4782,(R (R Z7561 u88 88) u116 116),(R u65 Z227 65)⟩,⟨Z1070,Z5683,Z1070,Z1070⟩,⟨Z2155,(R Z6372 u88 88),Z2155,Z2155⟩,⟨(R u127 Z3166 127),Z6960,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5050 u76 76),(R Z7812 u116 116),(R u1 Z426 1)⟩,⟨Z1301,(R Z5975 u88 88),Z1301,Z1301⟩,⟨Z2352,Z6539,Z2352,Z2352⟩,⟨Z3439,(R Z7087 u88 88),Z3439,Z3439⟩⟩,⟨⟨Z671,(R (R Z5262 u32 32) u96 96),Z671,Z671⟩,⟨Z1508,(R Z6103 u82 82),Z1508,Z1508⟩,⟨(R u113 Z2536 113),(R Z6732 u83 83),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3682,(R (R Z7214 u82 82) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4380 u32 32) u90 90) u96 96),Z7434,(R u1 Z43 1)⟩,⟨Z927,(R Z5472 u100 100),Z927,Z927⟩,⟨(R u38 Z1929 38),(R Z6252 u83 83),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3005,Z6886,Z3005,Z3005⟩⟩,⟨⟨Z268,Z4834,Z7629,Z268⟩,⟨Z1110,(R (R Z5742 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u108 Z2177 108),Z6411,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u118 Z3223 118),Z6988,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z478,(R (R (R Z5104 u32 32) u90 90) u96 96),Z478,Z478⟩,⟨(R Z1389 u83 83),Z6016,(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨Z2380,Z6578,Z2380,Z2380⟩,⟨Z3495,Z7118,Z3495,Z3495⟩⟩,⟨⟨Z705,Z5312,Z705,Z705⟩,⟨(R Z1551 u90 90),Z6130,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2596 49),(R Z6751 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3724,(R Z7240 u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4536 u32 32) u96 96),(R (R Z7498 u88 88) u116 116),(R u1 Z104 1)⟩,⟨Z980,(R (R (R Z5540 u32 32) u90 90) u96 96),Z980,Z980⟩,⟨(R u120 (R u104 Z2066 104) 120),(R Z6291 u83 83),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u127 Z3051 127),(R Z6906 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4905 u76 76),Z7688,(R u15 Z309 15)⟩,⟨Z1194,Z5818,Z1194,Z1194⟩,⟨Z2229,Z6454,Z2229,Z2229⟩,⟨(R u63 Z3265 63),Z7033,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z519 15),Z5177,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1429,Z6043,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6627,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3555,(R Z7149 u116 116),Z3555,Z3555⟩⟩,⟨⟨Z721,Z5345,Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6159 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6778 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3774,(R (R Z7269 u82 82) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z173,(R Z4749 u76 76),(R Z7522 u88 88),Z173⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5580 u90 90),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2122,Z6336,Z2122,Z2122⟩,⟨Z3101,Z6934,Z3101,Z3101⟩⟩,⟨⟨(R Z378 u40 40),(R Z4945 u76 76),Z7740,(R Z378 u40 40)⟩,⟨(R Z1283 u90 90),Z5938,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2319,Z6499,Z2319,Z2319⟩,⟨Z3359,(R Z7057 u83 83),Z3359,Z3359⟩⟩,⟨⟨(R Z591 u44 44),(R Z5222 u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1481,Z6071,Z1481,Z1481⟩,⟨(R u49 Z2514 49),(R Z6706 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3639,(R Z7189 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z749 79),(R Z5380 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1785,(R Z6188 u82 82),Z1785,Z1785⟩,⟨(R u63 Z2826 63),Z6814,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3861,(R Z7333 u83 83),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4146 u32 32) u96 96),(R Z7402 u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1873 38),(R (R Z6223 u82 82) u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2981,Z6848,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z238 65),(R Z4789 u100 100),Z7577,(R u65 Z238 65)⟩,⟨Z1075,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1075,Z1075⟩,⟨(R u108 Z2163 108),(R Z6387 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3198 u54 54),Z6971,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u65 Z441 65),Z5061,(R Z7841 u116 116),(R u65 Z441 65)⟩,⟨Z1305,Z5983,Z1305,Z1305⟩,⟨Z2358,Z6548,Z2358,Z2358⟩,⟨Z3454,(R Z7094 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z683,(R Z5269 u100 100),Z683,Z683⟩,⟨Z1518,(R Z6108 u83 83),Z1518,Z1518⟩,⟨Z2541,Z6736,Z2541,Z2541⟩,⟨Z3697,(R Z7218 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4472 u32 32) u96 96),(R Z7441 u116 116),(R u65 Z63 65)⟩,⟨Z939,(R (R Z5511 u90 90) u100 100),Z939,Z939⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),(R Z6259 u83 83),(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,⟨(R Z3014 u90 90),Z6891,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z284,(R (R (R Z4849 u32 32) u96 96) u100 100),Z7643,Z284⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5761 u100 100),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2181,Z6426,Z2181,Z2181⟩,⟨(R u63 Z3235 63),Z6993,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z485,(R Z5114 u90 90),Z485,Z485⟩,⟨Z1394,Z6026,Z1394,Z1394⟩,⟨Z2390,(R Z6591 u116 116),Z2390,Z2390⟩,⟨Z3501,(R Z7125 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z709,Z5326,Z709,Z709⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6135,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6755 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3741,(R Z7248 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4550 u32 32) u96 96),(R Z7503 u88 88),(R u65 Z127 65)⟩,⟨Z984,(R (R Z5545 u90 90) u100 100),Z984,Z984⟩,⟨Z2084,Z6298,Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R Z6911 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4920 u76 76),(R Z7694 u116 116),(R u79 Z334 79)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5827,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u108 Z2274 108),Z6464,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3318,(R Z7040 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z555 79),Z5195,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6050,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6662 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3578,(R Z7167 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5352 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1736,(R (R Z6170 u82 82) u83 83),Z1736,Z1736⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6784,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3799,(R (R Z7287 u82 82) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4755,(R (R Z7528 u88 88) u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨Z1032,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1032,Z1032⟩,⟨Z2133,Z6348,Z2133,Z2133⟩,⟨Z3124,Z6940,Z3124,Z3124⟩⟩,⟨⟨(R u104 Z386 104),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R Z7756 u116 116),(R u104 Z386 104)⟩,⟨Z1289,Z5956,Z1289,Z1289⟩,⟨Z2331,Z6511,Z2331,Z2331⟩,⟨Z3392,(R Z7064 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z634 15),(R Z5228 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1491,Z6080,Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R Z6714 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3647,(R Z7193 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z753 79),Z5392,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1789,(R Z6194 u82 82),Z1789,Z1789⟩,⟨(R u49 Z2920 49),Z6821,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3873,(R Z7352 u83 83),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R Z7361 u83 83),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z5399,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1813 u100 100),(R Z6200 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2946 113),Z6829,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4768,(R Z7538 u88 88),(R u1 Z201 1)⟩,⟨Z1045,(R (R Z5607 u32 32) u96 96),Z1045,Z1045⟩,⟨Z2142,(R Z6359 u88 88),Z2142,Z2142⟩,⟨(R u127 Z3152 127),(R Z6949 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5004 u32 32) u76 76) u96 96),Z7772,(R Z400 u88 88)⟩,⟨Z1294,(R Z5962 u82 82),Z1294,Z1294⟩,⟨Z2343,Z6530,Z2343,Z2343⟩,⟨Z3418,Z7074,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z648 79),Z5243,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,(R Z6090 u116 116),Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z6721,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3661,(R (R Z7203 u82 82) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4269 u32 32) u96 96),Z7412,(R u1 Z36 1)⟩,⟨Z886,Z5447,Z886,Z886⟩,⟨Z1897,(R Z6236 u83 83),Z1897,Z1897⟩,⟨Z2990,Z6870,Z2990,Z2990⟩⟩,⟨⟨Z255,Z4798,Z7593,Z255⟩,⟨Z1081,(R (R Z5725 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2168,(R Z6399 u88 88),Z2168,Z2168⟩,⟨(R u118 Z3208 118),Z6978,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u65 Z452 65),Z5069,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,Z5999,Z1343,Z1343⟩,⟨Z2364,(R Z6559 u116 116),Z2364,Z2364⟩,⟨Z3462,Z7106,Z3462,Z3462⟩⟩,⟨⟨Z694,Z5288,Z694,Z694⟩,⟨Z1534,Z6118,Z1534,Z1534⟩,⟨(R u49 Z2550 49),Z6742,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3706,(R Z7228 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4522 u32 32) u96 96),(R Z7458 u116 116),(R Z87 u82 82)⟩,⟨Z972,(R Z5525 u90 90),Z972,Z972⟩,⟨(R Z2002 u40 40),(R Z6278 u83 83),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3023 63),(R Z6898 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4858 u32 32) u96 96),Z7656,(R Z295 u102 102)⟩,⟨Z1141,(R Z5772 u100 100),Z1141,Z1141⟩,⟨(R Z2214 u44 44),(R Z6438 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3253 127),Z7010,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5144 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1403,Z6032,Z1403,Z1403⟩,⟨(R Z2398 u102 102),Z6614,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3521,(R Z7134 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z714,(R Z5332 u90 90),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6146,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2669 u56 56),(R Z6763 u82 82),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3761,(R Z7257 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z158,(R Z4734 u76 76),(R Z7511 u88 88),Z158⟩,⟨Z989,(R Z5561 u90 90),Z989,Z989⟩,⟨Z2109,Z6312,Z2109,Z2109⟩,⟨Z3084,(R Z6921 u83 83),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4927 u76 76) u100 100),(R Z7720 u116 116),(R u79 Z344 79)⟩,⟨Z1248,Z5843,Z1248,Z1248⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6482 u116 116),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3324,(R Z7045 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z577,Z5201,Z577,Z577⟩,⟨Z1456,Z6062,Z1456,Z1456⟩,⟨(R Z2478 u40 40),Z6672,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3595,(R (R Z7177 u82 82) u83 83),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5367 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1763 u102 102),(R (R Z6178 u82 82) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u118 Z2783 118) 120),(R Z6794 u88 88),(R u120 (R u118 Z2783 118) 120),(R u120 (R u118 Z2783 118) 120)⟩,⟨Z3842,(R (R Z7311 u83 83) u88 88),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R Z7384 u83 83),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),Z5407,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1821,(R Z6210 u82 82),Z1821,Z1821⟩,⟨(R u113 Z2955 113),Z6835,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4773 u32 32) u96 96),(R Z7545 u88 88),(R u65 Z221 65)⟩,⟨Z1057,(R (R Z5662 u32 32) u96 96),Z1057,Z1057⟩,⟨Z2146,(R Z6366 u88 88),Z2146,Z2146⟩,⟨(R u127 Z3163 127),(R Z6955 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5010 u32 32) u76 76) u96 96),Z7804,(R u1 Z415 1)⟩,⟨Z1298,(R Z5968 u83 83),Z1298,Z1298⟩,⟨Z2348,Z6535,Z2348,Z2348⟩,⟨Z3434,(R Z7084 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1505,Z6099,Z1505,Z1505⟩,⟨(R u113 Z2533 113),(R Z6728 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3672,(R (R Z7209 u82 82) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4326 u32 32) u96 96),Z7426,(R u1 Z40 1)⟩,⟨Z922,(R (R Z5462 u32 32) u96 96),Z922,Z922⟩,⟨(R Z1920 u102 102),(R Z6246 u83 83),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2997,Z6880,Z2997,Z2997⟩⟩,⟨⟨(R u38 Z262 38),(R Z4819 u90 90),Z7606,(R u38 Z262 38)⟩,⟨Z1088,(R (R Z5736 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u108 Z2174 108),Z6406,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u118 Z3220 118),Z6983,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z472,(R Z5078 u100 100),Z472,Z472⟩,⟨Z1370,Z6008,Z1370,Z1370⟩,⟨(R u38 Z2368 38),Z6568,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3489,Z7110,Z3489,Z3489⟩⟩,⟨⟨Z702,Z5299,Z702,Z702⟩,⟨(R (R Z1548 u90 90) u96 96),Z6124,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2575 113),(R (R Z6748 u82 82) u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3716,(R Z7237 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4530 u32 32) u96 96),(R Z7490 u88 88),(R u1 Z92 1)⟩,⟨Z976,(R (R (R Z5536 u32 32) u90 90) u96 96),Z976,Z976⟩,⟨(R Z2029 u119 119),(R (R Z6283 u83 83) u116 116),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u127 Z3045 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z299 u102 102),Z4899,Z7674,(R Z299 u102 102)⟩,⟨Z1183,(R Z5782 u100 100),Z1183,Z1183⟩,⟨(R u108 Z2223 108),Z6448,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3259 127),(R Z7024 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z5153 u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1410,(R Z6039 u83 83),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6619 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3547,Z7144,Z3547,Z3547⟩⟩,⟨⟨Z718,(R Z5336 u90 90),Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6155,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u56 56),(R Z6768 u83 83),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3767,(R Z7264 u82 82),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z162,(R Z4739 u76 76),(R Z7518 u88 88),Z162⟩,⟨(R (R (R (R Z1019 u82 82) u83 83) u88 88) u116 116),(R Z5573 u90 90),(R (R (R (R Z1019 u82 82) u83 83) u88 88) u116 116),(R (R (R (R Z1019 u82 82) u83 83) u88 88) u116 116)⟩,⟨Z2115,Z6326,Z2115,Z2115⟩,⟨(R Z3096 u44 44),(R (R Z6929 u83 83) u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z365,(R (R (R Z4941 u32 32) u76 76) u96 96),Z7733,Z365⟩,⟨Z1273,Z5879,Z1273,Z1273⟩,⟨Z2300,Z6494,Z2300,Z2300⟩,⟨Z3351,(R Z7052 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5211 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1478,Z6067,Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z6698,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3632,(R (R Z7184 u82 82) u83 83),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z746 79),(R Z5374 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1774,(R Z6184 u82 82),Z1774,Z1774⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z6802 u88 88),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,⟨Z3854,(R Z7320 u83 83),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4008 u32 32) u96 96),(R Z7399 u88 88),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5417,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6219 u82 82),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2965,Z6844,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),Z4783,(R Z7563 u88 88),(R u65 Z232 65)⟩,⟨Z1071,Z5688,Z1071,Z1071⟩,⟨Z2156,(R Z6378 u88 88),Z2156,Z2156⟩,⟨Z3175,Z6965,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z434 65),(R Z5053 u76 76),(R Z7816 u116 116),(R u65 Z434 65)⟩,⟨Z1302,(R Z5976 u88 88),Z1302,Z1302⟩,⟨(R u38 Z2353 38),Z6540,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3445,(R Z7089 u88 88),Z3445,Z3445⟩⟩,⟨⟨Z676,(R (R Z5264 u32 32) u96 96),Z676,Z676⟩,⟨Z1509,(R Z6104 u82 82),Z1509,Z1509⟩,⟨(R u113 Z2537 113),Z6733,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3683,(R Z7215 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4406 u90 90),Z7435,(R u1 Z44 1)⟩,⟨Z934,Z5489,Z934,Z934⟩,⟨(R u38 Z1931 38),(R Z6254 u83 83),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3008,(R Z6887 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z275,Z4837,(R Z7631 u116 116),Z275⟩,⟨(R u118 Z1111 118),(R (R Z5743 u32 32) u96 96),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u108 Z2178 108),Z6412,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3226 u128 128),(R Z6989 u116 116),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z482,(R (R Z5105 u90 90) u100 100),Z482,Z482⟩,⟨Z1390,(R Z6018 u116 116),Z1390,Z1390⟩,⟨Z2381,Z6579,Z2381,Z2381⟩,⟨Z3496,Z7119,Z3496,Z3496⟩⟩,⟨⟨Z706,(R Z5313 u90 90),Z706,Z706⟩,⟨(R (R Z1552 u90 90) u96 96),Z6131,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),(R Z6752 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3733,(R Z7244 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4538 u32 32) u96 96),(R Z7500 u88 88),(R u65 Z115 65)⟩,⟨Z981,(R (R (R Z5541 u32 32) u90 90) u96 96),Z981,Z981⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6292 u83 83),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u127 Z3056 127),(R Z6907 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4910 u32 32) u76 76) u96 96),Z7689,(R u15 Z320 15)⟩,⟨(R Z1203 u32 32),Z5819,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2241,Z6455,Z2241,Z2241⟩,⟨(R u63 Z3267 63),(R Z7035 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z531 15),Z5186,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6046 u88 88),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6628,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3557,Z7151,Z3557,Z3557⟩⟩,⟨⟨Z722,Z5346,Z722,Z722⟩,⟨Z1712,(R Z6160 u116 116),Z1712,Z1712⟩,⟨(R Z2724 u54 54),(R Z6779 u88 88),(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3793,(R Z7271 u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z179,(R Z4750 u76 76),(R Z7523 u88 88),Z179⟩,⟨Z1023,(R Z5583 u90 90),Z1023,Z1023⟩,⟨Z2125,(R Z6338 u116 116),Z2125,Z2125⟩,⟨(R u108 Z3107 108),Z6935,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4946 u76 76),Z7744,(R Z379 u40 40)⟩,⟨(R Z1285 u90 90),(R Z5943 u116 116),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2326,Z6503,Z2326,Z2326⟩,⟨Z3373,(R Z7058 u83 83),Z3373,Z3373⟩⟩,⟨⟨Z618,(R Z5223 u90 90),Z618,Z618⟩,⟨Z1482,Z6072,Z1482,Z1482⟩,⟨(R u49 Z2515 49),(R Z6707 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3641,(R Z7190 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z750 79),(R Z5381 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1786,(R Z6190 u82 82),Z1786,Z1786⟩,⟨Z2912,Z6817,Z2912,Z2912⟩,⟨Z3863,(R (R Z7340 u83 83) u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4148 u32 32) u96 96),(R Z7407 u88 88),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5424 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1874 38),(R (R Z6224 u82 82) u116 116),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2984,Z6852,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z239 65),Z4791,Z7578,(R u65 Z239 65)⟩,⟨Z1076,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1076,Z1076⟩,⟨(R u108 Z2164 108),(R Z6388 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3200,Z6972,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5062 u32 32) u96 96),(R Z7850 u116 116),(R u65 Z446 65)⟩,⟨Z1306,Z5990,Z1306,Z1306⟩,⟨(R u38 Z2359 38),Z6554,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3455,Z7096,Z3455,Z3455⟩⟩,⟨⟨Z688,(R Z5271 u100 100),Z688,Z688⟩,⟨Z1519,Z6110,Z1519,Z1519⟩,⟨(R u49 Z2543 49),Z6737,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3699,(R Z7219 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4513 u32 32) u96 96) u100 100),Z7443,(R u65 Z65 65)⟩,⟨Z940,(R Z5514 u90 90),Z940,Z940⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),(R Z6260 u83 83),(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,⟨(R Z3015 u90 90),Z6892,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z285,(R (R Z4852 u32 32) u96 96),Z7644,Z285⟩,⟨Z1129,(R Z5764 u100 100),Z1129,Z1129⟩,⟨Z2182,Z6428,Z2182,Z2182⟩,⟨(R u63 Z3237 63),Z6997,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z492,(R (R Z5116 u32 32) u96 96),Z492,Z492⟩,⟨Z1396,Z6027,Z1396,Z1396⟩,⟨Z2393,(R Z6592 u116 116),Z2393,Z2393⟩,⟨Z3505,Z7127,Z3505,Z3505⟩⟩,⟨⟨Z710,(R Z5327 u90 90),Z710,Z710⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6136,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6756 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3756,(R Z7249 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4552 u32 32) u96 96),(R Z7504 u88 88),(R u65 Z129 65)⟩,⟨Z985,(R (R Z5546 u90 90) u100 100),Z985,Z985⟩,⟨Z2104,Z6302,Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R Z6913 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4921 u76 76),Z7696,(R u79 Z335 79)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5828,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u108 Z2280 108),Z6470,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3319,(R Z7041 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z556 79),Z5196,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6052,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2454,(R Z6663 u116 116),Z2454,Z2454⟩,⟨Z3579,Z7169,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z730 15),Z5356,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z6172 u82 82) u83 83),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),Z6789,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3800,(R Z7289 u82 82),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4757 u32 32) u96 96),(R Z7530 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1037,(R (R Z5601 u32 32) u96 96),Z1037,Z1037⟩,⟨Z2134,(R Z6350 u88 88),Z2134,Z2134⟩,⟨(R u63 Z3127 63),(R Z6943 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z390,(R (R (R Z4969 u76 76) u90 90) u100 100),Z7758,Z390⟩,⟨Z1290,Z5957,Z1290,Z1290⟩,⟨Z2338,Z6512,Z2338,Z2338⟩,⟨Z3395,(R Z7067 u83 83),Z3395,Z3395⟩⟩,⟨⟨Z643,(R Z5231 u90 90),Z643,Z643⟩,⟨Z1492,Z6085,Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6716,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3649,(R Z7196 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z754 79),Z5393,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,(R Z6195 u82 82),Z1791,Z1791⟩,⟨(R u49 Z2921 49),Z6823,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3874,(R Z7354 u83 83),Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29342 ok29342)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s37795 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9445859000902036996286) (lf 6272640659568023879692) (lf 90117)) (node (lf 270359) (lf 1116982328255512604) (lf 1062947375842918450) (lf 270359)) (node (lf 516143) (lf 6420223628153316507676) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 936853735249412108) (lf 1827023) (lf 1827023))) (node (node (lf 92919001391241) (lf 3424553) (lf 1098959680723877908) (lf 92919001391241)) (node (lf 127005875314855) (lf 954870335869190202) (lf 1098987168515031110) (lf 127005875314855)) (node (lf 99740291233316286277107722) (lf 7084369471799921393704) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 1004423674591936554) (lf 1925227) (lf 1925227))) (node (node (lf 114908697043081) (lf 3473751) (lf 90166933356580) (lf 114908697043081)) (node (lf 61026049777679) (lf 6198790635077291409424) (lf 61026049777679) (lf 61026049777679)) (node (lf 663629) (lf 9150512897748741242926) (lf 663629) (lf 663629)) (node (lf 1990771) (lf 1004418179181199434) (lf 1990771) (lf 1990771))) (node (node (lf 13745439023113) (lf 878297594512916496) (lf 7674755355251759988778) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 6198808653873847435288) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134423) (lf 1080977167783411788) (lf 14430134423) (lf 14430134423)) (node (lf 2105593) (lf 801715503818473480) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597587) (lf 17249018049) (lf 936825693676109836) (lf 1597587)) (node (lf 1237135) (lf 981891932425502760) (lf 1062960569982206012) (lf 1237135)) (node (lf 1630403) (lf 7822203199355556839452) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 891817739512496148) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3359031) (lf 7748524305053594992660) (lf 11476770955)) (node (lf 57727649128485) (lf 963875879145463872) (lf 8707854110164899299410) (lf 57727649128485)) (node (lf 59929625469003) (lf 8043645199630836695080) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 14966128688) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 3195235) (lf 765703200681836582) (lf 10134659219)) (node (lf 3288719377) (lf 6715371526736136437776) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 8043645207327418089526) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 129757338239080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319065) (lf 1080953530431176720) (lf 108856349261872) (lf 1319065)) (node (lf 16711688375) (lf 9150341748868272947224) (lf 16711688375) (lf 16711688375)) (node (lf 51133398278219) (lf 8855401038958056620110) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 909801896486076424) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 990868890010025996) (lf 10000375941)) (node (lf 10805813393) (lf 954858784151683107) (lf 108858631045188) (lf 10805813393)) (node (lf 118211393151111) (lf 7822284264148849655836) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047258149) (lf 891817740586237988) (lf 7047258149) (lf 7047258149))) (node (node (lf 702640716170477700) (lf 3506497) (lf 747687705076613156) (lf 702640716170477700)) (node (lf 129205167022219) (lf 119859854393420) (lf 129205167022219) (lf 129205167022219)) (node (lf 1695823) (lf 9150566937645734903848) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 115461539381308) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981044251920580612) (lf 3252619) (lf 891803992664358950) (lf 10182981044251920580612)) (node (lf 62125695639569) (lf 9150368766067990708240) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929206032956583854226) (lf 1116994970222952506) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114389) (lf 666607514862911496) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698111123) (lf 878307490654584856) (lf 990900775847247920) (lf 14698111123)) (node (lf 33539064487979) (lf 837753098675372056) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 105012487651336) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 7674737322161552801800) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 738671705970737172) (lf 13355901063)) (node (lf 6778331173) (lf 927848737836482614) (lf 1098993765584617540) (lf 6778331173)) (node (lf 7047094281) (lf 8855392004271011168284) (lf 7047094281) (lf 7047094281)) (node (lf 6912794663) (lf 1004411579695415334) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892706443) (lf 3457357) (lf 945846087204601892) (lf 13892706443)) (node (lf 4094042149) (lf 1117009268907638868) (lf 4094042149) (lf 4094042149)) (node (lf 8781650092566125297862) (lf 7600923345159537033262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 14966128708) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910023) (lf 3408255) (lf 93463052255274) (lf 1677910023)) (node (lf 133603213598867) (lf 9150449830861283524624) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832804051) (lf 9150512907644345892928) (lf 14832804051) (lf 14832804051)) (node (lf 16712130743) (lf 8707601867903835865096) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663780156267462668) (lf 878297595318222876) (lf 1062964968028782640) (lf 85837127663780156267462668)) (node (lf 9224227823600260169882) (lf 1116976278525280280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369885) (lf 122604674154504) (lf 8389369885) (lf 8389369885)) (node (lf 1007727) (lf 9003074032256896827400) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1106053) (lf 1056893) (lf 8707610877302113878028) (lf 1106053)) (node (lf 188431) (lf 783718705078321192) (lf 115454224400444) (lf 188431)) (node (lf 1564847) (lf 756690504405811228) (lf 1564847) (lf 1564847)) (node (lf 193522637176864) (lf 1098983321835044876) (lf 193522637176864) (lf 193522637176864))) (node (node (lf 756688309476966532) (lf 3408175) (lf 936830091722719252) (lf 756688309476966532)) (node (lf 8486322024707362447522) (lf 1080966176089964602) (lf 8707800062571324244042) (lf 8486322024707362447522)) (node (lf 1053962173398212802) (lf 8855256902879259574312) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255266891) (lf 1062972119015325738) (lf 8255266891) (lf 8255266891))) (node (node (lf 7674566190327676371080) (lf 3473755) (lf 8707755005684329529380) (lf 7674566190327676371080)) (node (lf 91277957943849737030778894) (lf 684626313297985552) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 925777) (lf 9298113871936450363438) (lf 925777) (lf 925777)) (node (lf 7986896979) (lf 1099000918181838922) (lf 7986896979) (lf 7986896979))) (node (node (lf 1261025489527668744) (lf 837759150552727568) (lf 8707854088174666743850) (lf 1261025489527668744)) (node (lf 12282388631) (lf 702645109854011416) (lf 12282388631) (lf 12282388631)) (node (lf 9076798001593970114710) (lf 1080980466318344268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 936823494652854280) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 801717706465624076) (lf 1409359877)) (node (lf 1318945) (lf 1134999476013858856) (lf 1062963868517138492) (lf 1318945)) (node (lf 6778626117) (lf 7084369465202851627036) (lf 6778626117) (lf 6778626117)) (node (lf 1892515) (lf 1004418175557320724) (lf 1892515) (lf 1892515))) (node (node (lf 11476885643) (lf 3522871) (lf 8117504222524730900500) (lf 11476885643)) (node (lf 10920940892388331913224) (lf 1080969471201902627) (lf 9003074078436385194076) (lf 10920940892388331913224)) (node (lf 59928820162629) (lf 954855485617045544) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501005) (lf 105015306387506) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 3211625) (lf 936839987327270950) (lf 12013723795)) (node (lf 62125695688745) (lf 7600815242275805528080) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410953392339) (lf 1080963973643862070) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 5460866824533992112136) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946378251) (lf 1135014318145765392) (lf 6979813424) (lf 1946378251)) (node (lf 1581225) (lf 7600842268271616311320) (lf 1581225) (lf 1581225)) (node (lf 12765696388745191309338) (lf 9150566961834990714964) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9298289549712696230074) (lf 74773770502152) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1105927) (lf 3293461) (lf 7674755338759085572108) (lf 1105927)) (node (lf 12953329809) (lf 981880387217866798) (lf 945866977925742660) (lf 12953329809)) (node (lf 1035941177349128326) (lf 9150449837458353291292) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852564549) (lf 945860936114782244) (lf 7852564549) (lf 7852564549))) (node (node (lf 85771370446980) (lf 3260741) (lf 765702101170208804) (lf 85771370446980)) (node (lf 1053944578863022218) (lf 138551552344140) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028197556295) (lf 9298275998224501112872) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 14966128700) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108525670547) (lf 3449251) (lf 9003001991155533185062) (lf 117108525670547)) (node (lf 32439284424723) (lf 7600878292670588829712) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045651) (lf 9298113878533520130106) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443547861) (lf 7748299118475156291592) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618171440365453450) (lf 954870333587488792) (lf 945866977925742640) (lf 8043618171440365453450)) (node (lf 67624059232299) (lf 7600923333064909127704) (lf 67624059232299) (lf 67624059232299)) (node (lf 8389369947) (lf 105012487749640) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719069) (lf 8117477194329896861704) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1677795335) (lf 3490079) (lf 765693303735009300) (lf 1677795335)) (node (lf 1026913085091496068) (lf 1080963977066709046) (lf 129749620686916) (lf 1026913085091496068)) (node (lf 1477237857751433224) (lf 9298239962830412316700) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16577781927) (lf 1062954526560845862) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842263877932630150) (lf 3440975) (lf 90164517371940) (lf 7600842263877932630150)) (node (lf 7315365937) (lf 1080981571400237142) (lf 7315365937) (lf 7315365937)) (node (lf 8781650092016033906830) (lf 9150449847353957941294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184976) (lf 134155384815684) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5838921751) (lf 95668450910254) (lf 93465468174378) (lf 5838921751)) (node (lf 2007219) (lf 963849490866470928) (lf 2007219) (lf 2007219)) (node (lf 121510330785941) (lf 9298113881832055013440) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 747672311913824264) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230797) (lf 878304192388087836) (lf 1098999263142838320) (lf 121506572230797)) (node (lf 4094124061) (lf 8855364980474223640600) (lf 4094124061) (lf 4094124061)) (node (lf 68725718491165) (lf 860268902083624972) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 8117234002149041668108) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1597573) (lf 8658034753) (lf 7305676342096147333132) (lf 1597573)) (node (lf 1319063) (lf 878304193193394216) (lf 134148203774012) (lf 1319063)) (node (lf 96718788228421268288176160) (lf 8043537106642709839900) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 942181) (lf 105013292957716) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3211569) (lf 891794094777991188) (lf 1006739467)) (node (lf 1384489) (lf 1135009371618508858) (lf 9003002010946742485066) (lf 1384489)) (node (lf 8634058124478159274122) (lf 7822257249148155150376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 12818284592) (lf 15906726091) (lf 15906726091))) (node (node (lf 936836693155217544) (lf 3375457) (lf 8707800041680603316260) (lf 936836693155217544)) (node (lf 131403384938639) (lf 9297843639466133225488) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595473) (lf 9298239972726016966702) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846332147) (lf 990907379560972370) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893321) (lf 864770297789153296) (lf 9003074050948594499626) (lf 10268893321)) (node (lf 100617327796375) (lf 9150287705672744402968) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711852185) (lf 1080983764853276748) (lf 16711852185) (lf 16711852185)) (node (lf 8255266907) (lf 1098953083654111240) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 936825693676208140) (lf 2483134469)) (node (lf 270365) (lf 837765199141748782) (lf 1062970465587003452) (lf 270365)) (node (lf 97926681115943859833552900) (lf 837755297698627612) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1004393987374891044) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3506491) (lf 990873288862040084) (lf 1155085)) (node (lf 11342749833) (lf 1116998271643877440) (lf 11342749833) (lf 11342749833)) (node (lf 59929625468997) (lf 1134999473396219944) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399416036) (lf 945860937054306354) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161436819) (lf 3457393) (lf 936839987327369254) (lf 14161436819)) (node (lf 4362477609) (lf 6715398548333900709904) (lf 4362477609) (lf 4362477609)) (node (lf 120410819158163) (lf 9298239977124063477814) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936101522781798484) (lf 630578718649188360) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3959644171) (lf 756688304778575896) (lf 114354578554928) (lf 3959644171)) (node (lf 2039977) (lf 8855220865286147522584) (lf 2039977) (lf 2039977)) (node (lf 121510733439131) (lf 1004379691844468744) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 909801896486141960) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 9002920912068589207564) (lf 4765048839)) (node (lf 352291) (lf 1116988376039227438) (lf 945870276460675140) (lf 352291)) (node (lf 7047012421) (lf 981870486714155036) (lf 7047012421) (lf 7047012421)) (node (lf 15906676901) (lf 122606553202724) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301739535) (lf 3457353) (lf 765702103586127908) (lf 5301739535)) (node (lf 3288686605) (lf 981897981551394894) (lf 3288686605) (lf 3288686605)) (node (lf 12322920481182758518798) (lf 8855256906177794457646) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040943823) (lf 122608834625604) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295441557) (lf 3219847) (lf 891806189405732906) (lf 14295441557)) (node (lf 11289920815357025861650) (lf 9150422809263519252496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135158293) (lf 9298276008120105762874) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 6125057697579801018376) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477269) (lf 1080953530968047640) (lf 1098989367538040880) (lf 33537319477269)) (node (lf 94905178124558541550600218) (lf 8855301930079440338968) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 891817738707189768) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606975724) (lf 8117513223126915891208) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1677860873) (lf 3260709) (lf 8707628896098669903892) (lf 1677860873)) (node (lf 56628540153895) (lf 1135014320695902262) (lf 8707773038774536716358) (lf 56628540153895)) (node (lf 43435877294091) (lf 7084333443002902364200) (lf 43435877294091) (lf 43435877294091)) (node (lf 7047274537) (lf 105014769451050) (lf 7047274537) (lf 7047274537))) (node (node (lf 82209907429028706310520840) (lf 3227987) (lf 945846087204700196) (lf 82209907429028706310520840)) (node (lf 7315169293) (lf 1117012567442522202) (lf 7315169293) (lf 7315169293)) (node (lf 62127843434573) (lf 963865983540887598) (lf 62127843434573) (lf 62127843434573)) (node (lf 111225898279995991730552880) (lf 1004418178912763974) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429659287) (lf 878285499884830736) (lf 936842186350690346) (lf 14429659287)) (node (lf 1351829) (lf 1134986279256686608) (lf 1351829) (lf 1351829)) (node (lf 1098999269653364884) (lf 8855419045659984740416) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528440393833) (lf 765686708007419912) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121506572181645) (lf 107212853313564) (lf 97861098766386) (lf 121506572181645)) (node (lf 8389140541) (lf 9298113859841822457880) (lf 8389140541) (lf 8389140541)) (node (lf 139103053717661) (lf 105012756086796) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056439) (lf 738667307924226060) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1597575) (lf 17249050873) (lf 76969840869388) (lf 1597575)) (node (lf 1269911) (lf 107213658619944) (lf 1062958370958917692) (lf 1269911)) (node (lf 565315) (lf 6862972507520915324956) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 105013293056020) (lf 1892581) (lf 1892581))) (node (node (lf 5033517067) (lf 3195187) (lf 990873288056537108) (lf 5033517067)) (node (lf 26940786663433) (lf 927847087293972544) (lf 9002956978249003581520) (lf 26940786663433)) (node (lf 44535388921869) (lf 864783492532666408) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250155) (lf 122608834625584) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422724115) (lf 3490145) (lf 1098968476817358884) (lf 3422724115)) (node (lf 1071961176664227982) (lf 702640711807500304) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131955422773392) (lf 8855274924974350483510) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880243) (lf 1098993770618060882) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876937) (lf 927848735286345744) (lf 990889780730806320) (lf 10268876937)) (node (lf 1499289) (lf 7084306412609045069848) (lf 1499289) (lf 1499289)) (node (lf 136353804877976) (lf 1135039055815114828) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980599019) (lf 801715507442368520) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 1062926485121630220) (lf 4630814725)) (node (lf 4362346513) (lf 95668450983982) (lf 909835981346619460) (lf 4362346513)) (node (lf 5302181895) (lf 9150422815860589019164) (lf 5302181895) (lf 5302181895)) (node (lf 1876069) (lf 860285396368900132) (lf 1876069) (lf 1876069))) (node (node (lf 5167521805) (lf 3375425) (lf 747687701318516772) (lf 5167521805)) (node (lf 3959775243) (lf 1135014321366990912) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114947140) (lf 8855392010868080934952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 138554573168868) (lf 1099000916571226162) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 46730922074131) (lf 3178869) (lf 945847186716393510) (lf 46730922074131)) (node (lf 7583834161) (lf 7600842263873569800208) (lf 7583834161) (lf 7583834161)) (node (lf 133605092909203) (lf 8855301948771138011194) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662549) (lf 8117197971152999383048) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537361547) (lf 878301993096364056) (lf 129749620391984) (lf 10537361547)) (node (lf 16711688345) (lf 819738700165857304) (lf 16711688345) (lf 16711688345)) (node (lf 9224371956933029675210) (lf 1004392885984198664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 74773770567688) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 8117513225325939146764) (lf 13355786375)) (node (lf 1400995) (lf 878304194132918326) (lf 1098992666072973380) (lf 1400995)) (node (lf 7047012361) (lf 8043708243428550230044) (lf 7047012361) (lf 7047012361)) (node (lf 7449944167) (lf 105014500917286) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956871) (lf 3293515) (lf 90164517273636) (lf 9731956871)) (node (lf 7315218469) (lf 1135020368882270286) (lf 7315218469) (lf 7315218469)) (node (lf 131405666967751) (lf 8855274920576303972398) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 120952453627967) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295408773) (lf 3506557) (lf 1062942977795948586) (lf 14295408773)) (node (lf 12550824083) (lf 7822284257551779889168) (lf 12550824083) (lf 12550824083)) (node (lf 64327135043605) (lf 1080969471202000960) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 738665110243147784) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569869) (lf 1135014318682636312) (lf 1062963868517138480) (lf 51131384569869)) (node (lf 855786745484361882) (lf 954846689524023320) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389369941) (lf 945860934235734024) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609204256988) (lf 8707854069482969071624) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 84122371432583) (lf 3211559) (lf 945837291111579668) (lf 84122371432583)) (node (lf 88859811084653856798556166) (lf 107214866579514) (lf 8117513257211776352326) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 8855220874082240544808) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642281) (lf 936853737262678058) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79724190736521) (lf 3424597) (lf 1098968476816998436) (lf 79724190736521)) (node (lf 26941189349415) (lf 1135039060579942512) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465169) (lf 1135002771931103278) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541484) (lf 1062958376529264710) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14429642887) (lf 756694357259911184) (lf 1098971775351947306) (lf 14429642887)) (node (lf 134152365310100) (lf 9298140877041540218896) (lf 134152365310100) (lf 134152365310100)) (node (lf 1540295949585891350) (lf 9298239982621621616704) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1693423836756623464) (lf 8117333079141820743688) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 990879889489084556) (lf 981870486713819164) (lf 1062947375842623538) (lf 990879889489084556)) (node (lf 1564735) (lf 9298140881439586730008) (lf 1564735) (lf 1564735)) (node (lf 138553297944732) (lf 891817738975625228) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023663) (lf 7453223273088327909388) (lf 2023663) (lf 2023663)))))) (node (node (node (node (node (lf 155653) (lf 2105473) (lf 747674507178983436) (lf 155653)) (node (lf 270351) (lf 1116999920441557020) (lf 108856349327420) (lf 270351)) (node (lf 1581247) (lf 6715371533333206204444) (lf 1581247) (lf 1581247)) (node (lf 8657805393) (lf 945860934504169484) (lf 8657805393) (lf 8657805393))) (node (node (lf 6198790635083801870468) (lf 3522857) (lf 81368424349716) (lf 6198790635083801870468)) (node (lf 100617059360903) (lf 963877535123947578) (lf 7748569370736682729546) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 819747496258879528) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449976939) (lf 105014769811498) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817677) (lf 3539287) (lf 1062939679261229092) (lf 114909770817677)) (node (lf 91276186993368266130636814) (lf 6420151563962208682000) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7583965261) (lf 9298086850338686091310) (lf 7583965261) (lf 7583965261)) (node (lf 8255348851) (lf 1004423676739420234) (lf 8255348851) (lf 8255348851))) (node (node (lf 18143619751945) (lf 819744752043212816) (lf 8707773023381373927466) (lf 18143619751945)) (node (lf 11437512784544503578646) (lf 6420169582758764707864) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577650887) (lf 1117005965339246668) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 74770817613832) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 17248952513) (lf 990868890009862156) (lf 7158066364012550996100)) (node (lf 1564815) (lf 1080956280485314600) (lf 1098989367538040892) (lf 1564815)) (node (lf 1663171) (lf 8855220867485170778140) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1004411578487455764) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3424567) (lf 7748542319452104507412) (lf 13624254603)) (node (lf 57727112224777) (lf 963877535526600768) (lf 9003002015344788996178) (lf 57727112224777)) (node (lf 51132458688525) (lf 8855301938875533361192) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389533805) (lf 129755190755376) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094675) (lf 3260771) (lf 8707628905994274553894) (lf 10403094675)) (node (lf 7583703087) (lf 6862945479326081286160) (lf 7583703087) (lf 7583703087)) (node (lf 50033618214931) (lf 8855301946572114755638) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 134153237332072) (lf 2007157) (lf 2007157))) (node (node (lf 1253513) (lf 1080971122617221136) (lf 114354578489392) (lf 1253513)) (node (lf 12282306713) (lf 9297915701458217795608) (lf 12282306713) (lf 12282306713)) (node (lf 67626072694859) (lf 9150666037728258162766) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 936823494652952584) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11074117765) (lf 3522833) (lf 76972793823244) (lf 11074117765)) (node (lf 12953329821) (lf 954858784151855150) (lf 1062958370958917700) (lf 12953329821)) (node (lf 127008023044231) (lf 7896071240443822080028) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 1004411579561197604) (lf 7852630117) (lf 7852630117))) (node (node (lf 702640716170477700) (lf 3522881) (lf 8707610890496253411364) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 131952334995532) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523139655) (lf 9298140890235679752232) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 120959097602108) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981046450943836164) (lf 3375481) (lf 8707773021182350671910) (lf 10182981046450943836164)) (node (lf 62126769446929) (lf 9297942718657935556624) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206034056095482002) (lf 1135009369000869946) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461525) (lf 666607515668217864) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12550627467) (lf 89620398833688) (lf 108858631045168) (lf 12550627467)) (node (lf 33539064487963) (lf 8855274908481676066840) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810525) (lf 122604673695752) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 891787499989942280) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 738671706776043540) (lf 13356032135)) (node (lf 10773348921001831055364) (lf 954870335600754742) (lf 120953259130948) (lf 10773348921001831055364)) (node (lf 1477237857751449668) (lf 9298113862040845713436) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 16040911047) (lf 1004413778718703654) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 3490125) (lf 990882084149395492) (lf 11745222791)) (node (lf 3288637453) (lf 1135023667417153620) (lf 3288637453) (lf 3288637453)) (node (lf 8191291231262545068174) (lf 7822284274044454305838) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695729) (lf 129755190755396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691192343) (lf 3441023) (lf 891806189405831210) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 9298023783451228373008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443416787) (lf 9298086860234290741312) (lf 16443416787) (lf 16443416787)) (node (lf 16577880279) (lf 747672308155727880) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736230924) (lf 819744752848519196) (lf 1098993765584617520) (lf 85837127663781805736230924)) (node (lf 4362575931) (lf 1134990677303197720) (lf 4362575931) (lf 4362575931)) (node (lf 68725718556749) (lf 1062972116733624328) (lf 68725718556749) (lf 68725718556749)) (node (lf 974959) (lf 666609713886167052) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1138821) (lf 8658067521) (lf 765688905688498188) (lf 1138821)) (node (lf 516119) (lf 878297596123529256) (lf 120952453627964) (lf 516119)) (node (lf 1581121) (lf 7600815248872875294748) (lf 1581121) (lf 1581121)) (node (lf 1585337443753263136) (lf 860277698713649172) (lf 1585337443753263136) (lf 1585337443753263136))) (node (node (lf 756688309946753158) (lf 3440943) (lf 945837291111677972) (lf 756688309946753158)) (node (lf 8486285992611741450374) (lf 1080971125435793466) (lf 8117513259410799607882) (lf 8486285992611741450374)) (node (lf 981897982089117834) (lf 9150404808059149271080) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181262891) (lf 1098983323848310826) (lf 7181262891) (lf 7181262891))) (node (node (lf 936828446616682632) (lf 3490139) (lf 8117477209723059650596) (lf 936828446616682632)) (node (lf 96218744414351) (lf 7895891089861657165840) (lf 96218744414351) (lf 96218744414351)) (node (lf 663569) (lf 8855419035764380090414) (lf 663569) (lf 663569)) (node (lf 8255332403) (lf 945870283775557712) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268893333) (lf 837748700024881168) (lf 9003001993354556440618) (lf 10268893333)) (node (lf 16577388723) (lf 7822122132363240767512) (lf 16577388723) (lf 16577388723)) (node (lf 16711868629) (lf 1117009263874179148) (lf 16711868629) (lf 16711868629)) (node (lf 8389615675) (lf 990866690986606600) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 76970377838604) (lf 2483101701)) (node (lf 2214830105) (lf 1135014319756378152) (lf 990907372917112892) (lf 2214830105)) (node (lf 5167947781) (lf 819740899189112860) (lf 5167947781) (lf 5167947781)) (node (lf 1990891) (lf 1004423673115541524) (lf 1990891) (lf 1990891))) (node (node (lf 13624369291) (lf 3359035) (lf 936830093333495828) (lf 13624369291)) (node (lf 11342766245) (lf 1080969474624847936) (lf 1099008059235991656) (lf 11342766245)) (node (lf 44535388872717) (lf 981877083783921704) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091627) (lf 122607492431922) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161207443) (lf 3285391) (lf 990883183661023270) (lf 14161207443)) (node (lf 35737416622097) (lf 8855193839290336739344) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605092925651) (lf 8855364996966898057270) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582389332) (lf 6051162634893771505672) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3959660571) (lf 734172511369134104) (lf 129749620326448) (lf 3959660571)) (node (lf 1581209) (lf 7822203197156533583896) (lf 1581209) (lf 1581209)) (node (lf 12765696388194831515674) (lf 9150666041026793046100) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072701) (lf 1062924286098374664) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3326229) (lf 7748542315054057996300) (lf 1006706695)) (node (lf 864779649611399312) (lf 981891932828155950) (lf 990902974870536260) (lf 864779649611399312)) (node (lf 1035945575395639430) (lf 9298023790048298139676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 990896932388569124) (lf 7852564517) (lf 7852564517))) (node (node (lf 85771571798148) (lf 3293509) (lf 7305676355290286866468) (lf 85771571798148)) (node (lf 8633913991695749628042) (lf 954876383787122766) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43435743043599) (lf 6863008546213539004462) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 129755190755388) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408787) (lf 3506553) (lf 1062940778773151782) (lf 14295408787)) (node (lf 63225878470707) (lf 8855256889685120040976) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995624981) (lf 9150566947541339553850) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298276040563618513108) (lf 8117233999950018412552) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286173) (lf 963859940656201752) (lf 990902974870536240) (lf 1286173)) (node (lf 32439015923739) (lf 7822284261949826400280) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 122604673794056) (lf 6241869853) (lf 6241869853)) (node (lf 141304224653533) (lf 8707773004689676255240) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1677795333) (lf 3522847) (lf 765693305077186580) (lf 1677795333)) (node (lf 1368103) (lf 1080971125167358006) (lf 134148204068932) (lf 1368103)) (node (lf 1663051) (lf 9298275991627431346204) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1099000915765919782) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 3457359) (lf 891802890870947876) (lf 1187857)) (node (lf 7315267597) (lf 1117010368419266646) (lf 7315267597) (lf 7315267597)) (node (lf 1712209) (lf 9298023799943902789678) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991999184944) (lf 1004413780866187334) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10268893331) (lf 107214597963811) (lf 1062942977796046890) (lf 10268893331)) (node (lf 12013838485) (lf 981863889644388368) (lf 12013838485) (lf 12013838485)) (node (lf 16443482325) (lf 8043744292016778559552) (lf 16443482325) (lf 16443482325)) (node (lf 16577650871) (lf 765686706665242632) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223348365) (lf 864780749122306076) (lf 129749620686896) (lf 88521223348365)) (node (lf 8389107771) (lf 9298086838244058185752) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766869) (lf 1004384090159480844) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105583) (lf 666609717644263436) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1138823) (lf 1056881) (lf 7674611223571009454092) (lf 1138823)) (node (lf 1319055) (lf 864783498371137576) (lf 909835981346619452) (lf 1319055)) (node (lf 11806492703664705503264) (lf 8855193845887406506012) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 942183) (lf 122605479002132) (lf 942183) (lf 942183))) (node (node (lf 2885787659) (lf 3244337) (lf 909808493555908628) (lf 2885787659)) (node (lf 26940786663461) (lf 1135014320964337722) (lf 1062960569982451786) (lf 26940786663461)) (node (lf 44535388921925) (lf 8855274917277769089064) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 12818350128) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 3408225) (lf 945846088681275428) (lf 1204243)) (node (lf 855780147877691534) (lf 6198808649475800924176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16107839694) (lf 9298276001523035996206) (lf 16107839694) (lf 16107839694)) (node (lf 16443662547) (lf 1004423677276291154) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253527) (lf 878307490117713936) (lf 97860561813552) (lf 1253527)) (node (lf 9076653868811560468630) (lf 9297861658262689251352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16644751572) (lf 1117012562409111628) (lf 16644751572) (lf 16644751572)) (node (lf 8255266875) (lf 801715504489578504) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 945832893065166860) (lf 4630618117)) (node (lf 2214797329) (lf 878304193596047406) (lf 1098999263142838332) (lf 2214797329)) (node (lf 1630279) (lf 7600896313666168111132) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 860280998322323492) (lf 1990819) (lf 1990819))) (node (node (lf 42333143932939) (lf 3522875) (lf 8707854076080038838292) (lf 42333143932939)) (node (lf 92919873962120) (lf 1116998268757762112) (lf 92919873962120) (lf 92919873962120)) (node (lf 51132458639373) (lf 7822347321140702724136) (lf 51132458639373) (lf 51132458639373)) (node (lf 131957302051044) (lf 990896933328093234) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 1062940778772791334) (lf 7748434236364146507923)) (node (lf 3288670225) (lf 6862972500923845558288) (lf 3288670225) (lf 3288670225)) (node (lf 133604958691475) (lf 864793388137316410) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936103172250566740) (lf 630578719186059272) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6107127819) (lf 878294296514854936) (lf 115454224400432) (lf 6107127819)) (node (lf 2039961) (lf 9150368770466037219352) (lf 2039961) (lf 2039961)) (node (lf 138003542139083) (lf 860268901815189512) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 936823494653018120) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9597689991) (lf 3473689) (lf 8117504218126684389388) (lf 9597689991)) (node (lf 417827) (lf 1116999921649516590) (lf 990906273405468740) (lf 417827)) (node (lf 4765294601) (lf 1080949679992700956) (lf 4765294601) (lf 4765294601)) (node (lf 16443547813) (lf 1062954526426628132) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239499) (lf 3490121) (lf 8707628904894762926116) (lf 3154239499)) (node (lf 7315267627) (lf 1080977171206242382) (lf 7315267627) (lf 7315267627)) (node (lf 114912858300615) (lf 7084387489496965791790) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943791) (lf 122609103093828) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312389) (lf 3375485) (lf 909820588183650346) (lf 10537312389)) (node (lf 12550856883) (lf 9297996761853464100880) (lf 12550856883) (lf 12550856883)) (node (lf 64327672045637) (lf 927847081589702720) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 6272631650169745866760) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537050976269) (lf 1080971123154092056) (lf 945870276460675120) (lf 33537050976269)) (node (lf 102816351084699) (lf 9150449835259330035736) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398229021) (lf 1004411577682149384) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606975708) (lf 8707809033486695284744) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2751602697) (lf 3309861) (lf 81367887380500) (lf 2751602697)) (node (lf 30239724199943) (lf 864793393975787578) (lf 936857581124190278) (lf 30239724199943)) (node (lf 58829979623499) (lf 783718699239850024) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642341) (lf 93463052279850) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 82209907429036952849072140) (lf 3277139) (lf 990882084149493796) (lf 82209907429036952849072140)) (node (lf 7315365901) (lf 1135026965952036954) (lf 7315365901) (lf 7315365901)) (node (lf 44535523155985) (lf 981880382318805038) (lf 44535523155985) (lf 44535523155985)) (node (lf 111225898279994892218925104) (lf 1004423676470984774) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12282159251) (lf 734172510832263184) (lf 990885382684442666) (lf 12282159251)) (node (lf 2007205) (lf 7896134284241535614992) (lf 2007205) (lf 2007205)) (node (lf 1761367) (lf 9150566950839874437184) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 7305676339897124077576) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 720662262378037388) (lf 927848736091652124) (lf 97863514685490) (lf 720662262378037388)) (node (lf 68723839311901) (lf 8043744270026546003992) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553297944788) (lf 105012756185100) (lf 138553297944788) (lf 138553297944788)) (node (lf 2056431) (lf 738667308729532428) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1204363) (lf 17249050865) (lf 76970377740300) (lf 1204363)) (node (lf 1269903) (lf 927848736896958504) (lf 945866977925742652) (lf 1269903)) (node (lf 581699) (lf 7084333436405832597532) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 122605479100436) (lf 1925349) (lf 1925349))) (node (node (lf 80396297311661228071944203) (lf 3277107) (lf 81370840334356) (lf 80396297311661228071944203)) (node (lf 57727649128487) (lf 927848738507571264) (lf 990906274210873424) (lf 57727649128487)) (node (lf 51132458688581) (lf 7600923341861002149928) (lf 51132458688581) (lf 51132458688581)) (node (lf 15772246187) (lf 114362027737136) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570207763) (lf 3514795) (lf 9003074047650059616292) (lf 5570207763)) (node (lf 8781505959233624260750) (lf 9150287701274697891856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422773392) (lf 864791189114060854) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846315731) (lf 122610311299164) (lf 16846315731) (lf 16846315731))) (node (node (lf 1253525) (lf 954870333050617872) (lf 97863514603568) (lf 1253525)) (node (lf 2039991) (lf 756688305382555672) (lf 2039991) (lf 2039991)) (node (lf 16644751512) (lf 1135043453861691468) (lf 16644751512) (lf 16644751512)) (node (lf 16980599003) (lf 8707664918298619166728) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 1098955282677465100) (lf 9463472261)) (node (lf 270353) (lf 107214061273134) (lf 936857579513495620) (lf 270353)) (node (lf 6912925767) (lf 9297996768450533867548) (lf 6912925767) (lf 6912925767)) (node (lf 7315726437) (lf 105014366797860) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167620109) (lf 3408193) (lf 747687702123823140) (lf 5167620109)) (node (lf 7181131819) (lf 113262784528460) (lf 7181131819) (lf 7181131819)) (node (lf 100344237589254090412032012) (lf 9150539916047970631720) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 12818350140) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 3277173) (lf 91266444984358) (lf 46731190542357)) (node (lf 7583703057) (lf 7822203192758487072784) (lf 7583703057) (lf 7583703057)) (node (lf 8929206034056162730178) (lf 9150449853951027707962) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028069) (lf 630578721601978376) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550643867) (lf 878304192119652376) (lf 134148203774000) (lf 12550643867)) (node (lf 16711491737) (lf 8855256894083166552088) (lf 16711491737) (lf 16711491737)) (node (lf 8191345281055680184474) (lf 1004393985495842824) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 1062924286098440200) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 990868890815528972) (lf 11208351879)) (node (lf 1466531) (lf 864791194952532022) (lf 990907372917112900) (lf 1466531)) (node (lf 7047094341) (lf 8855364982673246896156) (lf 7047094341) (lf 7047094341)) (node (lf 7047274567) (lf 1004400584578973734) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745239183) (lf 3342667) (lf 891802890870849572) (lf 11745239183)) (node (lf 4093992973) (lf 963886881576763476) (lf 4093992973) (lf 4093992973)) (node (lf 114912858267791) (lf 9150422825756193669166) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855513644349823500462) (lf 120959097602116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822122132367603810436) (lf 3539325) (lf 801734196724121642) (lf 7822122132367603810436)) (node (lf 16308986035) (lf 7896071233846752313360) (lf 16308986035) (lf 16308986035)) (node (lf 12544308438262509879364) (lf 1116998268757835840) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130803) (lf 7305649318299359805448) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127537679366701088780) (lf 756694358065217564) (lf 1098992666072973360) (lf 85837127537679366701088780)) (node (lf 1126004372998078634) (lf 963853888912982040) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820701) (lf 1004418174752014344) (lf 6241820701) (lf 6241820701)) (node (lf 1056887) (lf 9003001974662858768392) (lf 1056887) (lf 1056887)))) (node (node (node (lf 92918464454791) (lf 3227943) (lf 990873288056373268) (lf 92918464454791)) (node (lf 100617059377319) (lf 927843788759089210) (lf 8707854103567829532742) (lf 100617059377319)) (node (lf 50033081278475) (lf 9150368779262130241576) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584161833) (lf 945860936517435434) (lf 7584161833) (lf 7584161833))) (node (node (lf 114908697059469) (lf 3359063) (lf 891802890871013412) (lf 114908697059469)) (node (lf 26941189316623) (lf 1135043456478969976) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965263) (lf 7822347324439237607470) (lf 7583965263) (lf 7583965263)) (node (lf 132507124990160) (lf 1062972120894373958) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14429905047) (lf 756683906732064784) (lf 7674737340853250474026) (lf 14429905047)) (node (lf 1499191) (lf 9150666003643397701648) (lf 1499191) (lf 1499191)) (node (lf 1540295949585793046) (lf 9298276011418640646208) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 1693423836756607080) (lf 765686710423339016) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 990878240020267148) (lf 981891931620196380) (lf 891810589734125618) (lf 990878240020267148)) (node (lf 532543) (lf 9150666008041444212760) (lf 532543) (lf 532543)) (node (lf 138553297895580) (lf 1004411577950584844) (lf 138553297895580) (lf 138553297895580)) (node (lf 2023615) (lf 7674584201973245181964) (lf 2023615) (lf 2023615)))))) (node (node (node (node (node (lf 155659) (lf 8658067577) (lf 747674507984289804) (lf 155659)) (node (lf 221207) (lf 1134996726765027356) (lf 111055641018428) (lf 221207)) (node (lf 1564859) (lf 6862945485923151052828) (lf 1564859) (lf 1564859)) (node (lf 193522637176912) (lf 122604942589964) (lf 193522637176912) (lf 193522637176912))) (node (node (lf 684626317392527492) (lf 3391789) (lf 891794094777925652) (lf 684626317392527492)) (node (lf 127005875364007) (lf 981886984287633466) (lf 8117504252211544850506) (lf 127005875364007)) (node (lf 129207314800843) (lf 7600878305864728363048) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 122606955855914) (lf 7315742795) (lf 7315742795))) (node (node (lf 114909770817673) (lf 3359067) (lf 7674737337554715590692) (lf 114909770817673)) (node (lf 91277957943850287122169894) (lf 6715299469142098378768) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583965261) (lf 8855392014166615818286) (lf 7583965261) (lf 7583965261)) (node (lf 7852679251) (lf 122609103339594) (lf 7852679251) (lf 7852679251))) (node (node (lf 1261025489527685140) (lf 878301992559493136) (lf 936842187961401386) (lf 1261025489527685140)) (node (lf 11437512784544503480342) (lf 6715317487938654404632) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14430036119) (lf 1135020364117164108) (lf 14430036119) (lf 14430036119)) (node (lf 8389615731) (lf 74771354484744) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1089541) (lf 1157563659344281792) (lf 76972793659404) (lf 1089541)) (node (lf 1826959) (lf 1080971124227833896) (lf 990906273405468732) (lf 1826959)) (node (lf 1728707) (lf 9150368772665060474908) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1004413777510744084) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3473719) (lf 8117477200926966628372) (lf 11476787339)) (node (lf 57727649128457) (lf 981890282822516800) (lf 1062970465587101788) (lf 57727649128457)) (node (lf 59928551710733) (lf 9150449844055423057960) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194637) (lf 134153237332016) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 3309923) (lf 801731996492890150) (lf 12013707411)) (node (lf 35737416622121) (lf 7084306408210998558736) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438002440724053245970) (lf 9150449851752004452406) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867123) (lf 134155384815720) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269787) (lf 1116999919636250640) (lf 115454224334896) (lf 1269787)) (node (lf 16711606441) (lf 7084333434206809341976) (lf 16711606441) (lf 16711606441)) (node (lf 50033349713947) (lf 8043744303011894837332) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 945830694041911304) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 1062926485121695756) (lf 11074183301)) (node (lf 10805780625) (lf 954870335063883822) (lf 1098987168514752580) (lf 10805780625)) (node (lf 1035945575865442498) (lf 8043645193033766928412) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315693637) (lf 909832139095752740) (lf 7315693637) (lf 7315693637))) (node (node (lf 79174300680324) (lf 3547567) (lf 765702099828031524) (lf 79174300680324)) (node (lf 1053944579064422562) (lf 131954482479180) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028331806791) (lf 9150666016837537234984) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449960495) (lf 122610311200828) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182981046451145187332) (lf 3408249) (lf 936839988938145830) (lf 10182981046451145187332)) (node (lf 91882494649641645491159056) (lf 6863008529720864587792) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1744981) (lf 9150512904345811009594) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 666607516205088776) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 107212584878104) (lf 1062958370958917680) (lf 14698111115)) (node (lf 67624059232307) (lf 9150422813661565763608) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241869909) (lf 860285394489851912) (lf 6241869909) (lf 6241869909)) (node (lf 139105067180253) (lf 8707754990291166740488) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 7748371182666264117268) (lf 7305658333200028598407)) (node (lf 11342749829) (lf 963877534855512118) (lf 1062970465587003460) (lf 11342749829)) (node (lf 1477224662940811272) (lf 9298140883638609985564) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16040911015) (lf 1004418176765280294) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706439) (lf 3359055) (lf 90166933192740) (lf 13892706439)) (node (lf 7315267621) (lf 981902372551442467) (lf 7315267621) (lf 7315267621)) (node (lf 8781650092566125297806) (lf 8043645202929371578414) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722499121) (lf 129757338239044) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838675991) (lf 3506559) (lf 909820588183748650) (lf 5838675991)) (node (lf 1466533) (lf 927820693310636048) (lf 1466533) (lf 1466533)) (node (lf 14295916693) (lf 8855392024062220468288) (lf 14295916693) (lf 14295916693)) (node (lf 16577880247) (lf 747672308961034248) (lf 16577880247) (lf 16577880247))) (node (node (lf 86322065875085) (lf 878301993364799516) (lf 120953259130928) (lf 86322065875085)) (node (lf 35738222026781) (lf 7822347312344609701912) (lf 35738222026781) (lf 35738222026781)) (node (lf 51132995575837) (lf 1098983321566609416) (lf 51132995575837) (lf 51132995575837)) (node (lf 14093889000144529899582) (lf 666609714691473420) (lf 14093889000144529899582) (lf 14093889000144529899582))))) (node (node (node (node (lf 1204357) (lf 8658034801) (lf 765688906493804556) (lf 1204357)) (node (lf 10551816850932691550222) (lf 878301994170105896) (lf 6979878972) (lf 10551816850932691550222)) (node (lf 11806208975238779502624) (lf 7822176177757792567324) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 193522637078560) (lf 860280997248581652) (lf 193522637078560) (lf 193522637078560))) (node (node (lf 756688309946753156) (lf 3457327) (lf 990873288056471572) (lf 756688309946753156)) (node (lf 8486322021408760414342) (lf 1116994973108994106) (lf 9002956974950468698186) (lf 8486322021408760414342)) (node (lf 1053955576127045770) (lf 9297978760649094119464) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960235) (lf 1099000916034355242) (lf 16040960235) (lf 16040960235))) (node (node (lf 936836693155233932) (lf 3539291) (lf 8707773020082839044132) (lf 936836693155233932)) (node (lf 131403384971431) (lf 8855121781696298680336) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965201) (lf 9150566940944269787182) (lf 7583965201) (lf 7583965201)) (node (lf 7718199347) (lf 122609505992784) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268893333) (lf 878304191582781456) (lf 1062942977796407338) (lf 10268893333)) (node (lf 12282290327) (lf 8043483061248158040088) (lf 12282290327) (lf 12282290327)) (node (lf 14430150809) (lf 1135023662652096588) (lf 14430150809) (lf 14430150809)) (node (lf 8255332443) (lf 74773770403848) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 891789696731414540) (lf 4630585349)) (node (lf 2214830097) (lf 819750800632234030) (lf 115455700910140) (lf 2214830097)) (node (lf 55531042086981) (lf 8855256896282189807644) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 105013293416468) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3391803) (lf 8117513229723985657876) (lf 13624500363)) (node (lf 92919941079177) (lf 1080969471201927232) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132727140365) (lf 1080956277062467624) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104396091621) (lf 1004411580500721714) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013756563) (lf 3375473) (lf 91266444820518) (lf 12013756563)) (node (lf 62126769446959) (lf 9150341744470226436112) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211795902611) (lf 8855419040162426601526) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681428) (lf 6272523563778688778248) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 6107144219) (lf 878287699444989976) (lf 108856349327408) (lf 6107144219)) (node (lf 2040001) (lf 7895990173451506008088) (lf 2040001) (lf 2040001)) (node (lf 121510733439179) (lf 9298276037806919712880) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 1098953083654209544) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2617319431) (lf 3375385) (lf 8117477196528920117260) (lf 2617319431)) (node (lf 303139) (lf 1080959579020197934) (lf 1062960569982206020) (lf 303139)) (node (lf 8486466157489704943750) (lf 927827290380402716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778560549) (lf 1004423674189283364) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3342661) (lf 7674611236765148987428) (lf 1171471)) (node (lf 3288686629) (lf 963883575726948387) (lf 3288686629) (lf 3288686629)) (node (lf 12322785372643846045710) (lf 7084369475098456277038) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16175194319) (lf 134153237332028) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537345173) (lf 3539321) (lf 93462515286058) (lf 10537345173)) (node (lf 11289920815357227327522) (lf 7084387473004291375120) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327135158341) (lf 9150666026733141884986) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 666607518621007880) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 963877532842246168) (lf 111057654333488) (lf 15944730714125)) (node (lf 67623924949035) (lf 7896071238244798824472) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294605) (lf 105012487815176) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104664527069) (lf 936823496263729160) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2751537157) (lf 3178789) (lf 8117333085738890510356) (lf 2751537157)) (node (lf 30239724216359) (lf 1116999922186387510) (lf 1099008059235991620) (lf 30239724216359)) (node (lf 50033081294923) (lf 6715398561528040243240) (lf 50033081294923) (lf 50033081294923)) (node (lf 1108016365720617126) (lf 105014769352746) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 26939175837705) (lf 3490127) (lf 909817289648865316) (lf 26939175837705)) (node (lf 4093943821) (lf 1135024766928781398) (lf 4093943821) (lf 4093943821)) (node (lf 5436465229) (lf 927837185985052718) (lf 5436465229) (lf 5436465229)) (node (lf 111225344864161882050265136) (lf 1004417079401119814) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10268893319) (lf 136352529055779) (lf 891806189405896746) (lf 10268893319)) (node (lf 16443138213) (lf 1080943082922934288) (lf 16443138213) (lf 16443138213)) (node (lf 14832803989) (lf 8855401031261475225664) (lf 14832803989) (lf 14832803989)) (node (lf 9150697582724241866934) (lf 6567806576947399835656) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506840682645) (lf 878307490923020316) (lf 134148204068912) (lf 121506840682645)) (node (lf 68723570860061) (lf 8043735262827291246616) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455517) (lf 860277698176778252) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105567) (lf 6125057699778824273932) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1204359) (lf 8657969217) (lf 765688909446594572) (lf 1204359)) (node (lf 1564833) (lf 864783491928686632) (lf 936857579513495612) (lf 1564833)) (node (lf 140750441922720) (lf 9150341751067296202780) (lf 140750441922720) (lf 140750441922720)) (node (lf 942187) (lf 860285395295158292) (lf 942187) (lf 942187))) (node (node (lf 5033271307) (lf 3260721) (lf 936830091722784788) (lf 5033271307)) (node (lf 22542605918217) (lf 105564055633984) (lf 9003074068540780544074) (lf 22542605918217)) (node (lf 51132727140427) (lf 9150422822457658785832) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943819) (lf 14965833776) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 3440993) (lf 8707854084876131860516) (lf 1543675923)) (node (lf 1071961176664260774) (lf 6420169578360718196752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027440272) (lf 7084387493895012302902) (lf 14027440272) (lf 14027440272)) (node (lf 16443662515) (lf 115461539561554) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805780629) (lf 107212048007184) (lf 97861098684464) (lf 10805780629)) (node (lf 1581239) (lf 6420223625954293252120) (lf 1581239) (lf 1581239)) (node (lf 14363033752) (lf 1135026961187029068) (lf 14363033752) (lf 14363033752)) (node (lf 8255135803) (lf 801715505026449416) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 990868890009960460) (lf 2483200005)) (node (lf 4362346521) (lf 864786796906020910) (lf 129749620686908) (lf 4362346521)) (node (lf 5839118407) (lf 7822257242551085383708) (lf 5839118407) (lf 5839118407)) (node (lf 1597603) (lf 1004396186398179364) (lf 1597603) (lf 1597603))) (node (node (lf 1946296333) (lf 3277117) (lf 9003001981259928535060) (lf 1946296333)) (node (lf 1400875) (lf 1116999922857476160) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 8855364989270316662824) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554573168874) (lf 105015306682418) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1220629) (lf 3506545) (lf 891803990382641190) (lf 1220629)) (node (lf 7583703081) (lf 7084333429808762830864) (lf 7583703081) (lf 7583703081)) (node (lf 133605361377491) (lf 7600923351756606799930) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 7453115184498247565320) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6107389979) (lf 783715955561054232) (lf 120952453627952) (lf 6107389979)) (node (lf 12953395353) (lf 9297942723055982067736) (lf 12953395353) (lf 12953395353)) (node (lf 121510733373595) (lf 1004384089891045384) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 945830694041976840) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 936825695286984716) (lf 10134560903)) (node (lf 1351843) (lf 1135002774548742190) (lf 114356189265988) (lf 1351843)) (node (lf 7047094343) (lf 1116978477548535836) (lf 7047094343) (lf 7047094343)) (node (lf 134156258156708) (lf 1098983323445657636) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 5301985295) (lf 3162443) (lf 801730896981262372) (lf 5301985295)) (node (lf 4093992997) (lf 1080977173353726030) (lf 4093992997) (lf 4093992997)) (node (lf 131405666967755) (lf 837765193303277614) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911055) (lf 122609505796164) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108525670533) (lf 3391869) (lf 936842186350526506) (lf 117108525670533)) (node (lf 12282388627) (lf 864770298393133072) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 954868679756578880) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 738665108900970504) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237020685) (lf 1116999920173121560) (lf 990906273405468720) (lf 51129237020685)) (node (lf 138001260109995) (lf 9298023787849274884120) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 1004413776705437704) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910172) (lf 9002956938666584981512) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 2751668233) (lf 3326245) (lf 81368424251412) (lf 2751668233)) (node (lf 56628540203047) (lf 878307492936286266) (lf 8707800060372300988486) (lf 56628540203047)) (node (lf 50032947060747) (lf 7600842277067709333544) (lf 50032947060747) (lf 50032947060747)) (node (lf 8121032805) (lf 105014769516586) (lf 8121032805) (lf 8121032805))) (node (node (lf 82209907429036952849072136) (lf 3293523) (lf 90166933291044) (lf 82209907429036952849072136)) (node (lf 11068532865974057336844) (lf 1117024659922944112) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 663631) (lf 1080959575597350958) (lf 663631) (lf 663631)) (node (lf 132507192107217) (lf 108864469794886) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429642899) (lf 878287698908119056) (lf 93465468239914) (lf 14429642899)) (node (lf 2007189) (lf 8855364976076177129488) (lf 2007189) (lf 2007189)) (node (lf 65426781003847) (lf 9298140903429819285568) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515496) (lf 7453250292487068925960) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 8117288054694580748428) (lf 954870333855924252) (lf 936846584397201458) (lf 8117288054694580748428)) (node (lf 8389107741) (lf 8855401009271242670104) (lf 8389107741) (lf 8389107741)) (node (lf 121510666338460) (lf 105012756250636) (lf 121510666338460) (lf 121510666338460)) (node (lf 2056415) (lf 738667309266403340) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1335435) (lf 17249050817) (lf 891789696731316236) (lf 1335435)) (node (lf 1564827) (lf 954870334661230632) (lf 990902974870536252) (lf 1564827)) (node (lf 614467) (lf 783712102170083356) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 105013293121556) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3309875) (lf 1062930883168206868) (lf 9597722763)) (node (lf 57727112241161) (lf 954870336271843392) (lf 1062963868517335120) (lf 57727112241161)) (node (lf 59928551710789) (lf 7822284270745919422504) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 120959097602096) (lf 1941613) (lf 1941613))) (node (node (lf 3422773267) (lf 3539297) (lf 765703199339659302) (lf 3422773267)) (node (lf 3288719401) (lf 9297861653864642740240) (lf 3288719401) (lf 3288719401)) (node (lf 16107839632) (lf 7600923349557583544374) (lf 16107839632) (lf 16107839632)) (node (lf 16846315699) (lf 1099000919389798492) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805780617) (lf 963877532305375248) (lf 1098976173398310960) (lf 10805780617)) (node (lf 12953510057) (lf 7895963151853741735960) (lf 12953510057) (lf 12953510057)) (node (lf 16644735128) (lf 7896161339924160348238) (lf 16644735128) (lf 16644735128)) (node (lf 16980598971) (lf 74771354583048) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000343173) (lf 3457291) (lf 909804095509397516) (lf 10000343173)) (node (lf 532513) (lf 927837191689322542) (lf 945864778902454340) (lf 532513)) (node (lf 56630151012359) (lf 864776895462899740) (lf 56630151012359) (lf 56630151012359)) (node (lf 7852597349) (lf 105014366863396) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720907) (lf 3440961) (lf 747687702660694052) (lf 86321394720907)) (node (lf 102816082649227) (lf 116561319460940) (lf 102816082649227) (lf 102816082649227)) (node (lf 100344827939109294114947084) (lf 9298113868637915480104) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211051) (lf 14965833788) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182728842672787832836) (lf 3309941) (lf 1062940778772856870) (lf 10182728842672787832836)) (node (lf 35737416572945) (lf 8043564121643404345360) (lf 35737416572945) (lf 35737416572945)) (node (lf 8043744303020015894674) (lf 9298023806540972556346) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028053) (lf 8707493781512778776584) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698127515) (lf 864780748853870616) (lf 936857579513495600) (lf 14698127515)) (node (lf 1116998272919339160) (lf 9297978751853001097240) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 9224371956933029675162) (lf 860280996443275272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 1098953083654275080) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355835527) (lf 3440925) (lf 8707854071681992327180) (lf 13355835527)) (node (lf 1351717) (lf 878307492667850806) (lf 115455700910148) (lf 1351717)) (node (lf 5436383241) (lf 9298086840443081441308) (lf 5436383241) (lf 5436383241)) (node (lf 7047274535) (lf 105014501015590) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892722831) (lf 3375437) (lf 909817289648767012) (lf 13892722831)) (node (lf 7315365931) (lf 981901280086278228) (lf 7315365931) (lf 7315365931)) (node (lf 131405532717255) (lf 9297996778346138517550) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 122610311200836) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 3359103) (lf 801734199140040746) (lf 1237015)) (node (lf 102816619585683) (lf 8043645186436697161744) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544200348022960848916) (lf 1135012667535753280) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130791) (lf 7674584199774221926408) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280084) (lf 878294296783290396) (lf 990907372917112880) (lf 85837127663781805736280084)) (node (lf 1126004372998078618) (lf 981868287690899480) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369933) (lf 1004423672310235144) (lf 8389369933) (lf 8389369933)) (node (lf 1056879) (lf 1062924286098735112) (lf 1056879) (lf 1056879)))) (node (node (node (lf 84122371432581) (lf 3260711) (lf 81370840170516) (lf 84122371432581)) (node (lf 96218610196615) (lf 927848738104918074) (lf 9003002008747719229510) (lf 96218610196615)) (node (lf 58829979607051) (lf 9297942731852075089960) (lf 58829979607051) (lf 58829979607051)) (node (lf 8121032745) (lf 1004418177033715754) (lf 8121032745) (lf 8121032745))) (node (node (lf 114908697059465) (lf 3408215) (lf 909817289648930852) (lf 114908697059465)) (node (lf 61026184060967) (lf 1135043458626453624) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436465169) (lf 8043708253324154880046) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541456) (lf 1099000917913403462) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7896026202252887867526) (lf 878294295977984016) (lf 891806191687614506) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 9298239956233342550032) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134471) (lf 954876376337989708) (lf 14430134471) (lf 14430134471)) (node (lf 2040055) (lf 8707628889501600137224) (lf 2040055) (lf 2040055))) (node (node (lf 990879889489035404) (lf 1080953531236483100) (lf 936846586007912498) (lf 990879889489035404)) (node (lf 516155) (lf 9298239960631389061144) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 909832137485139980) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 738667311682322444) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8658067569) (lf 747674510937079820) (lf 77978150488493595035746308)) (node (lf 221199) (lf 1135014318951071772) (lf 114354578554940) (lf 221199)) (node (lf 1564855) (lf 7084306414808068325404) (lf 1564855) (lf 1564855)) (node (lf 193520221159456) (lf 1062972117002059788) (lf 193520221159456) (lf 193520221159456))) (node (node (lf 756683911430455428) (lf 3359023) (lf 909808493555843092) (lf 756683911430455428)) (node (lf 6715398561535624495238) (lf 981891933633462330) (lf 936859780147445834) (lf 6715398561535624495238)) (node (lf 120410416439435) (lf 8043600163634562908200) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 1062954526829281322) (lf 7315742763) (lf 7315742763))) (node (node (lf 720655664502898824) (lf 3391835) (lf 891802893152731172) (lf 720655664502898824)) (node (lf 91277957943850287122169870) (lf 7084234350616960499728) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448785) (lf 9150539919346505515054) (lf 5436448785) (lf 5436448785)) (node (lf 7852679219) (lf 1098989372571549770) (lf 7852679219) (lf 7852679219))) (node (node (lf 1261025489527685128) (lf 837748699420712976) (lf 8707800044979138199594) (lf 1261025489527685128)) (node (lf 12282388647) (lf 7084252369413516525592) (lf 12282388647) (lf 12282388647)) (node (lf 16577650839) (lf 981901273039798348) (lf 16577650839) (lf 16577650839)) (node (lf 8389615723) (lf 891787497708060680) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 872488965) (lf 3162371) (lf 1062926485121531916) (lf 872488965)) (node (lf 8191210140627507527822) (lf 1116999921246863400) (lf 114356189265980) (lf 8191210140627507527822)) (node (lf 5704884293) (lf 9297942725255005323292) (lf 5704884293) (lf 5704884293)) (node (lf 1892547) (lf 936853735786283028) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3506487) (lf 9002920916466635718676) (lf 13624270987)) (node (lf 10920940892388331929608) (lf 981891934036115520) (lf 1098999263142936668) (lf 10920940892388331929608)) (node (lf 51132727140421) (lf 9298023796645367906344) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501029) (lf 105015306321970) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161191059) (lf 3342691) (lf 91263492030502) (lf 14161191059)) (node (lf 26941189333009) (lf 756683907336044560) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438020455122562727954) (lf 9298023804341949300790) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867109) (lf 1099008064269221996) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946378259) (lf 1134996725959720976) (lf 120952453562416) (lf 1946378259)) (node (lf 16711606425) (lf 783709903146827800) (lf 16711606425) (lf 16711606425)) (node (lf 12765696388745191374874) (lf 8855419056655101018196) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846119099) (lf 990866690986704904) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 738671712145571973) (lf 3277077) (lf 8707754992490189996044) (lf 738671712145571973)) (node (lf 12953329817) (lf 963877534318641198) (lf 936859778536783940) (lf 12953329817)) (node (lf 963883583311200390) (lf 8855301932278463594524) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693605) (lf 1004413778584485924) (lf 7315693605) (lf 7315693605))) (node (node (lf 85771571798154) (lf 3178821) (lf 765702100633337892) (lf 85771571798154)) (node (lf 1053937981793255562) (lf 136352529055820) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 61028331806735) (lf 9298239969427482083368) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449731119) (lf 12818645052) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312403) (lf 3424633) (lf 990883184466690086) (lf 10537312403)) (node (lf 1466419) (lf 7084369458605781860368) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 9150539925943575281722) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549845) (lf 7674512142180183867400) (lf 16980549845) (lf 16980549845))) (node (node (lf 14698373275) (lf 927848735823216664) (lf 936859778536783920) (lf 14698373275)) (node (lf 33539064422427) (lf 864774696439644184) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869901) (lf 74771019038728) (lf 6241869901) (lf 6241869901)) (node (lf 141304224719085) (lf 9002902895471056437256) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1122313) (lf 3473695) (lf 738671709728833556) (lf 1122313)) (node (lf 15369314469) (lf 981891933365026870) (lf 1098999263142838340) (lf 15369314469)) (node (lf 1477237857751449608) (lf 9150666010240467468316) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16577781959) (lf 122606687420454) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892968591) (lf 3408207) (lf 1062939679261065252) (lf 13892968591)) (node (lf 4094042125) (lf 981902379597906006) (lf 4094042125) (lf 4094042125)) (node (lf 8781650092566125265038) (lf 8855301942174068244526) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129454063665) (lf 134153237332036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691175955) (lf 107212852977692) (lf 936842186350624810) (lf 3691175955)) (node (lf 1466517) (lf 954842291477512208) (lf 1466517) (lf 1466517)) (node (lf 134705007206611) (lf 9150539929242110165056) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 8117315064743311228936) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230805) (lf 837759151358033948) (lf 1062970465587003440) (lf 121506572230805)) (node (lf 68723839311931) (lf 7896134288639582126104) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 1099000913752653832) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 7674512144379207122956) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1335429) (lf 1056889) (lf 765688907030675468) (lf 1335429)) (node (lf 1319067) (lf 837761900606865448) (lf 129749620391996) (lf 1319067)) (node (lf 11806492703664705601568) (lf 7895963154052764991516) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843877) (lf 1004396185324437524) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3506479) (lf 81370840268820) (lf 1138699)) (node (lf 8486322024707295297670) (lf 1116999922454822970) (lf 8707854105766852788298) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 7084387486198430908456) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846266603) (lf 105015306240048) (lf 16846266603) (lf 16846266603))) (node (node (lf 936836693155233928) (lf 3318163) (lf 936838889426518052) (lf 936836693155233928)) (node (lf 131403384971407) (lf 9150269686876188377104) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965201) (lf 9150666020136072118318) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 1098992671106433104) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893321) (lf 864780748316999696) (lf 1098971775352242218) (lf 10268893321)) (node (lf 16577388711) (lf 8855139800492854706200) (lf 16577388711) (lf 16577388711)) (node (lf 16711868569) (lf 1080981565829988428) (lf 16711868569) (lf 16711868569)) (node (lf 8255332411) (lf 1062924286098276360) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 909804095509331980) (lf 1409392645)) (node (lf 4362346525) (lf 878301994572759086) (lf 120953259130940) (lf 4362346525)) (node (lf 46734412128261) (lf 7084387479601361141788) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 122605479460884) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3440955) (lf 9002956945263654748180) (lf 7453250302387237781643)) (node (lf 11342766217) (lf 1080971125838446656) (lf 11342766217) (lf 11342766217)) (node (lf 59928820162573) (lf 1116985074618302504) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135039063399416036) (lf 1004413779524010034) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161240211) (lf 3441009) (lf 91264028999718) (lf 14161240211)) (node (lf 62125695688721) (lf 9297915697060171284496) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605361361107) (lf 9150666024534118629430) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724918087124272316500) (lf 630578717843881992) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6107127827) (lf 756688302966595608) (lf 111055641018416) (lf 6107127827)) (node (lf 1384601) (lf 8043564126041450856472) (lf 1384601) (lf 1384601)) (node (lf 138003542139091) (lf 860264503768612872) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 891787497708224520) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4764803079) (lf 3408153) (lf 8707773006888699510796) (lf 4764803079)) (node (lf 319523) (lf 1080971124630487086) (lf 1098989367538040900) (lf 319523)) (node (lf 5436399685) (lf 954848888547278876) (lf 5436399685) (lf 5436399685)) (node (lf 16443613413) (lf 105014367158308) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154255887) (lf 3424585) (lf 8117333094534983532580) (lf 3154255887)) (node (lf 4094042155) (lf 963883583041880142) (lf 4094042155) (lf 4094042155)) (node (lf 12322920481182758551566) (lf 7822239238048180518958) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194287) (lf 108864469516356) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525703317) (lf 3187075) (lf 93463052156970) (lf 117108525703317)) (node (lf 11289920813158002606098) (lf 7600896307069098344464) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 46734814781461) (lf 9298239979323086733370) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 9002677715489687502856) (lf 8121147507) (lf 8121147507))) (node (node (lf 33537051025429) (lf 981891931351760920) (lf 1062960569982206000) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 8043645190834743672856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 122604673859592) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 8707800026287440527368) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 22541666230281) (lf 3195173) (lf 765693307493105684) (lf 22541666230281)) (node (lf 30239321546759) (lf 1135007172595253302) (lf 909835983359918150) (lf 30239321546759)) (node (lf 58829174317131) (lf 6862972514117985091624) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121032807) (lf 860285396771553322) (lf 8121032807) (lf 8121032807))) (node (node (lf 82209907356971112272592904) (lf 3162451) (lf 936838887815741476) (lf 82209907356971112272592904)) (node (lf 7315365925) (lf 1080983770423492698) (lf 7315365925) (lf 7315365925)) (node (lf 5436465229) (lf 954858784151928878) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991998988336) (lf 945864786217418822) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12282175639) (lf 734170311808974864) (lf 909820588183814186) (lf 12282175639)) (node (lf 16443138197) (lf 1116971880478769168) (lf 16443138197) (lf 16443138197)) (node (lf 16443416725) (lf 9298122889031309770816) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 765686707470549000) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682637) (lf 89620667269148) (lf 1099008059235991600) (lf 121506840682637)) (node (lf 4362575901) (lf 9150539907251877609496) (lf 4362575901) (lf 4362575901)) (node (lf 139103053766813) (lf 1004393985764278284) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 6272631652368769122316) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1335431) (lf 1056833) (lf 8707628891700623392780) (lf 1335431)) (node (lf 1826977) (lf 878307491728326696) (lf 108858631045180) (lf 1826977)) (node (lf 1597507) (lf 9297915703657241051164) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 81368088805396) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033287691) (lf 3162419) (lf 945837291111743508) (lf 5033287691)) (node (lf 57727112241189) (lf 107215269232704) (lf 945870277937086544) (lf 57727112241189)) (node (lf 59928820162635) (lf 9297996775047603634216) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 108864469516336) (lf 16040943787) (lf 16040943787))) (node (node (lf 1812111379) (lf 3473761) (lf 1062939679261524004) (lf 1812111379)) (node (lf 1071961176664260750) (lf 7084252365015470014480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131955422773392) (lf 7822257256844736544822) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880275) (lf 122609640210514) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268876937) (lf 927831143100301328) (lf 936846584397054000) (lf 10268876937)) (node (lf 1499305) (lf 6862945483724127797272) (lf 1499305) (lf 1499305)) (node (lf 136353804877976) (lf 1117024657037197388) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980599027) (lf 7674647250169005228040) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 76972793757708) (lf 4630683653)) (node (lf 270361) (lf 878307492130979886) (lf 134148204068924) (lf 270361)) (node (lf 6912860231) (lf 8855274910680699322396) (lf 6912860231) (lf 6912860231)) (node (lf 8929278100447367282850) (lf 105014366699556) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3350935) (lf 6272640672762163413028) (lf 42333143965709)) (node (lf 3959808043) (lf 1135012670153392192) (lf 3959808043) (lf 3959808043)) (node (lf 59929625468941) (lf 9150512894450206359592) (lf 59929625468941) (lf 59929625468941)) (node (lf 138554371817700) (lf 122607492726834) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 15944596496403) (lf 3539313) (lf 936839987327434790) (lf 15944596496403)) (node (lf 4362477585) (lf 783705505100316688) (lf 4362477585) (lf 4362477585)) (node (lf 120410953375891) (lf 7822284280641524072506) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549875) (lf 7674476113383164837896) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537361555) (lf 878297595049787416) (lf 6979878960) (lf 10537361555)) (node (lf 16711688361) (lf 7084369463003828371480) (lf 16711688361) (lf 16711688361)) (node (lf 138003407855819) (lf 860277697908342792) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 990866690986770440) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 8707800028486463782924) (lf 11208302727)) (node (lf 1368227) (lf 1135014320159031342) (lf 1062963868517138500) (lf 1368227)) (node (lf 5436399625) (lf 1134992876326453276) (lf 5436399625) (lf 5436399625)) (node (lf 1892455) (lf 860280998456541222) (lf 1892455) (lf 1892455))) (node (node (lf 9731956875) (lf 3244363) (lf 90163980402724) (lf 9731956875)) (node (lf 2885984269) (lf 1117005970372755534) (lf 2885984269) (lf 2885984269)) (node (lf 114912858300559) (lf 7822257252446690033710) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 122609640030276) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295474325) (lf 3416479) (lf 93465468076074) (lf 14295474325)) (node (lf 16308953267) (lf 7600923328666862616592) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045589) (lf 981890277923455040) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 738665109706276872) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569877) (lf 1134996726496591896) (lf 114356189265968) (lf 51131384569877)) (node (lf 138001260044443) (lf 927825091357147160) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820749) (lf 1004417075240370184) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703836) (lf 990866691792273416) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 79790579942186610048679940) (lf 3162407) (lf 936830091722620948) (lf 79790579942186610048679940)) (node (lf 56628540137479) (lf 102265520750650) (lf 9002947965552190685254) (lf 56628540137479)) (node (lf 58829040082955) (lf 7822203205952626606120) (lf 58829040082955) (lf 58829040082955)) (node (lf 8121098345) (lf 122606955561002) (lf 8121098345) (lf 8121098345))) (node (node (lf 82209907429036952849055752) (lf 3342675) (lf 1062939679261163556) (lf 82209907429036952849055752)) (node (lf 1433647) (lf 1117024662070427760) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 1116988373153185838) (lf 7583965263) (lf 7583965263)) (node (lf 141303419347153) (lf 122608834904134) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282159239) (lf 756683904920084496) (lf 1062942977796112426) (lf 12282159239)) (node (lf 16443023509) (lf 8855391997673941401616) (lf 16443023509) (lf 16443023509)) (node (lf 47834326425623) (lf 9150666030031676768320) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693423836756623476) (lf 7674611221371986198536) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 990879889489084564) (lf 963877533110681628) (lf 97863514751026) (lf 990879889489084564)) (node (lf 11658900736126696767516) (lf 8855419023669752184856) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1135028616763703452) (lf 122604942295052) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056383) (lf 7305649320498383061004) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1597579) (lf 17249018097) (lf 909804095509233676) (lf 1597579)) (node (lf 1826971) (lf 963877533915988008) (lf 111057654333500) (lf 1826971)) (node (lf 680003) (lf 7600842270470639566876) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 122605479165972) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 3326259) (lf 1098959680724041748) (lf 10403029131)) (node (lf 26940786647049) (lf 963875884313002048) (lf 1098992666073170000) (lf 26940786647049)) (node (lf 42336231399437) (lf 7896071247040891846696) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478797) (lf 12818645040) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5570453523) (lf 3162467) (lf 765703200144965670) (lf 5570453523)) (node (lf 4362477615) (lf 6420223621556246741008) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 7822284278442500816950) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 129755190755432) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805780617) (lf 981891930814890000) (lf 4563894320) (lf 10805780617)) (node (lf 12953510041) (lf 8855193843688383250456) (lf 12953510041) (lf 12953510041)) (node (lf 1794139) (lf 8043744299713359953998) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 891787497708158984) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11074084997) (lf 3375377) (lf 936825693676273676) (lf 11074084997)) (node (lf 10805813401) (lf 927848737299611694) (lf 990900775847247940) (lf 10805813401)) (node (lf 127008023109831) (lf 7600923335263932383260) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258181) (lf 122606552907812) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 3473729) (lf 7674593222366639472676) (lf 86321394720901)) (node (lf 129205167055019) (lf 117660831105100) (lf 129205167055019) (lf 129205167055019)) (node (lf 100344827939109294114897932) (lf 8855401018067335692328) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211047) (lf 108864469516348) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980732527781374738436) (lf 3342709) (lf 7674737338654227218470) (lf 83418980732527781374738436)) (node (lf 62126769446953) (lf 8855220860888101011472) (lf 62126769446953) (lf 62126769446953)) (node (lf 8929188018558074372242) (lf 954865381221695546) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980582645) (lf 9002641686692668473352) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627475) (lf 864774695835664408) (lf 945864778902454320) (lf 12550627475)) (node (lf 1531963) (lf 7084387477402337886232) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1004396184519131144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 7453376393276635529224) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 1062926485121990668) (lf 11208417415)) (node (lf 2751766533) (lf 107214598144054) (lf 1062964968028782660) (lf 2751766533)) (node (lf 7046995977) (lf 8043735265026314502172) (lf 7046995977) (lf 7046995977)) (node (lf 7449927719) (lf 122606687125542) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222795) (lf 3391821) (lf 936838887815643172) (lf 11745222795)) (node (lf 7315218445) (lf 1080980471888609364) (lf 7315218445) (lf 7315218445)) (node (lf 113813078204559) (lf 864786791067549742) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913457) (lf 12818645060) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677910035) (lf 3383707) (lf 8707664936990316838954) (lf 1677910035)) (node (lf 133603213631667) (lf 8855301925681393827856) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544308438262509764628) (lf 8855365002464456196160) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130775) (lf 738665112659066888) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280076) (lf 783715955829489692) (lf 115455700910128) (lf 85837127663781805736280076)) (node (lf 1126004372998013082) (lf 1080947480969445400) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241755165) (lf 105012488110088) (lf 6241755165) (lf 6241755165)) (node (lf 1007735) (lf 1098953083654569992) (lf 1007735) (lf 1007735)))) (node (node (node (lf 92918464454789) (lf 3309863) (lf 1062930883168043028) (lf 92918464454789)) (node (lf 127005338443943) (lf 954865386523361338) (lf 1062958370959196230) (lf 127005338443943)) (node (lf 99740291179273090748661770) (lf 6863008542915004121128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205487820840) (lf 990896932791222314) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 88520417976457) (lf 3424599) (lf 936838887815807012) (lf 88520417976457)) (node (lf 25841409253391) (lf 5756068777307456864272) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 8855364992568851546158) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663525072) (lf 1004417079669555274) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1253401) (lf 783715955024183312) (lf 8707755008982864412714) (lf 1253401)) (node (lf 11437260579116744491030) (lf 9298275985030361579536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16577650899) (lf 963883575726948428) (lf 16577650899) (lf 16577650899)) (node (lf 2040053) (lf 9002776794681489833992) (lf 2040053) (lf 2040053))) (node (node (lf 270363) (lf 1080971123422527516) (lf 9003001997752602951730) (lf 270363)) (node (lf 516151) (lf 9298275989428408090648) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 1004413776973873164) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 8707601870102859120652) (lf 1958079) (lf 1958079)))))))
set_option maxRecDepth 524288 in
private def p37795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150e21285428a7b109429e428784ae0a1a225c421089516262ff858892a710144a9436384b60d8a165c25905951136210844c88931084224444588421112223c421088d1236211848c891f108c2474541884a15022e0c5fd0b8116f62fe85bc8b7717f42dd45bf8bfa16fa9e0c42127814e36328933ea6ff10949bf536f84b24dba31ac63527194f7e1219350a7bb1b3c37e53db82320d3c9a38142a7b306149ebc91510a325244284317850e0a343328316a7ab0894400488192922202451c94911454f4e36786f8a7a3091408753cf837607ca9e6c8cb12794f2e1218414a793091c20a53c7909224f29e2c6ab0d5a18da9e1c1c50f490c464008311044d4f06031866b08994efe12d879d0f2e0d8a9dec0e301be008a9ddc0110c3e032a9dcc62700320a2a9dbc8170c114ed683d91a703a6408a9d9c333066a2d7a9d4c8170bb604ec79c933127514ebe1f293aea7631e6c2f787d28a7f109429f53af8bb64e529d6c40901b64b929d5c255007e4e0430c80caa75308bc1f281ab03b94e9e2a8925aa4bb15642a8925ca747071406b822691fb203c9d18521120a241c4af8957122223f430482010af14e9640785db1e7208c448e81dd10c323144305395847a4e529d1c1b50f2a14842d353a18f3a0f6a9cfc5ff0b254e7636586c90c6d4e6e48a89479292251a79cc2310bb61822794d39b1e72075c0ec8f289e733d2c0e98f38a7373d0c79881d51f4d4e6624e84b520a14e5e85a92670a9e4a8a29fc71f0a7d4dee9bd8c4907c630e28f1d1bb2102153c8f1453f826214fa9cac8170c124e4e98a8410a7232ad41f28a8ea71f108c34d8636a71b189c00c828c87bb10141ee538b807e015c0415389802200640415387a6fa4e029c2c5ff0b2d4e0e1b18023057a070c1ef538180ae0a329bfc5fd0bfe14ea9bec6690cca20021a7c253069d4dee1f483ef1a754de617482f31fe14dde3ce83dca61f206c9875375884a14fa41dc90f10754b7e01e8199011105de0bb8088910f4b7c44343df880a0f7a9b9c4050f3a0f7a9b8c1bb03f14dbe34d80ad05910c662048318a6db4db480b900d05a640e280bd2b1059e405a9b6d00b20320b7481352c785ce4b1a9b5c31526d31b5c3698636a6cf4d9c9b49041093a41729b4d36726d2126c822536989424d9e827904d096240f29b2c4ad0956126492553639b2217246cc53618946127c932535f80664d7632284309197243c4654849921e21229adc4190966075497a930926b32334425c8b710954d5e30d861d0f514b4633592d0a6ab1b0c200832f019e0c1a9a9c0db02194d4640e8414a69f1b0c35186eea69b202c207534b9026143c3055349849210529a3c11110894d1699788191001225e21086010bfe1132088c94f112d042e08882130215042606e8108a68704c42a1438387fe0e0a989c3fb26254d061c392d0a67f010c065533d8146122a99dc1bd0372122a99cc5ff0d72008c0db8226a66f22e499ac95f110d4cce30581db2663244c42dc95710b54cbe3cc87970c6d4cb6124826981b6043a065c25504d1031e063800b01950a2e12b828aa657028c24652d184ae4b42994d1d9093a471a993d32724ae4c849235327a64e127c24e9056a64f4a2425a9048a64b1e6c2f787d4a64706b42d45321894a127481f531f8d860ca437844e58c02039c272531d8146123a98dc79f0a5e16f298cc23d26264c5e30593159182246648d8918a62708f420953118082048401143cf8f2a06d41e7530f8d922002986c5fd080a1e9c400530b8e7a1f4a0fec0db0492041a0fdc1fb041e07f2984c5590232050a983c64104c54c163ce8800a60723ec4af884ca6031ab42fc52ff8c3e186422452fd818207940f58226a5f7040406252f98f661cc2417c82f12761cc246ac8d5129e231a97bc8d5129e21b297ac649006e156421852f38aa2046c0a152f184620834304886312be2442977c14325db21c4423c92b108d4bae0b28753030e4ba63bc92e790aa246c4a552e58d9e0c623d2c79b0b79023605080c081170234004808a8dff108c3d246fb8df61fac37f47a58d3602b424641238f4a0f6a090c1230242089a272c6d909c94b8e2048316a19f180436c84e88fb30b7486747d78fae1f9c3ec52e18c02139296fc95f12594b764a788d491c324cc4704929894246d2479c171044d226e41788f2905720ac4944899905e226a43cc87912a2226296dc95110f1236632892688627102418948339066236243bc94f10ed4b6607b92d7922e210649988408d7305d40bc80228d6b1ae430d86b482db05dc0b9802282d705b40b58022882b100c20a52d58f3606f42de52d3819e0cac07a52d180c60a324a9c243082920e6455895f12a510461fd8410906f1b0c2828813019e08ec3058911122e20e441b8905108224c42d480f3094a1bba967c07b00fe008a966d2cb20160bc48ac52cb85ca0b8c1669016a5933fc487382df21894b1e17582d122d54b16108821903f14b0e21192c3244212d490252c3894a127c90752c18426086c0fc52bf8fde1f9c0dd83dca56f4adc5578993065e28da95bd2b7149e0cac4d152bd8936168456052bba5761b9437091a8a57746ac3739234a5731424280850b16d94ade196834313014ad63f787ed2567016c02f8226a5630bcc17482dd20154abe16e82e905de4312956c23d081d) (ReplayFast.packedGroup 6 0x528e05f9338a8cb06aca3254a180ce061aa4fc1b70372008aa4ec1bf044d51961f69464a937058c0c3535184924d42a4cc84110c9525e48388e6a92b19ec0398842a92706ec9b95491836e05240fb53d78c1a06269eb8188a8ef1b0c0678911122e4cd4420893126aa51dc079548f8fd21fc43ea548da046406c24d901ea9170adc8a65489893e46e2a43c7631001521623694838d8e133aa40c7a107ba1c6638c8800a8ff090ca3ec823082951ee3638306a8f3090c9b8547785be1bba419c83310cd51d6a3a84b3094646baa3ad1b5093e472aa39c1ab07ca077aa38c0f728df210448b8606a8db20d4a35c9110c0d51a62f088090c15519e0d594658f160f42a31c6930589404e1719012a8c308f440b860c91e717fc479545d90165172a2fc8230df9517620887bd125622ea468c8d1122d516e15b83d0a8b323fc2bd545780e203d2a2ac23b00e2514e30693d7030d4fbe40993ef2695514618983190da60b22a27c1ab289b077ca25c85b1226181aa24c8751199511e96b860ca88b4cd441f5443884e11b492354418f2a11b42d45405881e50140c3543f81aa1342a1ec5e1280150ee3d385c0a80308c4287833b016a4d2ca008917040e21040795439886a50de3ac81690af550d60408245020d50ce7fd9013059a4082a0ac6a1100e17a40d6878908da1ef4a0a85a892b71ef4430c86112b550c60da85a8887b202411885e10c16244c49588df10b6244447280bb0d5250b425f81df03c612f43df87e10f0e1e243c28207034e06a42ac872f12724b744358827090610f4268542f80ae0a2aa16c8090bba1aa4a15d3ef0c1550a60d1808aa84f06f42df54258d82133aa11c66b089550863c485a8a82b234c4ac5401846250524b2c23f029e07d2496c23b0d822436a0386ee90af1e2c4b286c3056e24b499a88ab28020c1a379c85712191bb637987dd0dd9507e1179418a83b1034a0dc8c112321832a0cc8150821505e06d92e2a82b4d2ca09d33103bd504606d93f8a62f205c98b8410a81f06ac0ef540da36a12ac811540b81460322a04c1df2662182a49bc8c3126d501e9fd860ca80b21544605403886a119aa00c20707a14ffe35b93d2a7fb4e8c04353fb923224d29fcc6cf25c54fde36c92e2a7eb036c043484381ea210c37853f3913623222d3c7890b4d4fc630493ef8f7a4fb64958912a7d74b5c07a53e9853a43929f3c4eb0c154f964608919276d4f8e4908910a76720d448853a380a6015411353879062219a96cc50f25b24d2a9c1c20d12494de607986ef1087210c49b536b8d9a139a9b0c0c10026020a9afc9270c2d4d763c49322a6b7034407a534f8d9a1bf29a6c5e10c114cce2a69074a64324c437753198d9e0c52459c8b312394c3e7c786451f094c2e12d93828623102418852fd80824bf241bc5c7106d0c5e12b831691fb1d4c47e530988124daa983c257270d4b4e1189332a02f0b9c80b52ad901e18224b2c807269d258e32592f892c30fec98c495f86624eca4aec5fd2745255e252936092ab12d49af47998f324c3a4a8c2ef26f1253e1fd934c929310649ae4941806e4d6a49dc24d260d24ce24b9320923700dc984490f90324c2a209c3fb08250c1e200830689071074241490b84724b4a1c2c3ff070909e6127827886071004181447f883a11fa1c0c3ff07010dfe1ff837e86131004184430588020c12131c24d04c50d461298350869b094c1a648c587f64ab2207c3fb081d10361fd840c886310642184525883e1492431c8c510c5230e46288c29167231445948a9918a22a2441c8c51105215e462885690872314421420d9236083242fc91b10bd238e48d88e291db246c47648d39236242a45bc91b11a5215648d8854800f22dc0034875916e21d244fc8b7113d20c6487883091eb243c47a409b9266026a498c933126123ae49988ea91a324cc468488d9266223247cc94911f123fe4a488fe919f2524467492b92ae2552483c957120d237e4ab88de915b255c456488592ae2212490c95f124120d64af8834920b257c48248fb92be23ea472c95f11c922ae4af88aa9143257c4504927925624ea45ac92b1169235e4a088d691272504449489192a22242435c94f10d5209e4a7882691df253c47747e592c21f92492c9650fc9248e4b187e4924325743f246179246185a48fc9210c2d21ae48f861690d3249c30b4867924a185a106c86904192196433820c90c721ac106483d90ca083241ac8630419026e41e809a800f20d400348319062001a416c82d000d20a64148006904f209c00343d187fa0f42240c41d0901149e20f8526a78717f49e153b7847a4eda9d5c2ad27554e8620293a08f4b17f43d2538b855a4e2a9c0c25727014e3e12c938ea6ef10149bb53418cd64d029a5c23b26954c4e40b9312a7c309249a9533b88464cea99ec42326794d0e38f9342a63b108c98e52f588324bd297fc05925fd0f3e1fe83cea657108c995531b8bfa4c6a972c40925c9048e2028122a5ab17bc96a431588120c5218dc409063513a630084e88587096416142c784b20b1a162c259058916e62fe85b88923108c248448b8846122a244c4230911138e30084e289c3180427044e78c02139a1c9c407072514ee212853a87c310141f043db880a0f6a1ecc40507b10a3612b828c8513095c144428f84ae0a3a164c2590591)) (q (ReplayFast.packedGroup 6 0xe543f387ed251e554c0de81bb03d24cb46a582c909d6186c99f8c852a5217246c94c858bba50b48f382e12229320ea54877b10421a8c3548d9698ff319c6a685e128ce06aca664c039012325460a8cc50bc21a8c4ad477b849210543f687e728fa036c1bf954f07520e5463f8821101208dc13580b126a2100c64380090076010c14686b5265a188c275860d122a228caa3877b185a322469483f50d5248d48d582a51f551dee11b88090c1a245c498891311be24544a388510ef6320c60186a50bba0fd425f923508be3eaa3bdc17f0cf21dec3bc8c850fc617ec2fc86e90de253643d9829f21e9321e1bf80a118fe0322642c77b0ef232143f186e8990b1ecc3d8922e98ff208440482370492036c1bf80a12a9e0c3413583a904b202c420180bf082a51f41ca87e70fda18d49689553265a13ac30689151222244c4518947120a237caa38d2d251e06940db81bd037607949b782c909d2186c315933f06c60de4391877b0cf2321c63f8c83190a1724a20528f8c6a1fb43f392b5044e0a34a5a928e9a5b1fb43f38d290d52177425e846b09d234ac2368d2d037a170495a812b00452086aa88820aaaf1834aaad54711522472aa9c63504b2015c9c080230c4606dc16494b5044d55469a88813101e0eb4a548dac9043092406d954f04d60e54410554f863255363f5841490430ea41bf80a104b2036c12484150fce1fac18c863510424cb401d80572702008c31182c9037e32361ac83dc90430ea41248415104251f41bf9351020213ac6468cc91b5a0cd433d954c991b08dc30689151146551c6468d31066a19f4aa6c0751f194c4605082592621552e05080c898b7142427a8c5aaa9308c40d685cb2827504c304437f87520dfaaa3c1630eaa0e12aa2d54505e20bac8725545a04a0b947fe5543a22e47ac171905ea96b096415e94b507b954164a181ab07da1e2ca825541a6de09642e080a903820b243168022aa7f19dc664553d8d461efaa9dc17b0b1154e62e48b92aa6f1e24a155535846e061aa92c7530eed548e0b1951ea51f188c164412fa6ce255c92584b5251d04ae097812b044d54763c5942c98cb14a42cd4bbd8bba177c2e38c64970b54b43528bfc86ff548c0fe80db26921fac18c805710461fb43f388030492547403393e109d64d4420183ab072a4e04311837f046e54d4305891510a253645de9533170a54925dec5f917795366a6c81c7044e05740c354d9a6de0b2400d80a912ba53642e04bbd81b60c649c0862325a2015c5de553581b60c649c0862325a2015c2e18bbd977a54d21bfc0db06324e04311837f0b86549c7f4cfe90bba17845c44fe997c6177c5c94bbd81b60af45de822707ba04a41b383692a5605f21bfc0db06324e0431192d127561ad402b826b09d654d415e8b85177a089c1ee812906d205f47f4815d06fd3fa67f481352a5716042b84bbd838e123c8594b85837654ca1bfc6b50bf2071c1ee83470c0a2454451837f170a2ef41fa952a9fd3022401e8fe8aa6b4dbc859c4e90a253fa68468fe905e642caa99c15703e554c619a91eaaa5754aca968bfd2a5f1a945f1552d8d521a8c5ef552ba07243dc17191aa97ff2fec5d08bff178a1a8c19a83eb235554a66cb8d4117c2366c351878b07d608dca15552783f24dc4a92c1b90591548e9a48821075616725c8cb9107ea2ffa631c5dd0bbe175c63155218016004c044551f901e514e11b9452aa3b4b8c18986d707520e549c0551b8012004c0645519880a06ec113551783760f7aa8ac7e70df9544e038949aaa23204c35187890b921ef2a5dc2c70da252ea6a2c5011a894d3e36c80e709cd35166a2934eaa1f0b5c71b550ba1ae406416b914ca9a305a4a6848bb856e0f8c3ca81b5081a0f4445688baa69f14246cb53378142360e34982c69a8b13ac40d934f2a064f7c120881b09d64f74a8586ab2a1a524c6a285011b0633dc6ad823d0d8e035415b83e3063e1034183d337060d543616380a501420432a85c4eb0df5351627a8d44aa1313d46b0550789ea3402a82c8ab07a1540e280850b16dd54062848da39b2e13bc6d154cda99a077a990c5e90d42201c118850528d24c84a1554ff81a208b427e94fda8d253ee96b80f2a6f3204c11d9378a933526407954f98476511ea2380f4a9ef00ec06053b382ca4ecc30654d78db2535aa7ac31304420e4aa79c071030d53c610283d0a9df1e243de54ed8bc2177462a54eb807a0212a74c4cf29cf23ac48b54e58bb208dca7154c98bb25322a71c60927da1eeaa70c0d1019e3402a6fc5430ae150ae404942aa9bb4ef418c54db884a108c2dd54d98a5205f2a6bc0e7063153560dd81f6a9a7082407a54d18eb20e0aa65c4e526de4fdaa2cd4cb030d23a6a2c88e8a99f07041134d4b8f161e246a554cd90be22c24adc1ab0f16256c0ef54cb90a220f2a64c6a30676143c404934b27de4c8648b87e12641531e026865d270d531610d85be923f20ac48f53f781ce4fdaa40c4052901530e01e94c1a746008aa5fd3ed0c1152f610d810ea9771a6c97054b980c252de2c2866708950626118813b03123ce298bc23d262d52d60948022a6534ca48d854b38c360b1aa58d0cd05de461a483c907122552be06880f2a6f31b040689378a95b23ec488860ca9570a0c1ae8022a953208c9a454a7836e06e496754a5817a) (q (ReplayFast.packedGroup 6 0x25e38285510236107c6e6824f07f221b4439887111de212449385250a4e4bcc0a0872f0e621d4c0b287890baa06b411588050ef24bac4a5804d11a6083441380970b5137a62a8870525f1376616a8e749b670b347484715880a1024ac346f386ce565c3798de90e2a36be22f8db28e2b00ec22d84511c4e37e471046f3ab2e00e420c8dcd0cba0a5c734824f127621b443988711092232c49387150ab24bd422f845b08a236bc3798dd91e163bbc01d8df9820201640d180848de723bc08d870525e6050443585250a4e1cc4115816508e61e242e993230de6061a6d7c8ef1b9a093c7018daf1c0237e408d870500b221ac29285270ae611cc22384d31bf91c5638a83691c111c5601c8dcd052e24ec43988491e0e39647348405080e39ec745811b0a9e1c540a1845f06c6072c6de845b001a006c06181011cf13c1e01c8dcd052e24ec7348f0706d23c62783c8731092373432e8405080e046c2a7814308be072c22d8f0706c6003400d80c306d237940808f0e9e0f1c0438a84191b9a093c43688ef10d6149c343868b0b3e3c9cab98f06ab2f37d472c9596ab37565cabcc40508121a4cac355758b42120245dc31f11753b7e190833719cd3b3e08d81409d2f18ac1654e578ad61672720c76f0e5d373672b8dcd1c8137462b193749b9b3b7c6e895791d9e3a5c6e64dd19d2e374277cc00901953bd6202840708120b14aba82c29dbf3b7cabc8ef52b3a3a5e156952e9c83395c77c8e411d2e566aacec4531bbd566e74f9561059a3a0aaccc6230d5d3746abc845108be374275fc6dd0d653a5e72b8e411d2e3a4c1708eba9d2f55e42288ebf1d2d565e73a82d51d75565630c86230d65564e2028407024a0d8aac8c03d03320212ac7c1652a4a4b9e97381849c8355e471e8e411c9d56361a1832f19c5562e348932aab1307c40ad4f1f8c461ada75fc2e11d7d373622c8dcc9df33be478f8e4eab0f02841654f1f9e3e0b9474f4ef9ab0e562477c8ee305ca3a4a77cd5792b16114477c558baaf25634203840900ae0a3c311958aab1b11446e8558b880a102417282d9058a39b2ac4d5791c7a39062288e40ab0f55e422c845f1d9d561634d80ad0595560e015893aab0321240a1557f8c46123241bc1b50f2a20daabec64b04c555ee06a820caaf3101c20495778cd6018c14755758c46004c14755738d224c72ab8c0852adf004c061556d8ede1672ab5c4d30dfd55a62d6931caacf15f4ab2c0590895558e2b585fa9cd310142038e5d82621c7c1b14e59880a1024aae4e579cb239747349561059e395aab0c4050812518a734ce5d05d239a2aafc3c106a15566aac8262aabb0284161555b8e1a047c29255598e5e554e4938870aaa31c1c3975531a5ae300aa97c407081254b602b8286a6d714449b5552987fa1e2c49054e9914222e2a71d0c908a2432a29cc625089214e238ec25904ae0c5229cc5390b111c6638e8718a9b3142c5a354cd8f161ef241bc32f106d52d63a98774a95f1b0c286832f0de1520e06a9482a8cf226c30b53e78fd21fe437c532d8ea605942bd528f84760344a74860c9203034448088fb11d6244426887dd1805364e0e387a70b79353640494e29a97035c06c8022837306e40db81a980fa01e401140b3816606a40ef4c87901217243054c858b8e11b427792849907205c6014c7f847613f4a574c038476142c3064b97863251443f5895297230fd415b94669363092406d837f2a9a4b8a4d7c5e103bd256e0b288218ea615e221ec8a3115d0dfe12483ad2952036c1bf80a12a9e0ea40589351087a0eac1ca88210462256c5d18b9f136226bc40485e117221dec5cb83f5190e00240128043051a2e6c35a920f0cae1414a16923521ee18fc3c28787127621d44344b918d422e6a4adc3ab075a10f49a8895b17221a8ca974bffa386114c8db4bf7868e1c8c1bc4b9187560eb4a54843d26a254b45fe495b904208c40e58395075609241d6843d2952036c1bf80a12a9e0ea4058935117222fec5fe880f0bc21dec5e183f5190e00ec02186b51a96256c15090f6972320841d583ad087a52a49a886b5039654c433c8b91066a46aa410c395075609241d6843d2952036c1bf954f07524d4441084150142036c124840317ee2e4c5fe80bf17c61ad494781bd03d21a9419a8bf90b8e479a5fbc0a10492100c5fb8b8f1a9a1a845c44bf78fda1f9c05080db017e1ad49479553037a06ec0f482c917fe186c99f952d12b619e45e18bf707d61724918495ba3d63f7414f911690430e541d58249075a10f4a5480db06fe0284aa783a926a2100c5d18b9f170202fc5cd86b5082a1774350928f037607a45cb83eb24611dee1f6895a887b52a43bd8821046e092406d837f0142553c1d482b50162320c642843d0592188c30d8693267e4cb41fa8c031b2631fa996cc67182a364e19a90e723d60e5415193811f1d10f66428c8329521dec41082370492036c1bf954f07524d441ca94ed014210f46338c151a9b0cd46a5c0c90d6a00ec0218d2da1ce3e3c15191ea887b202405080b107ea321c012803b00861ad499690f7241e48d47d584eb049a193420c82a3087a32ba643c6350492105412c80db08064a3c0d281bf03be008c42d805712264f9c9964c85990652a43bd8821046e05fc12480db06fe0284aa783a926a2100c05f86b5082a) (ReplayFast.packedGroup 6 0x18045854bad8ab2153c7928edb1e2d2e762ff86011b42363c2778b0b8a263c321bfc8130a1e4d2c194d3fb0de103b62ff87fd0fda03b45ed8bf481db17fc0768b9d0ffa0894750834106520cfc5858bad179a0dfc97140ed8ffa1fb40768bdb8df218042ff8be70bfa2fcc75d8bda81db3a842ff87fd044a2fd47838e0501da37841578319175a0cb41d48bcc9e0f18042ff8be70bfa2fcc99e8bdb97b611b478240ed816208942ff821700ce041c0768b0a9ddf1f342f94ec38bfe17f47614db19b62381276dc71326fd3b2e0f985f49d87049c29e4ec1884a4d0a6f7cdfb278237ba75dc5fd0c023ace34884889d6301642234db18bfe18042288dfb08be111c02c8db09d5320243df4ea78ea605944088413117a214447f8947030e15ec22c87789d0f1e9c0e383de9cff51d4a464e7b80c6508a73ac5d90e524ab49cd8776971b54e45c64e6f90364c12734d34706a137460958dd09cab025425195749ca70b5c7be4e4f8c2a149a47ac8f51139391628f85c31c89392e0e992f29c931e6c2dc4e458b7216842518d869c7b1a4c3594e398d221232719c2c71c3b188c1454e198d36123a70ac59d1b66207c4004e0d8342064c1134e0b8be606f42fd4df98be617ec6f6c1bd0b81376607585149b6716743af85949a930efc1644d478546560a23fc0950d0a11fa68bc459221132461c3828c986b0ec42ce4829a5b620a25e2c069028111fe252847e912723dc43dc84b02810d363a287d085ff02ac05683de84e71daca9d41cf8c361864269844900261232069c89310f5026e08980970136073c1bc8df9186a193401c854501a638641a6811910da21cc47788491196050c21885450ac615ac7608bc51d85034e01c864d01a621cc424886d10ea30d417f8747022210642a28409080604640a181d70ad6158c788870d06a20d3c1e083ed07ca39fc1398cea986b193401c8e151d4e034c4398849186a075c6484c9586a2246c1f68730992315ac7594c358a8a050c08d85631d612f162e98476823b04743bb48659242250c3bc41cf8136044c04b8df51c3a00d475d886501a6191c0e78ee290cb3aec7548e1d023200d42a288731092050c0eb8edb0ad60de238ac64b0e0e098c1a7811110d91bce15d82b904df093c1378271270d15a64a3885c88ef047c38685268137044c04d8df308ee3964738447788ee0b647654567aaf6249223bd5791b6639c21a6cdcd04c60a4c748409b8226026c37942739b9a093c202840904ea09cc43488270d02023c165409b8226025c04d834c87f3396473a434d839e0bbc77141cfaaf2376204dc37901360b5472c8e6e8137026c0e782ff85aa396470641cf85aa15542a781ce83a30ebc2ce41cf85de39647438e7b1cfe193c38987cd0efe1d2a069cdcd04c60a4c16a80d28137193401c8dcd05fe0b5404d82630526034e72c8e6c8137046420c8dcd049e0fe42038409080621b443988491196050c21881d1039e075c1a683e51a3e338c1be834b04ea09cc435882708ee034c04d8864869b3734127840507f2101c20484031a2e335c69b837d04e609b44138c9101a60ec46a3881125e10bfe6e684050812396470683c119ae0be4708411d91862532089c0971c7a37b471c85671c1639141ba8e55192a1c1c32480411c761fdc20287ef07821c54089811d023e39242b48731127204441a682ff03e2055c3e98d4885ff38ec1e085651b9a1014204840319ae34dc0ad8c3505f20bfc117817f07662f122b4c40508061ed472581f10ad230d41f98d368e2b0f043838351022224e438a4c95808215142a685531c92392c093819b2b111c5639887ab0f6a392c0f88e4e8acf38ec71c8215043a04d408c803706f232540e581f71dde05fc1d9813d108a044438a8e530ace39647248e330e1a557a38ac7cd0e29394e73487158e2a394a777c77f1cad3a2e1a8889f10d139a601b81192af2193c719874b07821c0438983511c9222742a79580992b38ec73485551d16392a5e2cdcd080a0fe4201837d04da08344608c95075e2efc7778bc4992b10142018c8f192a3bbe40884129d17396471983c105ba393c3e68e529cd338ec20284031cb238cc1e08e4f0e8e30d41f78d369c9f10142018e4f18760fc46174e4f880a100c1f783f51a791c5672c82dd1c65025e04b83650e2a0da472a4715812e0d946f687151c8b39647194de991964bd238ac0971cd20d9472487051d1637b471e854d0e2a564c7058405080e0d8c0068113003600dc7228de91ca655cc2cf852711ee212c7774de9812e39a41b28e491d1637b471e87152b26382c202840706c60034089801b1e0e37a471d4e459c9215343828f070e621fdc10e8e450b821a2c72787ab006e211c44d81430a4e072c2ea85f91c95393e20c8dcd049e185c32e8e4e9e0f00dc2a6893d10923bbe0a18ee78396032238ace3b0c561c5471982cf1c6d3a2e74586490c863b8c766d5611d263aec1678e749d17025c77386451dde3c9cab08ecd1d4a0b3c7454eef8c7e0db47274ee79c7a0db47734097812e19343238df52b363b8a73cc01b001a0312713c0130189388601d95709c13003400d80c29c074fcc2924e01803603226fec76f0b3537e66f986f385c237c204bd59706ce1bcc6fc8e2d007239a41b48f151e46025c1314df99b9a0a4c6f88dcd0526396473682d51d21)))) (q (q (ReplayFast.packedGroup 6 0xe471783711ca1235e5d68ef689034e6c3bc40059e4a192421888c9124e233442585ff0bfa001478b842526863adc38384811e36224c717891b0bc21cc2240cf251192249c466884b0c9212043d585610bfe17f421293431d6e3b0c2fb8e2f0396246a240cf250bfe17f421293431d6e0516383873081db059411b880927b21822002cf250c9210c438288c9124e000c0bf85ff1b49000e5858f05028a1a14770849d01da3c6c5ed8f170b42151c00088d71e4a1c1429380050006120446a894891af2f6c78b80ed1e362c2c78285a11dc2151c0a2800108ee3adc4b2836f1c5d000624e868511e2226c46b88c9090200044a449659dc203b478d8bdb1e2e151c5858f05028a127401b811b12c92f6e0768f1b028a2c2c7828ee1093a17fc2fe842526863adc4498e2f006e155408c896590f62522449c5651d8503b644988cd10963b844b28e2f006e03b42a28ece975b17fc30093c1088e399c024824f000d25962b680ec912f016444b489381da15140a28ee116163c1424e8949006e15b47174523809a209a09fc5590a9a2f9471740ed828a2c2c7828ee1093a1a7407687f50fda17f42f985f50396224c70281f11c5e1f4401b8bad1db625246c38f17119a148c425813e912705141798ec8885317fc3008eb0828b3b8421481450a8a2c2c78285630ade15ac78b8e2f1e36046c01b849b0b42259421886111126149a4b2c1450852158c78b856f1c5e00dc08d854510f510a60a289651e3615b421449f9905e2322214c9651e3605142b08f21085238147928e2f12ca3c6c770814516163c142ff86011e2e046c4fc84931e1a14540808de117b6114c3d58ef7088a2e3630c8f1e93f33b8401b8f25028a151443d92f492cb3b842e1814516163c145c6849b02a23b8479285450bfe17f47178571006e4bd42129343119a3adc4258119028105162ff85fd028a3c5c21293431d8614f49bf8edb1d6e38bc00a86250e023c9444b8ef712823c6c2ab8b0b1e0a03b43008ee1093610d46be49418bfa3c1c2f985f51dc21eac0e586490e624f1c48d4145885238142fe89651e4a1c144a08f1b0be617d477087ab039607c4324854d1c5e00dc5f98144928325947928b0b1e0a16842a4894092cb3c844fc89651e3527e62fe8eee92cb2c2c78285a11282151c770494196163c142fe8d8709363b82214cf2116163c142fe842912823c6c2518ee112ca3b6c78b85a10a8e361a4b2c9650ac63c5a4b2c9410ade3c6c5858f050b422e34058821f12ca15147708033012a107407685ff0bfa180471781d5023627e462c813f108a10d44138ef70092111a4a0c7cd0ad615da214cf2512823c6c2148dfd1d813c3e24f84309d833b0c78b870516163c145c685fd1dc2127c01986490a9a10c446489270e621eac0a685f69bfb15b4214cf0f1c5e3b046fe84289e1f02c4785c217043e17f47654f078ab23b82767c5611d9e3c5a760cb0b1e0a127c7704dfd83a63b224a0c94100663b824a0cf25171a25046fe8f1702a23b0a6fecb8d02a22c2c7828f251dc2154c3fa8e44928338bc770855703aa2c2c78284a312824bd475b88cd1b3a212c78b811b027d21ee43d88cc8aef17f42f945758bfa1804056869b0921132e2bb8575099613249c14be59d863c5a214c5450ada15842b58e2f1dc23c5c792803725ea046c2144b8d8bfa2e345f287ab0bf2072c2f985450bfe15b42b0856b1c5e3b8478b8f25006e192408d8705027e212449e8da59c82166a5f2cbe51e4236946fe8be5171a1fd43f68be31d4315ac3e84dfd97ca2e3407687f50fda17f42f98dfd17ba2f642908f1726fe3a1638987d09bfb3c846d2cee1173a12747824da189de13ec5ef4cf197ae14145f44bf18fba182a5f6c9470ef12f965f88b8d0bfa2f945fc87cd1e4a15b47708ec317da153478b4be59d763c145f88b8d0ada03b43008ec317ca148478b4bf18bfa180475d8f0517e22fe45f5846d17c52fc67178ebb1e0a2e342fe86010f9a3c945f88ee10ab22fb45f2cbd908da2f925f8cf25171a2f6e2a285611dc23c5c01b864902361c146784b8d97e23c6c2fe8bdb171a085c10f837503ed2fc66d08e2f1e4a3c6c2fe8bdb171a055c7618ec91e2e1ed42a48bf09b433c6c2fe8bdb171a085c10f813503ed367e2ff8dfc9b3b17fc2fe8ec09aff17fc2fe8601088a111c311801309212f6e3fa87ed17b61f4a678c14117e74f1c3984be782ae07da5c6cb8d0b9617845fc4bdb8bfe1d1c39f859696e71d1c3fa87ed0fa52c2e2fe8601267a1bfc75d8e051d0a0b7c7904ae581aa51ea566cec10ae111c6194860a88534d6409f40ed961603b43fe87ed16e61bf42148ee117ce3a842ff87fd044a180423881011bc2114c77b93c1088e399c18c801319e2360c17c8e8488e33a8470282e71d9110a65ed8f0508e23b8430085ff0bfa367c2e38f1b08ea11cc566841d093e124c7028f0d02023784229802d0852109c77b8bf31b3911c65ed8f05083a17fc2fe860108da11c42378ae509de3c34770849f093610a4213842b1c0a3c6c6d281011bc2114c77b8bf3833615ac2b08447088a38bc7928f170092195c08d8705270d2f9e3fe87ed0df12f6e5ce8ee096e718045b985151e192e762fe8601267a3aec70284b51e412dce2ff8601173a2da42778b72973b17fc30084fd0a0e35fa585cb9d0a12) (ReplayFast.packedGroup 6 0x12849024e558d3602b42f7848e9ca31bf415986cb051d393e36886369c9b0cbc067850f29f64d2a4b0c81712c1391e19c941e8b6b02ac2da848e92bb028416441a9848a25740d48e458bfa533a721c1ad1c81077611881dc990f08ec27e8c869c8308c40ef422f845e51ca71ac80f2a4938c646193129c57125c2618d809c5300d446b434f8e0e0d3a712c80f046e52b44ad4e1b8b922f8a702c8ef0a4937be1a080f492cb25946fb4dbb806a4bbc1314b0b8c022c2a659ccb309f632e26a4c80f2a912f6e329933e927f0ab40434893912600c244bc5a11c9e3952449c4511cbd1c5615880888c2b11442fb46138bfe1dfc0d185968bef11646e7414183e61f442fb4031828236ec22f85ff0c0200c20a0c4290282390c3098eed0c2a04046f782e31d31185621486131dda180428a414188520502309c42909d6235476841419cc2050430c82ad007e032a0a0c1410c2a184a338c54f1e1d19be088825310d60d443408d488283225c7308e1b028219bc7214141912604641bd8e61055e015c2ff85fd0c8200d474c82a104c61c544368873127e044442486710e021c347128edb0a861514006814102fe022244dc4f51969224e7308bdb004d185644b8e2a8c2717fc3008e288c1f226c32d865d0c26183c2a285590a9e24fc76d8e248c1f196c32e860f127e1dfc30a467186f60e1c7568119069d185632d865d08be00cc6dd460f8c2600dc32d865d0cae17fc300860f0c2a117c2228dbb0cdf39840d182b1007e2eb2309c65b0cba37f401386151126381401c8e25127e1534307c60f0c2619bc33895589c5f554c1314e2b9cc20abc02b8c909c533ab49e08e5a9c4b17fc3008e6527823bc2711c5ff0c0211126ddc5ff0c02374c9e08dba9bdf17fc3008dee9c370abc9c04e138c56187435b46158bfe180430a4e0f81420b1a702c77f033615bc9c24027804e000a6fec0030e56009a6f0c1f10bfa15b42fa472b8e5600140f885fd1bc217d26f5c225042e043a6f0c56d0e55375e3e885f89b631be42894005800a2e726d2c23b25b12e766d88df68e57001410b821f06e237ac02181f71c3603240508e0f059e384a2bac157018d158e2b18eda800b001475d8dd70e5600142ba82df1c1d1cae6eb8da5000a1cac2ba82df1c691cae0018dd7000a1cac2ba8dfd0ada2e74228845f1afe374a395c0030c7615d46f082df1d0239dc20c88931cfa151c4aa88c9124e3814382872a9c0b15d41bb8e8c8e571ec43954de1800615d46f08dfd85be39da6f0c76f0bfe114422f8d7f0b3606646e94dd7800600146bf8efb08a23b926d2c0050aea369417882d71d11369675d80048e83144c76a44758ada2e72002c00508ea15b43a04d9f8a263bfa6bec11f06a1317e3aa892091e31a4c16448d588be114422d8eed0852375a30ac65d0cb638c49e08e4288ef08f440b836ba7ca104a019c5ff0346166a002c003000a009e70f80271c4610a422f8db4804f114470f400591e211dc0018893004e106431f80330966001430a8f011e12151c3828431118e2354435824d04a6391c1b58eae91ab17fc300865d0cb6398c9e08eea8c2b000c31f88d508be185246ac4b30066151c72a88d50861185600188930c2900164788477004e000c449800508be18566ed842908a23bc2002c8f108ee009c00180050c2a316622f8dd48c2b11dc0028f0911e2009c0018615096600cc31f8547086223244938c58800b23c423b8027096600cc001863f0a8e10c446388ef000a317c1b38eb898bf185423b88f1004e151c2598033000618fc21888c9124e1cbc0cd8d9e98b31cbc0cc8d9e804f009c769489b8bfe180432e865b0063397c9e08ed0804f3ba44498ed70a92000c04a80271da211646e78bdb1cbe093c02883671d56226c01883711c7d009e4498ed7012a17fc30093c1088e397c0248059049e373c013889b06ce3aaa44dc41d000a047c44d4bdb807a065c1578bad80ae022249fc5ff0c0239ac9e08efc91e323c44498f1291e33c0c23b88f100063c7449f8edd093e18f42a284311192249c3828e4100063b742ff845f0b3606646ee493f80663b72478c003173a3b7422f8ddc8e83066c4784477800611dc3a0893f06ee39341768ec4927f24fc3fa8bad17b63b6c5ce8be588be376a5edc5471c892eb62518edb01621fd410b821f0bfa3b5c2d08e450bb607e46284b9d8bfe06642ca496585c63a524a0d3fb0ddd24fe76d80b11e023c0c76984b30a8e085c10f85fd1b0e172c0fc8c4e8e833b6c0588217043e17f47158e2503ea38a42d0874118be151c70f47419c4a38ac76d8e290fea176c72244778ade11d670d82e71c2500162d08476800700144b280030bfe05fc3a0859a827f17f4300933c800b17fc2fe8f25000a3b845ce86491e0a126c24f8f1b1c0a11d409f85f50be6072c0f887ab1c5e00dc46b8f17084a4d0c9bf8eb70e02250246bc70517e64bca23acee1000a2e74782849b1e363c94324800302fe17fc2a285611e2e1c146d28bdb1c5e3b840028b9d1e0a126c78d8bad1bc2158478b811b1e4a1c140168545083224e449f88ef0a4e11d422988d697b73b840028b9d1e0a126c2b68f1a975b3b840028b9d1e0a124c7868601093e3814585c1010a2900160028ee09137226c4164965800605fc478c5ff0b29001679280050a8a04fa002c005006e)) (q (ReplayFast.packedGroup 6 0x5102a55c0a1062552369ec860ca90b10d42bd547b847a4f8aa3bc221020d51ce06e86daa8d3116422f9242a8ab4edc98a88c4a7c7205ca0d88c49e0b1e549f1449183564b4a17fc2ff09223c12a20c4810c191246248865305d243d2a1ec4d50dfd12461748490a8471d543bc541f86ce07ca248c49121e94f5e0e385c0a78f0cdc1998ca29bd31b6428944918c360dc417582e905a640dc91b920d211e45a44ae8365077e47cc24887070232487c1a8849d1bd14ece0dd83dc9e0b0bfc7828653222d3c1617f8f0504ce445a9c5c4d90a254d1e3aa86e90ef24d0e4a3892ea32309048afc513021d446e06d83129e0b1fcc3f587d105fe48d430f861b059e3c149bc911b21a602844ae92db058e430c36c830f268646441e98359268e457c198938aa68f0b3c869937901424f2c4d894f71ec20a649a3538b8ffe1ff4651895f05323d8401d80ff29814d0e16790d326f202843ff87f30ffa1fac19c833b066a4d0c9e581bb19321bfc5928ca719360f7488680bf04821ed42368227222a328435c85c10bda14fa782c2cf05ce186c9c5905f231a0cd49d9895c9c57245c49886e89bd337a444e444d998a0ce465242ff8c361ffc17f8f050dc60ba416993c726f2431c05082c70db20c3437f82b321da41c422690ef1c5643aa9e3c26705fd43f606d8241021d3fe67fc90fd094a3fd27fcc4b5093a3fe2782c2ff0c361ffc9e3865321ee4de416790d301420b1c36c830d056641c42268f0522214f1e17f82670ca94e6e09483dca6d7028406252eb8eaa228497552fb80260212977c20f0436041a7b2c3df2a2e070c06442ff9eca4bbc37182ff05360ba416990bb25b6431a17fc61b195a4de417482d321d2431c24e84a912ba43b417f90eea5df3d9430d90f725f64bbc3738cad26f20b3c86980a1058e440c36c84930dfe443297dd0f70536430c96d82cf21a54bbe7b2911121ee4de416790d30142440c838845f1ec141c608090098076031217fc7f309aa0bfc2465005848207ca7b2c7f30fd6194c3e88f650dce40149e0829b054a41c41749008a0e30cc41998d5926922db2804c61b0c3212a425784971f3a44bc815939b240940167b286e70fe61fac32987d106e2186c802938b05360a9417382cf06ca464480482cf0c36186496d90171efa45dc838942f09261b649959182a00b116c9074f65a6d60ba49b586e30fe61fac32987d105d60b4c9e0829b054a4bbc8988f65200a447c01f80a125f54bbe96d8dd126da4bbc7b753c1995a1aa466352ef8fe61ff43f592eea73750bc36c932aa6d71fcc3f586530fa2186c9b582e7059e4e2c19a829b054a0d948c8939b201340244ae9122a7370b3c3f987fd0fd64b6c6e8901725de3df29c5c7eb27164e6c9d9c36523214e6e3f987eb268606ec983538ba716331c1f58c92a7170ce49a193cb194e0fac647536ba452483c22f845126d63eaa9c1c059089146463f987eb07ba083c0dd841522be0cc46bc83f5188d457e66383f1194541c6838919122ee457c97a87070232231c466811110960d441f4891aa6ff1c1c08c8350a6f34de417482e71ffd4de67f982eb21ed4dae90c84d925fd4b6e30d861925b54d1e66383f518254d0e19c833b264610541248b2f07ea2c4a991cca707ea301a983c36507b94c161208106a5f304641a752ef9e4a04041cc938aa5d7250c3bb44918fe60bfc1ed83dd058e071c36c8490a5b70c3414592d980260b1a8b3c0a9058d37466e882e9059e461a6e8d22905a6459a46bc55111ad158e2b18dd0a5ab08dc9eb529f8fe65452947c237276549de12d94aaa4770ceca3b4671806e19c273ac8051ce945062e49536920313e4480513f89fa4a3a882d5452a853f0e403953c9f8313fc9bc49af846226ba7d9c80929c93ebe119951290af0fac42b4f278a165152792d52f260d3c0e1908f029d03117474049cd84622732726c23b1c99390e2e58e429e4700d41314e6f880a39ba725c02f1c953c86200957a9e3f0354a424f1d836a510278dc3f52879391e1f78e469e3308c4a34495588322552462c81711891cae09a872a9e2f03749b54f15903a4f22733c5fd25a9224e4498e669e27461417c91449e230b8416691689e1f083c10d810c9e1b196c32e913e9e132a642768a949e0f0b8416691669e0b115422d90fa9e070c744bc4f01801e00449ce4e298aa238a2226c6210c3e186401d80590192031422680ff01f24ce277fc5ad091d3beea2882c29dc317b47704ef78eaa0e0a777c0a1013a4b8a776c60b29ce1342770c5291d9d3b6e00d800d020607bc0614ecf837a16f2764c0752a693b163fc87f30e424e72761c061088d14e600a81750a71124634a84909d73198c2244eb780ba089a5b2c5010a1613d45b24eaf81a213f42664e89848203641134e7d9d6e39f474484591d5d39f675b8e7d1f6611547dc4eb79d6e3ae2760c2b101153ade7448eb71d5d3ae673e8fae9d6f3a24230923a9d5f3a0492a4e8988ba3a22756c45108b6441274cce9908a2113c94f4e99a502116c93b4e8d8cba09e2744c45f08a649ca740c46108ae490273ece7d1f9a11447e04e7d88b6113c7e14e6b88be114c8a04e6586ce07da731c37103ed39866e682950526370272fc60101ba089a72dc257084219ac99749cd8b9618224e5c9cb139a18da250c4a10962127490e44a1a416) (q (ReplayFast.packedGroup 6 0x10d43a9857a985b2eec61683ef2981555e11b9556abdf204c30655b99026181248fc46f123d4d1e4069346a94b4d7c39852758c42187ca52513385fe342c32882b304fa1b6475c90578a2639f2685cc791dbe186417f864f0c361b6c32882b31a16415c26c86b524ea0a3c02f83b10fe61fac3fc9132a1f7117c22c90faab4f3d7487f845f221d564eb019604a0af0bfc32890570565342e06e87ff0fe61fac1d182451a1650d293ac7f30fd61fe41d2838d226757243e94d0b851e342c35a50578c32569a685c0090026017c0648e5f03d21f4a5e6c6772c010bfe310913307520bfc31095b885ff186482b86212b2644ccaf786d92706036c03f80811a160bfc16682e50c3e186c3ff87fd020203fcb0680a112ba4b3c0df82270d720b945e68be917ea10d493f927508b6490a5e6c33917922f3427b843524e958368c6960d22fd57be31091332b26415c0408d0b2bd70ea4a02d4052bab0c8c19c8ba4a80b2f4418f8bb0a73713d4a3d5057abaa188417f913320ae0974159505785ca0b34a025047807210c2685c6191a161b6431082ff2266564c17282cd05c657ac9c1939b20be411c22a8de920ad4e6e157911b01b6188430f861b0ffe1fcc3fe80ff0142257496781bf2736089aaf5c25d0566501618695ee9a17188489983a90c4244ccaea80672b26186c30c86db01ba57ac17f82cd05ca0b843ff87fd2c1e4b2c16282c70386342c2758105044e0574a8f9405076235da685c62105fe44ccac982e105ca0b3430d86190db65754b0792cb058e02b417182c5038601ec06e87f3021a415c2718241089614042be85c11a160c7c6ac560f8c36383c8b555d58c420bfc17182cd05ca0974ac991330c36186415995ef1c1e042ca9b95d4abdf18647be918d08b257bc8bf9537230d583622a9186ac1704840be560987a6089aaf5c62122660ec431082ff22660ea411b881306720b9412e85092c0a1834b01891510a257ac15980672a6a581e0b183970cee3492af5c6d9059a0b9412e82af0a2657aab02c2370d761424b00560386720c8c33b8ce8ac03204c715860cabff178c3df55fd8e921952afdc81728a557e60968226abef204c2849452a80b205ca024c6598ca1672aefc49d1291569ead38e7cab270bfcac995dea0233cb48088459202957d601c8262abe722dc49a55f1a31a45dc228917eabc3417caf090449f9f3f3c94e845924e9575682f8f3d08b2411aac9d5d52b2557be230918cabdb142c40795e4abd70acc18691870dce46329a3c677268d57a67ee926908a649faac9cedf0db2145c17f95e91dbe0b8417286d92b2648a2af4cedf0db20bfc17282e106720cec5ab84f70a2e48a2af3d18d1efa117c8bb55e584761834af1d2d701dd575e4508384a26744ccadcd5df05fd4b6e289810a8353187c30e87ff0ffa1fe40b881a90b1216340958540a26744cc0f195d6a2670bfcaeb95e318f2036c36c82cd05ca0b848b592db014244cc14995b9019200ec8af55b9820648a444d83392b71578eaeb8c7901b60bfc16682e505c2187c12080bd017e578c05f824101b6187c30e861b0fe61ff48b5895d2a3206ec1ee812926160154ab841e38fd64d220f0c1e103fe078aaf1c7ff0ffa05b4a8c822728a206dc1418022869b1fcc3f5834cabaf0bfcaeb95deabc3114482355df85c2577617282e320713f0e2f08f1927da3f0aaedc8a31ded57662f08f192662078aaebc95f2bab1fac9e580c6aba71864ae7861b0c321b6cae8c44901c60c4aae7d5a300c6573636c8eb8ab9715cc2cd54738c3618649a99472ab9316742cd85610b11571e19c833b16c157160df92ceab5b00ecad6803b26d60c4aae1c191011157064089404ab7f343c1908b7aab7b2cb419d8cc4ab7737a463c4edf9dbe0ce419d8323166956e627d8c9aab3f017c146559da22e56747b0444d889a0cc419a8d76ab37566cacf40d39d1a034c1a25473a8e60432adbc6a9228156d65fa843517d1501611a9404ab67028c06255b196f60cdc6bb4fffa2063ffc24f910cab5f01542c453c786460cd433b8c7a967f2cfc19d8323066a2c7a4afd3c712be0ce419d8b24ab5b037c062557586720c8caba55ab9aee348c3aa94ceab531a8c6ae4c7998f20ce4191833518e1569e03195a5872e0a3aac1c1c707c131e6ac18ca3063e31e2ad1c06305153d467a8829b1ebd568627a8d5eaa73017ca9c559d88be440a974c6a30d4a32c2865c75525d23eba68bd59d1a2e0b4c86884592195567e86982d11ffd52ae06f94aaab3b3d841698f52ab370bac1698feea9d3204411a94e8ab2f444416990ccab27564c5ba84ed16d9564e19b84f91abd56263aa8e749fbf23eca424fc79f8e3f7c2288fbc967f5624595831d167d5626190833318f1561e03085850895552635c859a9a17339c6118d0b102e552276fcedf16be0c7c59f558386620c746735581a7c6328aabdc4491cf94f1e9e3895f16551b8e3719256aaeb1a9466f557181b61b648c8556f846a13d49f1555f80ae01541c95559901e554e11b860caa870024ab7553d89de5302a9dc16328a554e61c6828ca9f754e437294faaa73445c3739110aa6f1364a89c0630891345e88b8d171ec153ee371910ea5f7002c97d54e9aa8e53a420754e58b02089a468c8d10c19533e407944097db103c5f688bca98308d49f154ad847a) (ReplayFast.packedGroup 6 0x1bd492c4d1982c21b3ca3795b5160e1b3411b8d19063e2cdca7193e307e22d0cb02c6ad069934660b0946f2b6a1b345aa95bd1a321efa754c5d70d521ca475482e1059e574e9bc8e0f21a53466a3781610d9a2d5c3678b3501aa1aec58382371a320ec45b094511222239426884331226237c133861b0d3a1ab437a8b630bba3ab473e82cd05c64bec25f82c708a24612ae0c2371cea1ca43ef8fb2ab7b2d5c2778b54960f2c0c18f8b06ab6b51bc0b08d190d9a1b3c19b8321174a338411980d109fa099c1d88ce9101e514448b884119be02e4077806705660e5c1359557199956c62f79426a9c713bc59c52e7a5ce1ddaa37c3a91a31218636685148f7f145437d41e183c221843df5451901e183279dd46f01dd3cde9ec86069a3305843678d191a5f34bc79b8331063a2cd279bcd2f163e0c7c5924d2f86660cdc1908c709a330584367808b28fe0eb479b8d19063a2c0c58a8b4100ea19f459b80c701763cea68cc1610d9e51fc0638d2f069a3462697d47f0d9a1b3c35686f51a5d3cde0b0947f01161b34367832106662e5463a8c0100e213e405a80c71e6d50168c2845f22e14cc60bd83929e6f145479b52d58ca21bd47ae52758866572268ccd1906660c7459b8b1525aa2d0a68ccd1924ea2c9c58992d58d520fd405d9038a4eb0c846398c0101721aa41fa90389fbf17042b085fa9a5f34646978b29164e2c4c1fa80bb09de40c2697c32118ea31cc60084f301720fd48184d1998fa0c8459742ff845620142f094bf1d5105863f5816127920bfa685c5df016e414a17fcd0b05fe058458689b107522ec65d8831d173d2c36586833307522e7a685c1610fd64f2417f81611a160ea465f4d0b93620ea4668c33506462e5265fc33506762c02649d3311c81316e0b48578978714249a34b97a95651425bdccc706662df25bac16310a2251c5ba8186969708dc407860d122a251c1998b4b2a462dd61529422955b01bca914aa980ce0aca497c3352b791d4699886088e9f203c662430f998a0ccc5bd42ff82c20ea43a78b3f0db205fc045816105fe194430c851b257239f4ad395d32b9e1124187800900262e5c04682e31e6e415422f903e8e9f0bfc0b0847ba6a21ad21d3c509179906a69ef86b482c311ec30c8d0b16ea31e436c938302c2257c06d892f0c421aec1988cb511362e7c11e8817048a06a465f84350c1a245448888ff11ca50e42688c89041252143a983a7089911ee6858161125e068c5e8447990121764304416196ea31e436c892f1a16019c17f86510c9e05841988cb51136205cab795fb25aa0f8c0b18135192632241a9837882c3342c4978b7518f21b646af806709ea05846b681652a6a514c42687db1fbd05864978b7518f21b646af82ff0c721944685895f0c324e0c0b080670736348c0b1961a82c3328c35d844d0cfa2ab4554817f00ce08dc27a880f2882581ca8f860d25aa56acb02874f0ea235b4104815f02c2244401b827311ca167426785291ae211e423d938696eb0ec46858b75125e2f0c17f48e991d213425fac5cd08da492a5e1c61918b61b649c180670ca22f0cad8851b25723ab417082e328f64ae46af8b5f101e0344af24bc38c32316c36c93830d7602045e88be917f6204411e84f50c1a245448888ff11ca2f0cada8bf509a21d4c1049484978708f440886d901022fa427a860d122a251c06d807f00f61944310861f0ffe0e5c5dd942328f60f8c1f782e1059e2f0c5c794e3057a090499c4c5b9dbe0204a024b75876258644978d0b05fe194430c8c5b1dbe1b649c1833716ea146c95c956f05c23ab262dccd12c3224bc68586d901b601ec0bf80670b360e5c62d95011a5e058cafd4c5b8ffe1ff461684eb09ea49d46958c5b02c60fbcae04c2d82fe5304afd952307c605746168d1904825462668cd0b2c3224bc18f8d0f0c36186436d80dd00f605fc03387ff0b3658741cb8cd0ac3b058ca9195c109d60fbc93a8c229d5b3ab4887561987625862b0dc237030e214448a858b1aca35642eb85010c0d58664978d771a16019c1cb8d232c2a548ab0bc2411cbd58562808d58ac0f0594b099303a606061aaf9c5e107e65152aeac5f10fa524be19c892f18f21b6468595d505fd4a0e2369282a4eb090493a810cabab0cd464d95d503462e62a01c4f7101a19dc37495f32805575627b833500ce5754226881328a6058c1cd8c80abab1a7435d95d4ac0b4954880810105c6410a497cd0b00ce0bfc34e8339067624bc76f86d910262d5c27d96052b8e0e941dd8b472a762c1ab02c33b06723b7c36c8b570d7657540d18b06abab13ec11b8bcc925f142468582ff0762204c04083390d3a1aecaea8bd30cee1ba449789470ef21d541cb8bb6abab204c19c80670d3a5814b039452a2f73ab4166917b08a245c2ac9d5932ba93ab675690feac2705942bd561186a64dda7dcd101053e3ee2ab8c5df1c813f361a9913326ed3d767e682a505423d72899c2190725415e0b18ef69a1744cc68586d920ae257c30c95711bd2042c73e94ab01920024224540f8afa1702720c23107d2503a248c69d0176177c25e846b08da328424881a5038e39041f48c8e892316fc2f583df193a323c09d84909f9b443c14f8fcca0af44cc30c95cf1a161b6482b560f96960cdc691560d8bbe365ab01c80f2aad58066168d228af7))))) (q (q (q (ReplayFast.packedGroup 6 0xecc652473b90121cea666c1610d9a1b3c6668e43063e35a2721cccd1a32058436686cf1c860c7427a8ce09c870584366842b1a32333427586cf22f60c8475695bc999b34640b086cf1c860cc418e92d5199a0d346754ccd82c2390c367831d06623464215867d19be203c2ee8605122a251ca11839919994b5614886f525a9390e21583af1c854e6e17482e7097d390e0b086cf1c863464381939a9c8710ac1d781610d9e10ac68c917b1932390c9cdd605292d390e3668c9b101e1aec3fc8e430c0a245448888f911ca50fc2198435193e05c42c4858d0a3e3274394855aa2f70ebc6385145837a07d287fc8610df53ab67898ead0df53c4e27a8c9a8ab7109c2ad4ead81021b3c3f586510dea0e8c4714e438bba32626b4c4f50a0233b268cc42b17d71fac9e4473b8bba1812276c4ed06660c745a044ed98f60c84596442b8fe61fac276842b1ad21cea5d1c2311c851cee0b0873b0d9e587461a92748857058439d842b0d9e2ed418f831d17aa0ea45d144ed8e7610ac68c81610d9a1b3c30d86190fd6194435686f517c62ed45f5831f063a2f545d18249073a54344719383055e13b47894e438c0e244c05d885b1c8535be05282c691b35144a738f1e8e77058446c86ad0fe61fac6b7873b0fa135be0b088d90d5a1fcc3f5859d1ad31d0c3e848d9ac3a10ac0b086cf292e0ec40b086cf08565874a4b82670d76587421581610d9a1b3ca4b88d90df613ac6b4831f1ac608dc6bd945112222394a1f84331aba3c7c6ba891511fe584c6b786190b3a4514294806704e6443c1594d6982c21b3c37d84eb19d6525c30d94c105d20b8416782672ba523660b0842b2c3a194437a88d89a4f4e0c559d17b1d5a0b348c248d982c21b3ca4b86cd0c36186435d90ff063e358c6ae80d509da544c55980672706109c6b491451af60e942c58d2711b235ba8a2c23709da5144a9189151222349c47f88e52c263c7c6b791451ae943fe6758d0321fe544c9c18ead05c24e6aa4bd497063e0c74653549799d60cc463e4d858a0213d46c251879e3a525c78f51718b8208642c4446f85ca11ba87fc4f51a053b260b18ec89ddb08dc0b18f369d33244c05d885b1c81394606a88e982d223a2559d0ff059a0b8c55991709a3b338427696289567383c81f49bf99d21ca4671495999c60cc463b48d982c623a2237d187059a4442215c1610d9a1b3c215961d24ea1ef41d8846e8f7b1ef418f8bc909de2f1a3decba909de2e9a237c8d902c21b3c215961d24ea1bec328869d10120a4436686190d762acc18f89bf17922f1c5e995130bba4e0c302846f2c4a2444489895905c2239446f87bd287e1e1cb164ab382c210acb0e86cf0d9a2e945d48a1587e24e6a381c3f128f510ae46c81612c3a10ac1d8870291c7042c72895fd11230024009824101911c0e36686bb101208dcb13831d063e326c64c80d509de177477684331cfa019c1cd960702c63202237c4ed0d7623b44719631287d10aeb0e88d91a32058436686390d76202411b8a1505221bec34e8891063e58ac2ee86091222244c47288df1256140468e8ab31ac203547769483086610dc23796251d3210ac17087030f7934760b086cd2c3a236468c8a150df6224418f962b0c321944b17951300ce548c1cb8d1cac5f20242ee82370c122444472891311be0a4435d80d51dda520c219841b2c5d58ae448831f0df6194436686191aa6356ca8984f500ce548c1cb8d1a912303ac36686cf2c3e177437d86510d3a0a4411b88090dba18e430c86091226247446f88c3129e33841a284ef1122544c43793832c4a0b8c1318039097d285611b880902c21b3436786bb254a58ac18e831f1936285406a8c990bba13bc3048eed1222244c21988e511be58c6a41962f88de58b621b86a90c721becb128e990e4a10aab15c2372c4f202436686cf2c521774304891d1186253c638962719c1253e1f8894eac53337c1988c72ac4f13bc96a4f13a2f63c4ab12c6fb0ca23ab2215c24d05c621ac25f886d0856098aa5fd4bf299957f608780d91ca1236646c83b12bf9588e1f894c0abfb23640b086f504ce57f42ce4aa99552548ab0fccdf2c3e33b2b10c46d230523660b086cf11b2587493ad27506620c745d25275972a0c7c5cc48d982c21bd427586cd0d9e49d41d688d906620c7403a839b2c0e058c66648d98d76202411b860d1226237c1cd9621063e326c64c8c8101aa1aa42ee81631dda581c22c845311b212fc058910491d310d43ac88e8a85f15842e0527582c21bd427586cd0d9e587493a92a5a54a0cc418e8ce8a54b31ec18f8ca4a4eb1aec3fc8805285e19f4198831d00ea338466f951f046e1aa42ee820902ba3bb493a92a4a85f20141de9621063e326c64c80d5046e17743048eed122210cc4728f1f194210d4a178c9eac4331c463a961f87e255bab0ecd1929520582a17d1450b394b5637d86510d9e186485f942f25a9586e70782c7014a041ab0cce6b22753da615082931ed1581e4049452a4b31e1c13a8e8a9d33193c74c9258abff046c6dd55b5aa6e4e0c159510f8ff254dc147805f0b1142fe85f910e88d319f423451458a5209ca887d10f0526451285fc2a1053642faacdc1ab02c64bc2860c2a505320a7c86055139cfa544c15954e3900a1ca4aff52cba596566aa37c5e327c7109c25f52598c9e) (ReplayFast.packedGroup 6 0x4d4420a83a90452083c59f8b4b07be2edc3f987eb101e2c145be87470fa6170c5af8e990c112ede637833316652df659d833318ed2dd62ef9408963f33bc5ba8b1f084a108c2dc8a4a96eb1b3436487f319e64c6c2978e4296bf2cdc1998c72963f28e49ce49af8fd64d240f1808d0fd626bc58f947f07522d2a58fd3cb184526be1ca842b15fe1b34b2483a9163d1d462f08751135d2c7e407822b16be2c7c5a18b7516612d7e1998c7d18ea31b463785e101a20ffcacd4b4b962a0ccc6004b05901e2c320f1c08d03c655d4ac941e383c602349a88b04961f1a5c16241e3811a0c8c19c81e319d61a8cac941e383c62c12586c2370bb64e9409d8f3924de0b9c0edc913040a216c0ed4b058dba3b7c57fc3a9167d0c3e3679630831310acb1840d387d64ecc5a6408d8d9e0234069818917f60ce45e9418981a6023421586cf0db2203c0c48be917a213d4198823d173e183448a8947072e2eec3aa87030eee2ff439196328313034c046842b066a0ce45cc89c1137a4da41cb8bb70d762f0c34e86a32cd22f52069c9b1011a1b3c0698bfb06762c3a069c6cf011a2c3440786cf2572023435d833b197e0e7433b8b050eaa2f0ca2086a304622bfa046c42b0d9e1b64046950101a62bd457b9369031235dc3818dad16be58ca069c6cf011a10ac19c80d303122ac4b3195c7061e4da2588d17b0b110c3e36786d92a02204c1cb8d2502c6036c3f987f928a6019c8c88c491d5a2c446bd4189811a0ea4069c6cf061e26c4226408d8d9e1b64215808d16fa2d2c0c48291185a034c6c0c4f50a023602069c6cf1f7e036c36c82f70ffa1aecb1280d30e024da2069c0eb01a530b61cb818996562d2c5be808d01b608dc36786d90ffa21f47ae81892c1d21f644d84f50662357a0c4c42b011a3efc3678b4b2cbe4da45be8b2b01b608dc3fc8f5d06ae0624aaf8241105f022401d810c81a7034c69196012c5e30b2069c23728a224544a3880f0eaa548caab94230eee01a4746867501a621f4b118139105d589655794c1185a0fbc033919113fd583e0338c2d078b548c6914189901e0f140c483312c4a53020c4cca31ada311c03a9605031235925bec2370d761424595966a96bf1cd42ce4b4b83c60232595c6cf1bd1023611b842b0d9e1b6495c851b28a224544288b2b12be598404683972c1e3ebc5be8b5e811b1aec19c833b0cee0e9c34e86a305ca0bac169859d16c653ec82a91850f9e010c0464b2b87521b3c11b92b928a259b448a8851072a2d2c5958faf191159b636c86cf0a364ae411b86bb2cd719dc1d382e9244d59a639b9636accf0b4c8635665a58e4db27aec42b021e042c120933f1eba328cac0962587de304a7e1d42d1ab53ab63518163046e204c1fa8f191f8617849379141122a1c8ca158d671ae6228c3ef852f1d5a0e0a9d2d26f040a4e929d9c35b276534862f696249a3f1fcc3fc8d1f1a423454297952586b61c821e2c23728a224544a387f30ff238941e29524a74b04ec9d24b7d8d9e1c0c5be8b118e6e58ca57fcb1127be2bfab31cab506722bda240d4510ea61202b30c6cf0856598c9b483a92cc1598e1d4966313420cdc555566386720cec4c75661acc22abc19b89a2acc30ce419d8992acbf597c55783311449597e19a8339142d53d64be833b1449229e12c825704b653d242acef7114e228448c885512864ab40c285570eed24be4d883bc861f24bc18755fd8ff205ecafe827308424da412b825b072557f636986d70ff21094afe936904ae0e4a5bdcb7b066a0cec59755378cc654dab2ec017089123a606a84f511d1596e3e686b6ac9f08ec27e860ca4b31b243f9835b2c9d069e3aa81630802201411588a1106a2484aa38ef7034e49622d5c1630eaa4b9a1e7c46d036a1e541e785ab0a3e0d1c76256598b3a57563a395d4acaf13bc78f5655a67e032c01f810aac8306ecb2056538d6e1beab28c1bb07bd593e1ef83db2bb7070c163483dabb620f2b26c221021d2dd62f08b75122a1822b25c22102190f1628f83c4a9a317c4a6856498fd60f7cb23c20f08290f7e36487f307ba0f7c12d835b058e007c9ce5645826a076ab21c62d0db559063f995172c7207ca3e7c7f30fd617c439a87ce9ceb08dc73a563f8d1a1ac2b1ec1bb2c770d4c1ee56398d2e383ab19c7f30fd658cab1bc7f30fd61f42b1ac1a50b8158ce3e896318d1a1aca727c6d51c9d58be0339190ac5b0d6c1ee562b900a1ca43bb56278022007c06456258a5e3b3aa42c169290958760dd93768af3251c2bc87232a49584e1b987d0ac0b1fcc3fc852b0e721c8243cc04102b50f16391872082731d540b1823507f62454488891d10a2228c4a38921118606140c383850706508c2078139009a0f14746887906a1457e122808122bd57f612d84250e3e18daae9c0090026565e0f480c88eb300ec04445798eb205a43f987f911fe228c2bc54d18e6a1f4a96ac35f07b949be11b813b27b23ce2883d10708a644028bdc52b0b393efe12c8257223515e62bc94d10a3e3ab61a387209c8716e40e2848c9ad31d4c3bc4d1d88561aca4dfc9bf19d5346668e831d1e2525664ac831d063e3272237c46f2b2d33367df926f08be48e2215cccd1a3210ac0b086cf1ad20a441d992a49ad310ac1d781610d9e10ac6b4831f199a0ecc63d4d6988560ebc2158d19199a)) (q (ReplayFast.packedGroup 6 0x23409c831f0e1608bc11587990bc21824489892b16be1fcc2bc880b273a08ac40785e10c12245447f89110a8a1ce40d38d1f06ae3b14b02877a901710942118aa727ae29d23bdc51f0a5e256c6b5457984b2096c552958314e5069e380894711461aec3aa942320ae551c2bc87770c7a094c1a382fb034e5814550422f8d921b2c1f483f515722adc69e92590c6d04e60f180d3011a10ac09c8d0f045e308cb188cf50ef61fcc3f5880b1a0a17c43ea480ba7be339c11a82410bae4ab4a2a891507c6214466c949303761f3e34b8b7c8ef7023409c81e319ea08bc6118d0f0fd634449e58ce7046a253c4608919079f20142ee8608845f078c046813901a608bc6888cf526a2339c1f785df28a908be0f1808d0272343c4d795f319cd078627786068273034ca54808d0856078409c8ce919ee08bc61283cf07c6202a1e7c2350d9a340427788170c1a244448288ab14a629449ce87eb2ca21cdc66d93b1079e3432117c6cd1a0213bc40b823514a629449ce85df0176182c489885b045e496466d413983c2034c04687cf15fe1b242158139111e2c041f18b030ef62c1c12085f12926383c9b84b038fe61faca688b0296031b343f994552a7a171c51e8c1f147e33f4690939c911f10ac3f987eb147628e460e94d1273904e63e7833115fe1b34215888f16020f8c09c877b2ca22c1e5198a31273904e635d870116062c1c09c965119ad04e611a88110bae04e43044b07aca2332c1cb8c6e9607496460c4b01a8aa54f42eb8cfa911f1f3c57f86cd0856307444783e32ca23352447d56f19d91f3e57f8c1b085628dc51a939d19be1b3467086c90fe62c0467185f11a421f3c244888f19c92c0611b86cd19c213bca288911120a10ac2eb8a37146a4e743668ce10fd6594439b8cd327623c746724aff95fe204411583ef081e230448c842b0fe62c34a2a89cd0b86177c58f4aff8856337c05d8a37146a4e743668ce1045613bc2ef94511226216c92c8e4119a51dee4ef89e127390786366808d08560784689877b184a33dca838ce907e208d4a16878b1017594466d477b9a2633a41f88235101633dc35480bb0bd21dec66d8a5314a24e743668d0109de4504aec8d0d02760d6c683852f0e723b1242fc2112c950786046842b03c2217c6138ceb0d9a340c67c953d07c6594466e485f83c21b34046842b10be2bfc1f894550bba587a57fc2370d9a10ac3f98a35146e338466f8c1b273a13bc2ee86a91a425144672891308da450446f89bf85ce12f242fc85f07e25704a2a85dd19dd217e3f98a35146e26fc6718c1b273a13b49d98cd289db1e2c1f58fb283c3023436681e119f2340c67583ef2a790786407822b0d9a10ac3f983f50bc21824489891d11be24ac4618b5f129e339451a8a3719c2337c9ce84ef0d5202ec25e81e10ea211ac297963481a7023406980ef09da0c8418e83a916011e662f08b9115fe22c4175885f1c8113b604680d3160603bc19983a9172903be5838321066e2e92069c42b09da0234069827501de0c840f195bf0f322dfa57fc3f5172220e4a6647998f3251fc58d479996de1aa42ee8809046e02ec3bd964916a103be04681e309da034c13a95bf1682023468988090d9a340427e823329c233dc2ee80b90c16245c420807101dd034e3c9879908560c8418f898f1dbe264c9ce86c90d9a1fcc11b8b6316ae2d5435b95bd0d525144488891311ca24ac78f948316ba11ac57f8b171a42034ca718b5895ff2d5435485dd100a072c1fa80bb0ea2031ca7181a520ba50bc5ac47999dbe1e4c21587f30f32260459a897f16864e741f895f32b82515458a8b3b0b92348459e41e199d626fc671813b0bce07823ccc7930d763b7c366833719c233ac402964f122624ac42d913f046611ac76f86cd066e338467588050d9210ac3f98cdf0d6e177435480b908da33943cc8c1b2ca2334c1f594cc8f33337c35481cb07ea077c06394e3034a4174a178ce289db023421587f30d7613b476f86cd0f261e6457f833719c228d451b939d101e593c89f891310b649646698cdf08d602e42368ce52b6255c460d4aff8f3202342768edf0d9a10ac59c8981166a25fc9ce925916660f8ca9e8b368f33023427687990f2525de00984488f3310ac18f8321131e3b7c4c9939d0d9a2d5c3fc87ff0ffa1e643f5873724b22d3458782b712ee2c5cb1b93b10dea2d54ade8b5d091225ee236918092ef08dc3668b552b7a177c05d8c9328a1223e37a8c848f271e4c5a0833719d11e4e190831f16c113b60468275075213b23c7c5db1e6d09d638593510f1e1c2c4d7808d27be0c8418e8b4f072a203c11b86cd0f560c8418e842b0d762c14b2483a9165225dc4bd8b2116460adc0d5816304e91e3e385808d26a22bfa184cf05139909d63aa840101aa3c84447894b124a0c24a1187770f1e1e4c13a863d2949262e35496208e1726bc190831d03c61fac385898b29521fac9e58b4f87522c4a4c5d3cb0752304a385c9af011a1fac9a4870a930f14bc762470b95fe10acb2486cd06420c7435d83950e160ea4597470b901e08dc20085e10c12245448888a3128e22ac5c8898713162d145a7875520ae035449087770e161c9c0d34b7d8ffe1ff416380a101ae089c083815d29412d7e2f0880f1a920baca774b4b884a364c57949af811a10ac3f589af27be) (q (ReplayFast.packedGroup 6 0x257a276c05d0891113609c808d03c61fac9e48d2e83c702340d1808d089a1b3c0f1444d811a091409c844d08164a94295810f01b231e436684ec8a57102c63c82450d92586c3de823d10221b2c366831f09d658a4295860d088a1634489895911be175c213939b28a9118e04f9596889b10ac09c84630dba0cd404682450f9e01f4065887d0db2036c7df954d089a597c64d867712b61a741729545020253ea4adc067048a1ffc35d83a7280608c464f8c07037223ca3e7c42b0272118c36e808d0f9e078c43ec1390dba0cd4191808d0d764f1c63c8c7b0a120e7c636934705a60b94aa2963921a1213e34b82c69017177c654446388c6068c04644638272118c04683ab18f2328c22686d901b619f443e91910732311c11895aa8f9f091499f83ab020e036c63c44638272023421586cf07564a9423180cb007e1ef612286cf0d92586c215933f02161bd4b32452b9cfa1bd41e744638d961b341228463088a068c29547998152089a295c6c90d9e39f437a961b079d118e36686cf1a321b2c12281710b1a14ac231810f1cfa036422444638d921b2c36786cd0dea118cb14831d1931118e4ac8d19101e1aec21385d70c0a24544888913119e23944958ea9292e1e6421995cf08ca118c8608c9a8f3310ac3fc8589079e1e6421282590c6d118ea1f846508c60a9463847998fe61fac3fc8e850b1114ae36486cb0d9e1b3412293830a565434559452b8d921b3c12287ff0dea040407e92cb22ce23ca276ceb91cf90f3e68b82cd05ca57c2117d37d051d078e06d8de927a1069e172916a82730ebc04640d383ca0322046c08d0272034c0d38cd11761069e04681392bd6034e0468139034e034ca549274834f16741e786f5075204e4046842b0d9a1ef40f181a72ca213b411787472c6d13b60d383cf037a17b4a6d852a845f08bc18f823d176a2e9c5d783f12b6d08be5ea8bc7179e2efc2ee873b120e3c720d3c3cf0dea1fcc3f58275075204e404681a7045e166a1e7c59d0d9210ac3f987eb079e1becaea86b6879f0ea409c808d0856034c36687bd0d961fac1ef884f1a4e202a117c80f045e2ed45c195f3174908be215831f138226f45ea8b87273a1e64b02835b177d078e5d4831f1791069e5d9831f17a504e6069808d0fd6069c09c934918f104e60d38139063e078c21587f30fd60ea46bb8aab155e08bc1e796330e6e58c46ac8e4f264a1f546af8d710b8611b4ad09483101e08dca738608879f034c1178241034e04e418f81e3075235dc0468d79100a13b40ab96411a720fac11b8d590bba1aa41e793ed299913b61d48d771af2201412087f31aca1ca411b85d909da182469c89150376545c42887ce845f069c09c831f03c60ea46bb842b188e2c146b2822f1af21d1cb19446b841e52f2117c31f0ff22c146b2880f04562abc555842b0fe60fd42f087990c1234e448a891311fe237c4958b5f1ae2071c11785c108d6356405d86a905fe12f439195a12a4a393a117c51f0a52256c6b641a7845e069c36486cd02720c7c046842b0fd651fcb288ab51ac22ac469d8b0f273a0adc4c38d450e6e4ec4b1b8d5b091235cc37a897a930f35ec1f5878b2a1208dc7e1422f834e034c046822f034e1b3409c831f011a10ac1d48c49156a2ac4115939d24b254246ad8d3b0176177c471d44b1c812366a8d828e845f52a495241a78fe61fac0d39659045d12463a387d2845f069c2ce87f30fd608bc37a82758e8e1f42117c1a7045e1b3409c831f063a023421587f304ea301c64d822b101e3c4ca2886fb1226326442d88df07be124213ac59d04ea213e2cd842b04aa213cb13939d06ca5812447c50109ea354a427c0d30562042a13ac42b01a6069c2ce822f02720c7c046859b07be223c3f5880b0e8e589c058842b07be1b343ff87f30ffa1fac03380ff01f200ec064801d013e4e74113960524b205740bd83470af21f4c13a85c30456061c426884f1142216c82b8e411a29223e18f80d30856042c03f85790d9a3c243bd86cb0d9a042c9c187f9273a14e45888d4b042204321efc6c9058a0b1c05483de90170e5c471470b8036056a2bccf0721de0b3c8664275987a13bc61f422f81a64d440d3c6cd02720c7c21587f3034e167413a822f15722adc6b18c4b273a34846ba8d5d046e361446c422f84ea16740d38139063e0c74200808d085615e4b28822f0e1613ac447852b191e202c64c452b81a6055c120842b03f607dc0808219130e09549ce87390ae214ac2cd49878d961b3421587f92b6a0acc2cd825716224e723bdc501152d08be046842b0272100418e831f034e167413a85792ca22c3c36486cd0bda1adc244877b191e0adc117477b82720c7c13a80d30b3a10ac20081a70af20234b28870b09d6223c36486b7161e09043ff87fd258e4db408080bf01f607a405e82270ef60954aa4488f94ea2a5c405c23707d654723bdc6cb011a0acc2b0859b072e443a385c6c90856594a2bcc8050d9a30fc4f589ed273a08dc2bc870b122213d4a28470b93da27ac9ce87390d7654a44908c2f0f120d6c4c38c448af31d4c3aa8c4318520d5cb02452f84360f82117cc9b1942262c64c41a78b3a10ac0468139063e1c2c117822b0d9a069c55c8ab71ac635749ce84ef0176177c5d194511aea244c297885b0e723b14720835b1a79069e407859d0856) (ReplayFast.packedGroup 6 0x3ae2686d63102c234342898cf69a1b58c40b08d0d09b22ffa686c16119ed34062b08d008b630ecc2d84d03a2ae46a416a90e49a030ef467ec2730b3533de67b8cfb9f12475c22f91b099ef33dc22d84611f0933de7c6845d236d33d6220859a99e71cfc2ce44dd89ba503a677c87d08d6043c72f84ec97ff2ffc7c68f8708a23e125ffcbff08b2117c8d64ced8b3a164c0b8858899d31b342108eb9002e0d363f987eb0fa20d3439b939c958714042848ac28da31b4498e8b0299cf14042848cac99cb19f433d8d9699c3426c22e8f4c911b22347b88f7b08b63dda446d40508c2223266eccdd1f523e7422d8fa299bb3374230845f240d3376906845d244d336e79682d91e55336679e8e531ec11c7e1b487d082631c7c0984cd79f56335691a845f241d334608086fa999708c43e74c93a37247142298f8e83b70ebc0ed4c6f992631ba59ed0e522ae0b648f541db8762076a2d8c7ff0ffa1fe42ca85f50b62539459e4cbf892e12a48d74ca1a29e0b6486c4c9ba1b60b648a84275a3b2455416c90de83b7076c3f987eb04ea1672227c44f236246f422891d699274abc8ac82d521cd31d68a682df235531c616d92b122b131be8a691ab05b2435a622c8130651310e2e58d869873095413280228b6308642ca85f50b621622616cd890bb6314a3e7c8130f9d24364098237121930a61f48d3296570fbc1f18c369637003c00e80c88f9f1414352890c882757bc33b832886d742b42a6909883bb06b42e581dc83b7076c36786d901b6457c34681db0d9e104c1b586b30482036c7df86d90d9e1fcc3f5861f0e8a1f4c289919126a601ec03f80bd03e22c6c011441384ce1aca206c81508250f162c4859a86d71a340ed86cf0d660ec436c87cf25b60ea40338161072e1a7435d83c5081a1d141b547cf8f9e2cac0ed4bfb80d6061a5e9c8150ddd1f3e0ed87cf00fe032415794aa8f9f1a340ed86cf0d661b6436b82672a25076e1d781db186a14fe3f987eb2ba9076e0ed83b10dea1b3436587cf270614fc42f87f30fd61fe4ae484910b3914fe0ed87cf0d5a01fc1d8808d07be589c35680c9003a4e7439b87010d1a1b3499586f50f5614fc2a286cd0d964e0c157844f22aa476c8eb91c704a21a2c31e87311e1a10749af453f8fe61facb1386ad019200749ce87370fa6027c34686cd265617d42e08535056214fa227cba5089d2ec69999078974b115422d91ac889f46dc22791c28f9f076c1d886ad0dea1b345d2887d0216095413280c900263ae43e741db875e076a3ded3fb0dd9076e0ed868d0fe61fac35983b10e8a2ce43e941db8f7a1a34359874502c20ec413384eb07521a7435d8bfb03b51ef63468bb10d6609043de87ff0fe61ff43f5862104ce1b6c3a2947301ba1f4c05e81e903e2043c11392cf02520de25d8c3b1176202341d4868d0d3a1aec3598267174a019c1cb83c497631a343598745011a0ea434e840d06d726bc3f987eb06d6170c3e9436b90220daa5d2c2b302160e5ca8d822e83b730a41cb89af101e24346ac8c47176202ec0ed488d88ba45d2182c385111a0c12471c8e317a635dc6248d5b26f634ec11b85091749238e4d783a71ab2311cb0a8bb11a7202ec47143c5878a30a65e98d77046e1424611c81312190f164d78c23078a30962849614878b203c48683c4976335642ef8c46974b02ec5d246eb97622452281c9410c0d076e28189af0c0e203c48b8c2312621bac3778347188e0de409a81da98470e9c5e845038a065852375c2370c0e203c48a8917114624c482b86ef1a45140e40685030cee346ca1193430dd5307e11e8c19902e50725fdc9af09d61a742068811117f506c209440d8d7622fc2064beda742576c9bb48bf917e24c49f2881717da14243774bedac1a319a206c9af081a104c40a83ef18cd2fae3ff87fd162a04841bc452d8b3a14b42cd4b15962a0d8a459cf19116651925f4cbe907ce0fcc61c4be998d60f946a84b7584762dd24abc7290bb23532097d367025e255c25b84b32499078678f94e703c12dd605b8b74979f27b419589e0979316040be4bc3810a0aca5dfc56d0b392eee0ab81fa976f20149a64bb38d425332452c73706f1223644688a49763228c82b4b77ab1a35941958d0496b32d645bb832d16752ebe11d9450975308f43064ba58bbe513a5c1c92b0f71076e11b860703b63cda5bfd5e30c1512064078480826304c42a04b7d807602125a8c23b16a12d7e40894ac96a3203c2859440969f270419589b680cb11040324b438e0e35f25a0c4f50a022aea59ec7f30ff245c259cc5f10b392c8e2f094be963f06eca0f83dc96370de458ac7ff0ffa04a4afc4b1183865712468c8d108cd2c36408840e8f7b10843de4b078b96355a29fc7f30b8216fc582853f0f9a0de4093c12702b52c163f987eb0bd612423dec4230f7a2c0e06e84e2960320445f64aff80be08ba550cd990bc2314a4d7c23d046208dc5c3498b9cbe144a4c3c663088925ee10894768db7186436d495b9af2311c1f68d388f9f1f3c2cd487d842259323e7c7f90b122c44212939c8e43568427d85051aa51b6e30d86da8a671fcc3fc86310e4214cc01147bd8c4e590a117c7ff0fe61ff43f5822e8d2b1a54246452ba4ce4a9c228927c889b037428941e38bf215c209cc09f013a089a046c08d0272078c22686cf17d6)))) (q (q (ReplayFast.packedGroup 6 0x3dc27adcf5b21f6441a7eac66b08913d6e7af8f5908a23d6a06fc6cf25ca037c18a4839851a4b9238bc71b0e2e200206fc0df05911c4641c83d08e1f1c4438788009f9b068c157808a9f8708b41fa80b503bd3ece11c83f108213e1e0a38153277922fe11c833707c6104240ac815047a142445f475b8eba1d6c31b4f77868610327b4d407263d3d8e11994f29ec301d4afb4f5d90263d723bac80d0a1e3d7448a8917128e24c43ba87e30de13d7611d850f0c193d4628886cd1e9f206c37e4b778c92246c3838bf296b32ddc5ac4f378cce20024c3ce7b06321b644c34f138e3a008c9de805706313c3612b831a9e134dbc18d4f07a41248b422f8fa484c700d413192ed02793c1685092790aaa48f2314c6292cb93c0631284ec9a9335248da91e90ab241ea74cc55523653a2e30c95989c5301640434e03a36a117c7c54d81997619dc65c4d73a3be46dc2a7907c9a8b46d48ee854f20f5350634786b09a4f17c43eb4d218fe61f9c37c4413901a14242094d19902224d611e88be91db207c37e48d384264b92238c813046211c2374c46d0d82201c35085d10f121ba449a88d311da16a410384ce9a2315542a7905899df0f9c6024ce783aa07648394c8f980e329c1f68c8e99130f9c6344c45902620246bc4beb8cf61bb25e9d1b7204a127c8e64b158c9638a245dc23d1175215e191885691fb171447e4b058c9a348229cc7630a712ace3d093b2925b1e6cad8490d8cd6568a447c4ff12591e3e1298e8a8e8b1434a4a473780b256ba36bcc452bdd199633295ce87bf1c1408d8e02879f339465441db89b23ae20bbd3270dae12a425784972079009601283cf03b61b3c68c94a90ff20f7c3a281768dd7003400a808887bf1fcc3f587d1079e076c14b83de82ef1cdc39f8f01034632240bb83bc87bf009436786ad07be1bd41e786cb0d9a4e0c0ed94a9089e223c5594025879e068c37583cf0e8e1cfc01281db0b324d4439f87370e8a0ef40bd95fd1a3233ba375c7f30fd600943e846db95d22bbc2908ade8daf1b5c24c84ab24991b5e8228493209d18e685f8d268b6314246c0453f80b23ae226ecd4107d23152012c0250e8a58c2012c3cf03b6009414bc03f1c550586afb95fb194500960ed83cf0fe61fac3e986d71a32170c0d195210f1e1a3434e86bb1b061acc30c863902c21b6c26e853f160a123c01284eb27164d444d78297121a340c74c8d6308a2436a14bcbd31ae500963f987eb0fa615b41bc83470ac214fc0ed83cf1a32170c0d187ab0d762c0c02c95650112162c01285b1072a0a5c58a86eb1d32433416d8ffa962b339c74c8d6308b6444c8338ffd1a8a446214bcb150dd644c414b90ee962b339c688845b11c743d481b82d722d116c635d87f9077a3f3423b88e289bb0f3c3f987eb0fa61b5c34686b30db603740b086210c3e18740ed81a32a421e3c3ff87fd0b3a16541cd84dd020a4e2c26a85b1163e2c545f5837903ce530a26ec0dd0fe63c3c08682410bea13742274297852e489a68cc0571a313b162be844e8daf1a343598161079e1b5c36c93830a26113a756c49b20913aa66aa83ef189d3a9e7f682db216d3a6617682d51ac20a5c80a4d639ac60b54176900e9d0b49749354e438a9a15648324d11a25e43a414b920c976334445d891e297a72f4c8d44e2b8ca2032a700c4ad096646c26f4c2d7229d35266a490810aa641d26a4c5570aaa46ea693d0df23ae0a5c8944bd3a1ae0a5c893478f879e068c67983cf01fe1ffc3fe81db007602249d187f30fd6574c3e946978dea042a1e7cbd30d9e0f3c6a486f50f1e1a5c587d2cb1c022c3a677c39b0fe61fac3fc8c890fa1250640989412b71322672183bc973f199414445039026140a5cccd2719dd262e08592ef12f6262a5cacb9f17320cb45ca4c6d990231b41968c88926f24dc206490d92c22e644868ca29a1b204c715860a97a734343c78d0d1a922f4c6f4869697a734345e983cf25963802729c07517a12f4e3f987eb1a1a2f4c39f87d097a7352468683cf011a3e3c8f5845917a64712721c3690725380696482d925992c3e81390e705ae45623c7c7f30fd6584a34bc7f30fd61a5a38fc23102761e3a34bc697161e1c7c5f64d859f1e0a8c8734cdb9b0a336a6d5c9611931361616f82f11ea535f649b94189aeb08f41188c068dd71bac118823717011bae6118607198a32243758b9e9ae7308cac04d7188be114c9404d6d8cfa19ec6d54d6b846a3a9a5e9c4d925b524de49b8bd29ac7432416d8ff49ac30bb416a90009abf0b547964d57a1d2127c8764d51a78638e26a4c3cf021535160e988d69a4f43047b48f509a4b0ef4691c38706f13486322863f222d191e32086470c9a49a268fc49322853466332828a824f1594093405180a2093c04c93869a2f345c7a28f490a9a3d3a68bcd170ab2153c7ea4d179f7a15447da4cef9a2a3e346778f549a2b34549f490b89a2b0a8c14a912c9a23478c2a885592365343e0068e0099df0a8c14b8f6299d31c14398488f911e140418f962891233e3c7aa82d91ed50f3e44881db19de343c367842b2c7233a499f83ce9a1f22446778ce917fd33be6878cef03b64d44add4cef9a1e4d440ed87ff1cfa198c67782411a2133ce3a38cf29a2331e4a8d95cc9a1f33dc9c58bfe91231ffc68686cb0d9a1bd473e8cef1122) (ReplayFast.packedGroup 6 0x4fdc332866b22e2095c2048429084216744ac82bf136231cc10790bd06be0f5431b8801104a1d0c2b887cb0ca942f615f840926ee209440087a122b20de2639c17b0812089c6a783d706f22004679882492b3068c0458161136225641988d7692b320bc7ea81612996068c275880f00ce10cc4688237047a2f42417c16100b2535c75c831901b650a20b0c1612851119628886fa82c301640d18089007e54843ac8161121a25649a484650df614442248623058e4b2a232c959034605844178465080e0ef2417c1a32a42360c486816112b24d244178059011200fc28885790a0231ca232c1a3121a05844ac9349105e023402c8089007a10a403384331d62112430c86230cce42f427586f7100211945c687c50f824cc62be8570a17b3d3c9a4495980b2068c3ac8403217a068c02c8089007e1d6495995dd26f120be02c81a3011200fca908759121a256441752758cce1dacab250bda17a199c2c19564a17b09249a89275217a18649c180dd021a144435a527588521a3441186b4a17b4d4435b495985c60b441758959218542de359812e9dbb1d5476e50078356177c1f481c5817607127f6c823279132f61f394cc91a319f44684c6d81ba14440864b958bc208c4a15416182c20eb463c49599b0642dc14d90d08d5f1f043574161875a0582417c82f05264cc2417d00705423fb20b0c1610a223ac4275858f1d62162c02c8089007e24340338433105d226e2ee85d7197920be23290bd12b20c74198842719bd119693a8c73046e25642eb8607122a233c213846482c3058440f8cff0df9058602c816101ba31e41dc8249105d16de2db857082c301644868eb10b1e022401f858f00ce0eb444d8639172a05840b1839b18d933fe366853e913713d4390850919fe0c9444d468d8d1a1a3c4005349a69231e2639cc73063e32629b3c1632a694d7e2ec8cb0a6a717746575327a64e10529a6c2110442553a9a4c95f011a4bda9a3c30b293a23c29a1c3ef16394cce9b486370d264b8a8a5c333066e32926a7c3912c113226a4f8241044e043405e816c986f1a34349941692b7256c6448c3707e6353a644c3e519111a56a6b86950dfe0c52582c7130a81191e3238b05220618ec88046e584264b8a371c6e50dce1b8a372d2550dca49a282ad4d70dfd410e16382c30d320f72257c4af20be12bc82a84af0952410a861d14b05360a84861514ba22e0a4c8a5531b903e457a89dc693263542f689d90bd0536440289dc2a1052644ea998c29b1ff94c9e1098318a64b3bbc06243518e0e0d427a7c6fb011a3d3c35b531f9dde03225e5c925078608323dec7bd17954c6e47882c5014a0c62981c16526064cb297bc0db06314bb606e86cd0a224b82374c4f10dd14b36349895c9ed319ec40985091ed14b2640d93d2a58f0ffc3aa8924a02f05bcacf4c71a6da405c63852b3a5660b849bc52b392a2439c1769026a5631dac9984e1d820a067c97d46538ca6032a247c227020a0674045448b891e122c70e52af89a63f52245ce1927ee122a053c0a709ae122a955c009001655fc22452a785f220a2952c27b063148ce919855924154a062ed8960926f0cb449b434f83560fb40ef42778222093c383811910d6209c13b834ea4f317fca43526f90364f7292ec71906c5496630e86ae9213193c35948eb8d46140a2d4c46d0f2a06d478e85a91212080c47584ce81ef09040fb40f181e2080c07b4da1867e2052431c3ff02c6218a678cda119e136de6e68db7053238da483c5c708da16a630589070b5124a624e89288f7b55b43de523b8642033c0794bef853a1de25d9c7a12c592dd62838b749117201c5d9488981761aa417a47bd875a2fba21ec50f0f7a4d2a181c3eb0f160adc181820704120f4421e83848f330b0c052879886070fac15b878b0606222c44488a3115a3d76a78838486530cbc36188131eba143c19445af90263d74287923a8a7716bc29d51e3826209ca8efca97152a008a4e2c9c51386008a257c4af095612d494e44afa4d212bc92a51c38d22123a8ded60b044d46ce31786210d6d350e1f883e31a8546b6322863f0c924aaa8c8c6a50d5236b2786c62d0c3e1aba771c2591e193b36a4f81f29d274e7437c4829905209e26fac26d1a350fe67668ee31d260bac16983f91be933466688b7c9de7230448c8c829ca31b1c7284edd901e19f413694232882250c10095d699cf339c7f181d72031377662785e11b19094676e80031c5e3bcc6ee409384a2024c4134ef388a210a47794e2f88be000a674c64b1c5e33a241ec5051079460608d85510e0a149a8bdc8230df145c648680e71fa945b62f082311a993dde7ae93151eed459e0679498a2bf4e7437e41c58462504a0e0c1c5038145663a48636838f071c3d383dca2871b5421f84e6a103108c327908083830704011514184820422898c4e109c61fe488cc2210b11444e3cd85c0a21f138427187f32989441e0e3943a8f3f1e7c3d18636a1f71b3497050bf81ba139a055c0ab091d1c2e005870aa173206c3e8509b8afa15842d68eff0c5614ea840c6910c6d419e0d18715807e1c52241d2f7090520f6409860a822b045c08a8119107924fe01f8057127d1d86203876110013ece19b8fb29c3302b470c50658a22036c9728fd580c63f5282ec00f003a0312824d2b3051d40068b6917508b2)) (q (ReplayFast.packedGroup 6 0x22ee2458bcf28fe22ec2ca8e65029a33fc10d8f4917e922ee45d8f05084210941398a150b1e1d7c2c4821904224b140fb813519a2248c2108cd11cfa13ac21380210032007c0088a5f1dda27127a4c42108461b342744cd18032187c31686b719a128562ce86310c3e1d2c210842504e6008411f81710b121fa43fc814d03f607dc0dd836306f20ebc9c686f891773d2478288bb04a2007c20281bb0f3a524c6c186cf19fe385245dce65003e18b416488bb084e482c8b982cf236922ee00f862d05922b0453c8a97142a22ec4ca941114753d2640d87d50fe61be23eccf490fb244527a4c2d505de4622782ce650bae17145604a15902e28525e7c48b084610945e785d90b8a281c72489fa9db31b342704bcf89163d242458f4b12ea08ec285860712223c1400f80110842108c212925b247e492c76c8fd113e61b3427489f10186084c073904128ea51f45e74fd18842108c2128435099227dc139858f13ca280c676880f0eaa1fc449085b90b4627ea7a5cf050842108c2128f1713e63d2c4f88427247e492c21a846d13ee27ec2c785b91f6b1fc46764f059e0a3d2e2eb89f09e0b1084010801102b63c1478b89f3084610947a4924b1b6616542c489f1043211b4a6d89fa9e93109c4f84f05935a00640088975010a01c47828f491f6e153c7a54f498a96151c7a24f05884a3d247e885551f692fd62128f05084e3fe45fa8ad1159e1734290925a97eb109c211843517ea2b9a7fcc421084a48fc91e854b21213c16210842515822aec55f8521086a3c12732c1bd29b52ca62f185cd15e5248e21092631f6e116491f466793260c8451b448b891627d2263c423025e2af2250c61f0c5a108c85b8abc89170dbc0de8add03762a0410d861f003e18b4211848b153a2af416485c707c622ec2509231148a4fe4359448ba8fe122a247cc7f288a2b92245c36f043606f456e84210846122c2718acb190a2af2245cadf06de086c245899b03762a040de8add0842108c55e8519106e123a245c36f037a2b740dd861f003e18b4a548adf157a1acc16486a50b8e48c48c482cf23cd0f9e2108423019e0344333436f99fe27241f3836f150258449bb8a63098e2a7424588171245122e3ce861f0c5a122c3eb49238e461cfc57092eb1ff1131e1218e6486df33fc4e483e7046e3bcca6d8add0842108c1fe81b50f2a0dbc54e881d075a0afc5708135072a0dd44078185291a298c3e9884d10a213ac3aa87f3106a248c27084c715950dbea6d8add06de2b6e2e38abc86df205ca6d8add0f2a06d41df83fd19fe27241f382371de60dbc56d86091222241441a943116521fac01287d513364b3406780d1148a4fdc5654ef3884210940b18165105d2b6e3ca81b507fa08dc21084250fe21fcc3048911120a50c4594883502ba05942c48ada9653108421180cd09d22b2c2368abc87cf536c56e8ae30b920f9c57083ad16522a721f3cef31502536c56e8ae30b9233fc4e48237255a24744619035153a0f9c4625035922624ac81a50cf81ce433a81acef31502536c56e8ae307d65444a3f8ade9de7536c56e8ae30b9233fc4e482371de62a741d68ae1255a24544518ff91fff4afc9e54ff9868e0d4c82b8a629de7536c56e8ae30b922ca267fc23f029a07da639c01f00220312594cae30c3e18b455e86b707e21aa4918436f83f607e4114824304822a744cd8b29150231cc1b783f115c50dbe9bb879d06de1f4c40d8f7715bd31cea6d8add18e62b8c1b3937698e7108c2e490352416487424f8abc965307e41218a9d102e09044cd8a159de622fa417ca6304e62b6a333cacb091f433c522448b8fa6206c35944658c3218947494429836e051c0fb42bf848607da12ec5050d42140a0b0c42902c2102415f8cff217a119412e881f1002123c9d6848a84bb058415f825d275a41947ea93871e1e532c247934107b909760b084650116067c12e44658cce49d49c192d129ad09760b0825d29ae31cc045425d84ba10a40b082bf19fe0164a3e846500ce11247ea86231d72037c0668e6f105e0cdc5948a15165d20be59295ed01723262232d14b165909769bd938708ca09741509104900708fca8c448f99fe4e6c34c848e88cb058415f8cff105e3f549c3937b00ce10cc23286fb27a645ec49f84eb255e200c40f8ff9261a4d227fccff91ffd123e67f939b217a1024214848ea7374c649c5d17125c5123e8b892d102f638a4164929f07ae123a9bdc161057e33fc214937b0c46199c33580df1cde2e329c3c05903461d629bdc16127064fdc34982bf1c520b249c194d7268201640d18fcd0eb24194787929f07b94d265b78b55102208f4468530d867a08ec4688d5aa28b08fc8a252cb87ce255a85ece7b29ae3ac2714c1a32a41122e2c7808a857f01640b090bd0116036c75c92d11faa4fdc044803d1c520afc34989091a450afe02c8161217a022c06d8eb925a20e6c9a092750eb23f549fb8665011200f44d895211c520afc8ac92cb09a6122c9b78f0f261a584441252cb825e395c1bc5159995a0ce464c50bd82c242f463994d6a17b058402c8fd51d72036c1d5895e9c53016401f8e2901b642f475cd4d71d720c6285ec059007e0224639c39925a125663e587c510010d7e3279332857f0cd441792d1073620bc73d857d1faa068c0458059011200f4968927502c2) (q (ReplayFast.packedGroup 6 0x27fc40383a90e8a27722d2c4710b860eb40b1823307fe0dec5fa80190c4e10842118425279648c41d487e90fce1fac1468ded269a0c642c480cd22e6182c488891711ca20d442085a5144a2ab457b45a59072286c50f8a21144e50942d28e24907308cc0378dee86ff11c42e18bf5075a0eac4e389d313aa1b041d489b306820dfa3c6c3ab135913ce78a878d27be13cc4d6478d903a006431384150752084c41c44f388e2170c5fa881d082a0ea427944ff845a1324188847112a213fc1ca878c89ff0e5427f474584660d0406886c10e8913ce119824313e627744ff80d100de45cc40984f30c1513fe1198bf513ca29845388243075a29b440283a9141a01bc27f947d14d513fe06884ff0d820d0433c884292a313244a883ab13710dfe33c837e92a30e5426448e1871e0a323c6d3df13c908b626483110f1a08b2279c34127d508b611688230c3e18b49ff422d88e202d40e5801f002203042e18bf50c3e18b4358822d0676409c3519262845b02d4211842515aa2be427983f5045a2bbc8838a8b0f1653fc5ca82d3116508b611681ad03be216c4898c8689e713cc5624791839617e23c6c4c906223c545fa847103961e348b9801f002203042e183a92776207411680190c4e4e241ca84150f220a34109895106322e6435d88e10a0628923c8c0b528023cc44e9806f14491e361d4881d082a1b3c2048213042e234c9728801071e18d2339cabf10c609cc52f44f7842651f2238c4711346208c00f862d09ee0b249fc8213082913de23889a309ee25d400c862708461094883899f28fa084c97286731922223c2fc4673873a0edc4c28bb7134911c623883ad1349146e4c28273133911c6238898d1026170c27b897504622fd44cc84fb0c16244c42d86731c8111c640985c309ee25d41188bf5133213ec30589190d82146c238897d073a4b1c4c244718cf20cd4238451b884a108c883899f077e170c3c487910f1a26a41ca851a8ce702ec4ca451b930a204c118860b122a251c45184171e2a25c477695572846415c09b865d0ce61e3a27bcbf51332170c00f801104860e544c283ff075a2694407875509ee268c36084fb12a6244449087830a3626340628b1e92a7203c302451b884610943c187951bda267a27bc82312a6146a188c4c906220eb427b839f0842109467e44f7930a2dec1d689a509ee4f7c7578975133e2ede407882328fa4f24109897125ca09acaaa89cc96f726141d689a509ee208c4d4947f28fa4f244ba8229042625c45db92e5122a09ac45195468a3718b41d4863501bd13de5fa8b7b134a48fc4cd89a30cee266427b80190022108428d92731cfa10d4042858d133948fe4d18677133213dc212851b252e49542a3929a96f72fd400c801108420edc28d80871cf90c46264831127be2dea918c80f10262bda5bdc3a91cca10243188019003e18b43138b7b0d9e208c4a982c90f52037c971828d071e4f525bdce650c3e18b4358923115f22dec91f92638d4a2b22918ce652462108c931833318e639fc56252639cca48c430f862d0d620d04351923f884610948e791e123ce4af48dc52318c3e18b43588423084a28945158a2129ea1a8c8e791e10b42479a188c4c9003e00440618310a313172c510517389fa143c56a514b93ca09cc4fb51158fce10526afc5cb15e52ad67988d5f1e55238619994f491a7007c31687f30f3a0b249714311956a0ea430f862d1a163abc359881d0032189c4708311111e51f464888d28623008400c801f0c5a189c06f82c903920a349fc8213044a08841c7831091c3007c316879d05922384a3e4eaf884610947244d0b8c3e18b435b4bf18d82308a55ac423025e0ea44f88423025e28649dd92b3066602d480c48e184264fe2447c81d2c8e4dda3eec5e10b9227ea3afc5e10bb227d2264c4c90d9e223a264c99317ea2a6c54b84f30c62187c2108423084a08ec68585c311c22a9c8838a750fba1d7c55c88090f16182c489885b12562fc42648eaf156a42dc4f685ed153a1d2c39487b9093a491285bc0b7069d424628a86fc97e3342c2e1899317ea2a6c54b84f304761d7c55c88090c162444212842311c22a9c8838a752a522fc455a8eaf97ea223c28a88ec97e3108421287550ea629741398aa28ebf109421188e1154e441c53a83fd0bfa342c2e1899304762fd454d8a9709e6223c06884091036399c3cd89ed100206ac3af8ab511bb203c803475f8ec21d7c52e8aa302d251b23eecd0b0b86264c11d8bf515362a5c27980d111ba1f7426788e528d523764c98bf515362a5c2798d0b0b86034411d88dd17e212ec3058b7f122223942298eae97e32fd454d899301a22a5c279823b1a16170c46e88e1154e108c05880b713da17b454e8bf10d3a42425f8c4270971238668585c3132608ec5fa8a9b152e13cc068846d216e1a7446e80b90979237646e88e111ca245c5f884cea16f2fd454b842318e6424628a81769a172fd454d851513262a5c279801f0022108c6428aa71cca27b40618d0aa06b055c2b8488f955e264c19d8a9713262fd454d8aaf09fe108c28c8813111e1a749944ff987da53327e8c0210032007c0088f4b88da477a5fac6d917e93c1653a878919a3441c5534901886a2404a1c4bf58842108c07384e8979f086410881f69247248c19e83251301248e4be832b1415) (ReplayFast.packedGroup 6 0x1451b842304522ae44968aa701aa13ac0108019003e00448ef837d8b8e461a188c01f0c5a0b1ca4940d5845a08a455c842108462c0c54d84f5152e03544f6892d154e11b464292470be2109c54e40d5952e1084116842316062a6c27a8005146e035436382291572100431880210032189c21282310bbe181c48888e509a23c7c21a8aa71546441c75785eb0abe09cc1b18a9d034a0a3c52e8427106a44dc1be91f4855b4464274422d84522ae41888eaf154e0ab40588005045a2abc51b89930042006400f80111c9a171c8ef4311855a02c41168aaf1326001451b85c31c990ab61168aaf1326001451b82ad0b8639344c98229157210942478aa71cce0c42247c993091e167c0028a37045a2abc4c985c32696244499a9355056a08a455c8a970bea20dca498a74891f08a455c85f106232a5c05b89ec855b264c156823b000a28dc1168aaf0d864adc188869d184508b60108019003e00448ef82291572001451b8993019e31cc27f85c304760ab42478a9b1e92086c10982210c0e245c420855f0aba2a742f889ed016e08b22afc423084a444a2aec2291572170c156823b0c0e245447c84270abe151448988df0842109455385f503e618d409a87f10aba16242908aa28c6b08a455c881b0fa21a7405c93e28abf15142e18423084a1c8c3e1855f0b8204d4765448f93260ab411d8005146e108c2128667017248ec247883f056e239453a8f1f19a113fe63980050846199c73f44c98e8e1f5a0f0c5cd03c10fde78f91de855b13ac28784fd155e13cc54d422d8cce03ca114c2290d522a5a114c77b152e17741fb8aaf101208b44f68005146e10841148e65154e1cec48888e51e3e2a6c78b8f491326033410d8213258208ec45d81f70162053c5bf8071138108a654b85dd07ee2abc3d58005146e08a42cf85f3055a132405884f315363c7c23688e711be12f2279c42108463b62156c7ab0452167c2f98a97055a132639d83f7155e08b44f68005146e24444728f1f15363d2410d82132a650ab63d58229152e0fdc55780050c3e007c3168421084602c4156899325da040454d82c70d6e11b46499183059e4882156c5dd1012001451b80cf04762dfc3058917108203cc1938a1700e20ebc4e04229952e177411689ed055a108c2128aa7220e17b453a8a9d04520faca1542298bba202411482371382181448988df28de02c411689ed037a11c60a681f287ef13242e183f708e2001451b86c306462502264c6dd045a27b43d58005146e399455385c91e1a0c8c8f344718842108c27584fb16062a6a1fbc005146e1b0c36e8993256e0dfe11d850f0a050ab621184250f163c12116c7ab1a161084156837f045a3c5c557437f8462202454b85e9000a28dc211842515361dec30589111226239442d892b1e3e520c553910714ea0d3c2528ff8855b08c44048a970bd2072c3d5801f0022108c21289930186141c097860b0bf2244c883885b216e29d2116c23110122a5c2f481cb0f56001451b84210846109436186a10a0a20f4686891312563fe453a91070bf249ec2289264800b2fd41168005055a26c454d89ed15720fdc557847106fe29d43c58a970d4213c45ca437f88e20ab4116800513622ae41fb8aaf17ea2a6c4f680210032007c0088423084a441c1bf8aa688e308b400282ad13622ae41fa89ec87ef0ab4116800513622ae44f683f5000a08b415689b113da08c4a0882b51572008400c801f0022108c21283f7116629d48838aa70f1250b48ef43f7845a26c43bd437fa82a477a1a2c7dd1abe281a156c22d136208b400f862d084610941568aa7220e0d1455782c928210ab600289ed04620ab45fa8a9b0b9613d4303891311be1a7454b846d017612f21a2c2ad0c3e18b475f42ad88462a5c00f8011000a03240bb8bf52592144a002cbf5045a26c454d80db0c3e18b400282ad15720dfc36792a5152e1adc9dd86a908e10ab630f862d055a1acc11680db11a6001400f862d06890ab611680db11a6001400f862d055a0d16a08963d05910ab65fa822d13622a6c54b84f3155d001611689b117ea2a6c30f801f0c5a1084211842506fe4eb4a08863505922a5c8838aa708da001455c86b70d5211c4938924d055a1322002c22d13620dfc36780db152e1094211801f0c5a50441649107154e2fd454d846d03760efc9d6863505221b7412084090f56234c40d93dd068a040404090052a6604d40028e14868b08b40e580eb05ee10842118bff068a225445a83f7243e484c22c8fa086ff08b44d88bf51536187c3168aaf06fe2a5c35984f38d4a108c4968aa7152e11b42789289239e4884211924d084249c4173904f020213262298fca86ff08b44d88aaf0c3e18b455c86b1045a26c45fa8a9b0d461084211842506fe0fac53a9107154e2a5c23686e924e21144926437f845a26c45fa8a9b003e18b421184252442132416494170fe637b41bf44c997ea08b44d88a9b0042006400f8011084610948838f4b154d11c600f862d08461094279847121ee488416684c922d511c6211842505c20fac886847114e913ce00f862d0846109463791cf09930b24238d10706ff3f445534311884604bc54b422d89920c4411684ff06f611c45fa84f306fe51fc4f98a0709fa20241d489dd0f1a1696037953a86ff0dec279847117ea0dfc2d289f3140e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e2408b89c709de11b4302891111ca241478f9421136e07fc00283f12859045e5fa89b7080227542108423084a166c28082730c0a26e448889170eaa210449086bb09d203744b8823b017248ea025c137101200042108423084a08dc0258a0302ae15c42e185ed0c122b1c578891512221e2442888a311ca572c575827314da045c56b811d1e9213a457b86bb011a097208ec421084a09cc53680dd1f5e269208bc5011d92058c4b68237082e241c78f846d040e06bc0d984cd099e10dc21c87e3070a2fec414404b846e04dc40480010842108c212804b109a214447d89152ab2182427585c30ae2055c08e87dd220e536c2dc910f13d208643f889f32a521624262932d13ed012e09b80010842109467e82371012151420b8421084a045c2b885c30c1224544888947009624149b3818713ca25ac0ae8205041605940af85ed14ca297c53385890f1250842d3874d124211cc11687770ef21964292872728cd045e09a8157030a058c4f2404b846e202420b84251146012c116811702c61d5482b94232a8e06143bb8253023218f414e865d009a04d401492f30ae221142e18877022221ac3048e8d060224443629528822f2024025822d11fe151421289e502ae15c42e185ed14be299c08b811b0052050c42288ef0a4a4cb422c8d68845b1c243928776822f08dc4048609122224142108423084a0614076815d040a2994a10858908da1fe4530807109d203744c2404b914608dc2108425009606140b189e502ae425c22990a0809708dc4048545082e109409a80290ae2170c3048911123a012c08b8143108a044413c822d036a06cc180896b00d2209a180c75520ae0d443bb4279882e108c21291070bda27a44b389e50362148caa3404b920a170c0148545084610942d3822d220e17b44f4811d13ca54a43bc905710c6551c18086590232012c14e82790286212443f422d88421094533942308b2117c91e41378a8a108421289d915fa08dc407822d068a170c304891510a2228c4a381370b3609cc538905726ce508c3dc8567030a2ddc22c923c8f7308b4407823726ce508c2b3818500521e1631e88d6826f276411b8afd101e0d142e18609122a251c45188510a8a10842128785026e166c2b9827314e2415c9b394230cea159c383845908be1cc491e8e0512711e1611b880f0b86182448a8851045a06121a2c9d9045a2bf411b8001084a15c409a8157140e4f643dc422d884210940b2816304590006391800113b22bf411b880f068a15ac7328af30f0a18242e38ac88f0b24544a38566868b000457e89d90e46281c2b58345000a295c3c2894b0acd1ee640782370c12177c5644785901e08dc2108423084a24644e6955915e613aca6d85b9221e069410c87f115b23c842c4816515d9159e4078421084a159a1a2c80f046e108421283450acf1ddc71a84cb8eaa08b21a2c94b129a246446189cd081e2d2c1f28a92800315141a287b90ad6000217fc421084a28bc1398a46823b108421287530eaa452a000c723023a0dcc000411d9012108421184250bc21f744d68a03220e536c2dc823713d2069410c821b0fe21e0c3f983fd09d216244f989f702ca1d4c17f89e1000a04744a742ff8d8e159a000c809003e18b42118425107e0014163800107ea1f6447389ad0d3a441c11b89fb0c121e244a040018846109426587830f121e142dc8af113f6273c17f81372416487491580010a4d20fe11e93b7123a230c4a747b9868a1c8c2b58e650f7204d44048421084620fc9db86050c120354275823b046e25c4a548b0319e120fe73288091226247449588c3133208dc4a780d5057e06ec42186a3107e1eec1f5947f1515266673289cf0f121eec1f583f1137603544a8c1bb057d0d162b5834502ae254473288090e4642342e48af1139e08dc21084252b1e16ac4c9cae704e6299a4a8ce6510121c8c00f862d07d60fc400280d5058e0afc0dd8a8713761e242e4823720da182416e89419706244a3dcc5c90bba2b021a2c56f0689132e8b68d4d046e26b21a2c8090842108c2128345210e421470b908b211a17843ee89ad29b616e411b81a50432086c3f887830fe6162427489f7099627ca1a2c8090e4625041a283f5135a27ec11b87890c12244c49587b905d241ea4a0c8090842108c212910729b616e410c87f10b1225441f689ad140625044fb495190122a3c4dd8a8312831d4c0b2823725cd239e1fa83eb13d1234e9ef80d491771e743e948b58842108c459c5130a3a225606e84e890871ee441fc78b0f122a1a247c0d1019e123a41cc343065e001452348359c9a4b4c275850709e62b12403c46d26b91e3610f88008ef71934afa474583760f62374c0051415199e01c854d19d118d6283823b1e7515761dc80d489ff0094a0b44d18d861b04247ca3b17ea2aea1fbc6c30d822b5c5fa8a528623170c2ee85c715fa3abc578422d94e209cc576422987fe100451740d5862227b41148ab9000a28dc00f862d0022108c21282c701aa2a9c8838eaf0bd629d454e8a9701920adc21380bb201d03560028a37045a2a6c18889ed0462035427580210032007c00885cb0c0e244447283f6845b0c444f68231045a001451b84211e2e2abc54b86c306461f3a188c421045a0c4454d842304522ae406e802509d10c461148ab9000a123c1888a74891f) (ReplayFast.packedGroup 6 0x2bda000c00102a2132a0d8c0250df1054608a81b3102e2ea448e88c3122a23fc11e858d15d6045c2088331063e02345138a5302a20cdc4d24151886e036c9528ad7287229b208bc11500020fbc1168a02822b045c0a881150b1a00041d18a1f099608a41988d18822f054408a858d0452000453287550362077413c81170102287c33e8edd148e2d7c00241178002054408a858d14ca08a40d881dd04f2108408b8e7c84f32b3c114899d04762ebc0688917108203d441c8ae91036023484841dd83ba08a6211850b09ea14244ce8acf25da2ba20d8c06702a204542c68a65084239f40d881dd97ea291c76e8a1f03ba0ed406a41dd97ea291c68c832b011a10dc4ce41b180ce145408bc1150b1a05445678001101e0914289827915ce2afc2e38605122223944828f1f1e3a291c54180db03ba589c083411582a2000413c87ab0a8a108421184250b3609cc23984cf09d6045caac891111ca2414291811525da159caac8915128e228c4078421084a1d54a1190570eee19d422c845f0e0e1cc491e893911de556a08ac4eb2ab224544a388a3123a08dc40d8421084a09cc40787ab0a8a169c0b195570a36093c02680290a2a415ca118421084a09cc2ff841717ea3d2436682ad0452033411188010e9a218c3bb81150e0e18f439889390222209c0d883008b4f01c44c245238002054421084250b3609cc23984cf022e169c275880f2a46148c4c285151e92297c06680b92bc9148e13c84eb2a46299caac891111ca108c9768a6114be171c2368f1f1f920bfc2f885230009169e2759559122224144728279003200442118067010a548c976856794ce298452f85c71e3e3c7417f8a59000a0774291d4c107de279208bc00104f211cc40d84cf0a4625c408b857b0ace26ca2bdc67d16a1159e000827908e6206c26785230032004404289710a2a2fd42108bff07522d3a291c9cf09d6203c0108019003e004421192ed138e27142e3846d0c0a244448988e511be3c7c4db800527a62584a2a869d137d133e239861f0c5a10847a7844e88e71084212859b04e6000421184cf2262133440782790042006400f801108e6556430289cf0b8e2712239c80f04f210842118425122a24444288e7d00ce11cc4e789b9022e274c4e383ff0cee1b0494b92870b462482239c27926ce299c5358a6108e6297a156c421084610943f887f30559146e11b948c899f000428e8025116911ce28295591222239423694250412547a105d4a901a907762f8820a82a307740a8850b0a0226520a8c1512b9600044078c03123a230c78a80d5066e4c4a0a8c1dd2b96000413c899f02a2170c2f88975132a10e426541518002572c212874702a215c20eec421084611cc27581dc899b13d42848ad489973c5406a4473ab9611cc00044c58be215c2239c80f04f210943a3822d1e2a054401280d50ae22ea42e18915122223fc472843708e6131421c89f308da15ec21a82090999131621b875315a252141cc8a6688e710dc3a98abb290a0e6452f443987de2e8a21bc421084622521a8c80f13990d1606880cf13e62fd44f042798bd63aba116c5f1084a1d1c81a420b9036007c008879d03761f4c2b781fb01ee0312102c421084a1d4c26541e3847616ba09bc1370a122be20eecb03168106ce210842309d6142c27a89a516062b5a08bc6310c3e18b43138421084a1d4c3aa89cb04e626e2000c001075e045a09bc4eb09ea13cc56c4117822e2bf40008a2b0cfa16345768753101e0eac3bc80d5129a0cc47184117800216344048137022e07745138a210f1217240d984210846078c488860509d613d45818a1a83c7287c3a981e3073228320f1c8fb0842108c1ff8921290a1aec44a8a1a836720244be8c03123a230c7d981b283bb045c00081dd15e217241d5883f01a90776000867d0b1a10841d580d5073207740d184eb1cf9077611e8b5f09021d545324137800204dc4ee8a030b1a27dc0d9867d047a368424089ff09d613d427989f283670eac06a413787ea00040a884250b1a04dc2b893bb0bf2109430f801f0c5a108c88382c90d6e589c58741378bc220241188609122a251c21184250e4615ac6a687830f1216e45738af1144219f4a5a411d843633fa08bc5ed1cc903b633b90ca809710842118ccc8003108c2128001026e012c0e581170366441c2fc8571026a047407641b38366045c09b804b03ba57cc06a41dd8bc220241188609122624ac42d891511460774547840b000a28cc1ca83a914b22844136954683bb0fb41a78ff90d3a4b0a0d9c1370096178440482310c1224444558001084610940d995f3000a28ec5609107172229e2076c5e1101208c4304891510a21084212818501da058c4c941b3839610942cf811d026a078a0d7c421084a29841398ace82bf1084212851a823b20242f082310c12244c42d83f503b9045e09b804b0002008400c801f002227544e285e1101208c4304891310b6072c2118425022e25c485b80b71376441c4e785f9035a59142b84117846210842118117138e2fd478b8b03136e274c27586c30d422f3208bc5e1101208c430489131256216c488890511ca22ac211842509de201c4e7910713760fb41a794651ff2222c15a84a513a6520ca0889b6809704dc40480010042006400f8011084a012c4d681570ae2170c2f689c5139e)) (q (ReplayFast.packedGroup 6 0x1e546f68af283570c041f68115100a1e2c0d5823116461d4434e80b105fd0c060af81cb00020d141f383fd022a007c008842108461094571820515922bcc3ca880f06a223f4184891115da1aec4828f1d15b244c421b84e9035e030c180821305fe0f9437b832e87cf0f9c2f485e515c50f9e56485e715790d160af800108421094188432f882a0352180c01f0022072c06182ff0d3a057c08a83010356203c1188b75164626a2180c11500022b2455e823112ad0bfe000815f039617ec08a8423098e04bc1188ac907da255a0afc15f084a399c00f801101920bfc0af855f0436083c00081070346167217fc15f1d5e170c2af81a5084a399c1fe811505fe27c44ba880f04761824283891d11860d14197830113590cbe2108425251e218c8a54301901e0fda17fc01f02be00442af821b034a0ff408a802100320bfc1808995101e08c479c848f123a230c19783e7138a0fde78a88bf01a90f9e2108425251e19ca197c421084613ac27e84e315750c0646e811485ff057c75785c30abe086c0d283fd022a000455e899b07ce203c5ba92f107ca3bcc06a83ab139103b640680ec845b108c212924b2516153c8524203822a000421084250459057e08a80010406057c56e8ac1101e175c17f899f0a0e08ec19f860d1496247400288c3117d0bfe1df801f0c5a0b242108f172952504456880d5149613bc1f1831f262d057e101830101aa52a408a8001101e0c0400280d5065e23f400f8011018a0ea49dd93b9003e0efc31682cb084210940af8a3b157e286415b827307ee297a0afd3b9003e0efc31682cb02be0bfc4c08a0b08231d542bd415f856e0cfc4be815f07ef09b488f8d611d4d0cfe283823b175e02e448b884124750cbe55e900727be27d2180c00106020ca62e28ada86030f8ca2a42798a42316a116c7530eaa20ba101d23107fa04540008421084a08b40d78abd158a1344560899511fa17143ca934b06022afa0d9c75514bd06be08a80010842108c21281b3035e080c56f8aef11fa2ba428e9130840706cc0d78bf52462080c3ca8bf524620ff408a84210846171c2828605123209e449286bb0a3a138213cc7530eaa0bfc41b815e84070004210842315ba292c4cf85d70a0a1814067832f06521b0c11d8e4d122e140c42084a5096a03d422c9238836748c400084c10a3206cc00284110d8213c41018add1496267c2eb832f047644fc7268503016224ca0d9d231000206cc1018add15de267c2eb84ef0c0a08f41a1913f122e140c4208278845b48c40008151035e0fdc11684b9000a036c0d9820315ba2bbc4fd85d709de08f40d583e527524ebca2689cf067e02c4a1a8a20897348c420886c10406401c4fd441195de293c1e4c4ef06f908b60a881af07ee08b41e486c10d8e293a1e4d23107fa0454000820315ba2bbc52585d709de56e44888919266a0fec49293df01aa0cb49ca83c915c90fee21084250ea61d544c943f7a4620ff408a80010842109455e8ac509a22b0447e85c509f61e5455f83012b7108b691883fd022a00042108425000a08b455e8ac509a22b0447e823d0b8a1e5455f92ad060309cc4888c5f14bd08b60028151035e48c408a81b304062bbc11e841315de0ce400242038b8e13bc2d441b38fc21b04577823d09de06d448341afa4620ff408a800115962b545688abb11fa14142e28795035e18143aa8915123224944a386c3147e0014a1186df12c105460008421084a10dc3fc8cec822b00042108423084a2b841168ac70bae04541fd8af724620fdc28295b91222244c4958151151e104444581b282a30fec0008423084a441c10185f302a1080e2128423220e2bc456383fb15ee14140008ae10bae56e448888e507ee0c042398ad708da3c7ca128a530406001423cc3390f9d11ce012843688232b1c1fd8af70a0a000457085d72b7224441fb9231022a08b42108423084a0fac0d9cafd125a2bc43ca81b312410fee2108115084a0fec57884231bda1fc40008cec87f72b1c21083011e2e2b5c277800115c2175c211846d295203549db891311be109c25c84bb05e6481208ac301158e0004570842108e617d457883fb1e2e045456b43fb940611cc57881ad08220fec118800115c22b1c2eb8af72462141441e92d3123a04ec46189d51e2a391c06a447394062b1c2118425220e2a3c2399231200d11ce5478411140608c4180800115c22b1c2eb84211e2e2b5c277944f29524e42208ca0301762b1a1fdca0304620c040008ae1158e175c210842515fa17ec23c815112223c5c4828ad7100e2bc4188cfb505590c064d28ac70a0e000457085d70476181c48b8841017248ec5298bf5000a2b5c19b8c7e855b108c21285c11c1616e213cc4a518fd08b61fd8401000a294a114c50f06761bba0d9c74d19d9054600086310c3e1d2c5638af700022b842128afd1e1a178c3508117a54249942a692a8822b108c2e6846d084e492a000c11502a2269408b800514a6033c00089d5158e0c4403880b90c69045e08b8151022a06cc56b89a528f613ac28784f315ed06ce08a8151134a13f4a3d4151822a06cc0a88a53000a51ec08a815114a6045c00241dd804a4bda0a8c1b3022a00044ea823702a2035440b8ba9022e0c7c9c941b3822a108421184eb16062b5c2778ac682a30ea408a800113aa08dc5138f692952) (q (ReplayFast.packedGroup 6 0x4934902842305d246ba0a8c1f12c4d047e2138136822f04dc2eb8137022e047c21384250846441c0288e6713d208c42af81a50f36045440786051226237c42d84250846441c4f4801900225504b1380bb201e12fc16e81de823f109408b800108420c4208bc005022e108478b8001023e17cc30f801f0c5a004421186b7018a04ba08fc0051e92086c5fa801f0c5a047c1639372823f00142108f1717ea014408a898d067e28ca08bc0b7026e014408a8001101e181448a88ff022e29f4568811f0bea17cc3ce9493047e06ec202801f0c5a0044163814d2c7a07cc53080c50eaa09e406d88f3159d047e08a880f026e0004318861f02a21d2c56c87290f12047c933415180a229f478a80d5087205444f94117822a203c3028915128e228c05b800500a211b41fd8a87040a045c0af879d10361f4c391877682bf04541fd880f0c0a24544a381372c562bca0a8c1bb19fd045e5338051150e04541fd880f000217d42f9961d11a60d1ca11838108ee0a6c1d78a20816f00042ce4005826e014408a80010842108c21281171516441c57785cd246202dc36d827314d60ffc3aa815109d6181448880050b46248435d88b4800b045409b81172462109421180511516441c00080b70db62bbc0a884eb0b9a181448a84271226237c451842104e629ac002924b097617cc058879d2c3a0d1c82b89d303422c7a0a8c421084610948988ad509de510a05bc117084a108c0288a8b220e2bbc21080b715d205448988ad509de4a0a0a8c117084a04dc21180511516441c57785cd0002109c92d92490be611b456a84730a3902de08b9231000a04dc212842300a22a2c8838aef0b9a04540a880b709d6181448a88f90ab502de08a8137022e014454584250846441c57785cd000a054400080b724b6492492892610be61f3424b925e816f045409b811700a22a2c002815103760004318861f016e1d2c1b4937682a31d4c2128423220e2bbc3948af90f3a5874b1e834714d605a413c890311520e0a05bc423084a4a342499298800b045c212842300a22a2c8838aef13fe06b409b85cd022a000400f8011101e3ce42fa891111ca0014527965715aa054406189a302be02dc820854f106900162128423220e2bbc5fa800515aa13bc21c415f88461094945925b093e416208bc13700a2187c316815f055a045c0e28eaf150e173410141c58b860ab40af8137084a0bfc5d88301038a4f7c23b80d4860304d408a880d00a200040108011084a399c2af89e902b60694107821b0a0a4b4c05880b7131a066408342ff8b861f2417f855f041e141420a896101a90bfe2e180010bea4f7c06a850512c10ab60af80010846109488382ad05fe0c042fa83692c390c0617f82ad084a108c883813700022ec42fa83672c390bfe15684250846441c00085f2855b04dc30f862d0bae080e359842303c7479c49491ca838b00042fa415f82be045a0d5c7f10fa5057e19c83230676001406a93511301045e09b80010c62187c21184250e963c340af9107165217cc3528425022d057e318861f00021d2c08a880d026e01442118a930bba1ca4350929524da4aa408f85f30f060ab209bc00100a22a0409b8ae302be2b7c08a880d038a109421191070bea06aa0e2d3df038a03545228bf5159608f43608478838b072c24585c30a0a181448888e5084a108c8838add1e3e078c5658473133506aeb1384a082bf04540af88110002109421180511502441c56e81ab13ea06b42e983ef038906ae000815f026e2b8c0288a810406007c31681bb292658741b782c7068e170c36793b7122a228c23b8331066e28744cd92f704d609ec1c08a6282bf000408a800501aa2914a54833f133504de00080511502045440287ab0d521094211910715ba17443c48203084217cc09b83511222244c482892b100e53bc56583f317ea0354522840112421aec36184e909ee2b7a09bc0010915014602880010356045409b880502be006431384230bba0c0435482ff000a03545228d0b07560e541d489c914c60a3c50e826d1a3e555a180c15f026e045440281ab0bba1aa41df86310042007c31682ff000a03541658d0b241e45dc1ca83c106c647e217fccbd27da4eda0d7c4231a164a5208fc5dd092612744a0873a80a306ac09b86310c3e00040af874b077e04540108019003e18b420b86270842108c21287290bc608141b181af000a0b2c1478051022a04dc0d780d50002057c2f985fb055a1f9c9e54051a5224a8c933927d23fe462c8a4870d023e10b421786610d160142102c421084a09cc0d9c0010b2506ae0d981ab022a04dc00089f50e521d7c402878b040a0fac4ab87bb03fe1c42102c1ab022a04dc00089f5035e001415b89e0836706cc73281370c62187c000815f0e960efc08a801f0c5a2af456083290e5206bc00282cb14760adc8c541b3826e057c08a80010842108c2128abd0be637b43f882ff04e606cc10242ff8002045409b8abd035e03541d58596840b008400c801f00221084212858902e239d44e241af8f1608f4965413782be06ac50382ff022a08140008ae307fa203c1848af30b8a23f457681371222248435d830115b210dc56485f3142a06ba180c5c5026e0c04488430982be06ac50380010842108c2128fb51bd90c064828f1d159104de40781370c090bfe21184250f06) (ReplayFast.packedGroup 6 0xc0428c40eb834e03ac7df82bb061213f418089a081d70bfc0d380eb04b6095c12c8fbf0e3a4c6418989790d761fcc4d0821b07c20ea44c4825504b2263c11e833907c6455486f82d91af903ae13782ff034e095c12c871d06261fac10980eb082a284a075c1a704de1c743fc88a704ae03ac12a831114b60ed40d282b2862309bc1d4825504ae0ebc1d889bd15522ac2137c23b034e09bc18883431832069c13783110686096c12c919707824552188c3bf08160c0413c947a84df069c137825b04ae096438e931906261fcc2978a88861306d412b825926322b4a137c23b068630640da826f14f6095412c83091f820b7417790cc8613095412c82db05da4332180c25704b24c6217fc1a704ae096498c81a7036a3efc17f82bb134213f456942ff84aa095c31c42bb834e06d428784fb132d0ae62f09316855b0f8c1f789e680a3095412c805085272adc1f58a7284f32aac1f18a8884df096c12c83d907b6086c3f98ee2836b039c36c8ee2835f142c68c41a7835e095412c81c5036a31bc13782cd034d09be12a825904c3599c87b41c584aa09640e2820b04bf3fcc16890c684170b34171900c838b095412c950a836b188431781b50d6506be0e28a3507c60fc451881af14a906d60e28a3504b60074317820b13be28e48d9905d17da3d445188a3d091a205c11e84ef125a29240da8795120d082e0e58b1a840b1414101c5df262d07160e283a9141107161d68291075626d4105801704aa003c0e28203295208144bf41c58416095c12c81c5223e0a4c8a641c584be09844b481c51462082c1ca8a2d05760ae41668279055a0d2c1a4826e855b096c8c94279841608b612b91268417071451883eb07d229549ef89de840b020c0378f56840728245288255149a19e487a41c584b609640d9c3d9041e44541ed41af84b609649d041a5801e005c0424005800a320a0c2d055223505a64079422826b1d540b188511146251c0c290570eee04d45fb415f8afa39ea09dc3dd07b204de34c8e0e822f1bd437b870e822b1d7433640f5945201cc4d340d599ce4ed2061d031244a075484440b78b8216ec3cd85fa80eb52a41de4019a03e46bc25a91ce802300447ce84592419004622984511f51000600c8075000203d440a801080eb0044191833506721ba2025c2412a650046008801987620002008c07500220cc407a80008023030c03a804b003204dc0088421016e045400c8627051a108478b93ad01aa045c53040d5827609b406a413b947e045e27a811e81ab108408f9313117a22045d282a6816f03540008019002210841dc80b68187045c00089a30276157421084230186047a09dc0190022108405b411780220064075808700ea10845ff8001067a03d61d680d480eb012c00c81370c4e0a345128a0d022e25f403a84eb09f213cc50d4075800204ec07a8075136503d60b18f630466214c42080f526b603347a48a1a827704ec4d981631ec608cc42889152c0e57ec3038a2b01aa170c9ef8eaf2312277209dc0010b1e0ee450f80d5120204ec50d4151819e0c8407a4117a75a282c08b89b302c6108478b8a1b09ea57ec105411788423c5c50d86c70002163c4748a1e80eb047c2ae404b80960ecc000404b822e00043bf8019026e189c1468421084a3a040a88f17275a057c03a89b3143628345058a191ca2287c2c58a1d084e175c0258eed08b23a1203ac075136e09b44dc404b80ce00042108019026e189c146815f049e1dfc3b78417084a012c91e9241248a1c1414e865d0c7a286c50c891f0cfd057eb0c8e6b08b244d20a8c9d300ea289209bc39b0001045e09b8117136504ee2118bf525da248a09bc07500e225f208fc8171269045e0398970822b021c5ff40c389d62c0c26640b781122ffa028ccdb19b100863f987d2803f117c8be4005a5ae242a000c021000a27c40028001157a014408b961d068e007c08a80b700a2045c3ce80052c7a297a05bc237101e1d540b1885480a300140288a78804300140288a790042000400f817f0022072c0ad8237022a203c0028421084610948838abd0bea04ec2ed90ad2132165c2a682730b56297a00fc00500a2045400080210032187c00f862d002210842118425016e030c53c815f138a27c488383510bea24740d988c302e216243f4811f0d6652a406a83ef1189047e08b879d0fa9030e05b8241022e001402880010042006400f862d002229e44e28405292606ec16380db11e6164a05bc0c3016e08fc0028051003e004453c80c5037611c2061c00513e2001402881150002007c0088423084a29e455e815f132a030c88385cf101e06b428585f5016a410468892d2822f04dc08a811f022e05440afc00500a2108c2128a79220e2b020a8c1370bb2167c318861f00021d2c21085f30a5504de00280011579047e39481179592001608b800509d613cc5a04117826e175c08b813700a2045400086310c3e108c212811f0e96057c2f985fb220e2a4c39481af251a493c9cc854f03e2429a08fc137022e047c0af8423084a05a4924924f0aa2424c0a8903d240a108c17391ae82d3108c2128169251a1564851815120964724173921a82d3108c2a6854f214e054482891d105ce488a0afc423084a492c945854d2521047e08b81370846047c11683772216487417091ca823f045c21187cd023e)))) (q (q (ReplayFast.packedGroup 6 0x3d2212c04101a5108e3cd87d088431fb43f5826b1b9a089c95a816f02d63bbc14740d3813e034a12ec5dd04b9105e3318f368003000498d43fd80024cca1fdc00119110d7e000835e87ef000423243e7800253721f0c0010f3d0f260008e92838300040e043c780023b321e1c00122bd0e0e0008f1287030004a51437d8002527a1b7c0010eb50d460008f86869b00041a64345800230e21a1c00116210cfe00094a6866b000472741b9800206e2197c0011a950cb60009310865700049b44329800249da193c00129850c7600093c4862300049ce430980024c2a182c00126110c06000934485ff000499c42f980024cba0b6c00102d905ae000816a85b3000435c42bb80024b3a011c00100450ab6000863685270a4c1669012852743341688ffa84f30464383878e84df08743c641e1846e3da20e2c71b0a7506967308db682cb205c622415180020bdc07593bc818318cc29940838da242fa028c7130ac500768608d14802f2044a11400f81d609640078017056e4534075801701060304028801d0c5e0c8418f93df131e3d4454a848d153224b41e48aa48107003c12c80eb002e0adc12a90c70c4218bc3598292802f005c007905d0389005e12d825900a24e8400b808301d6096c12c80512742005c544826f14e60cb43618a77001e08f43528d7c802f096c12c8051274229dc00780c101d600743178f51295212340d28a73125a0c7c54285c7262d003e12d825900a24e840078151002e0f8c0418f510349005e0b2800f00a2054400b8a951ea213bc54c41a594f613bc53b416584de003a0a8c1510dba03ac12a86210c5e096419186b318dd054600780c104b6096402893a1003a18bc0d281e11ea252a40b2848d125a054411e8a7283c303ac12a86210c5e096454486b3056e52c20b2c0c100a20694007825b04b24e84075801d0c5e3d44a54848d125a054453d8a77150a32140f08164834b003c06081a504b6096402893a1003a18bc08093df04f23d44246892d0c5203ac0a88a73063e2ffa0d2c00f04b6096402893a1034a4d4413c41a5801e030412d825900a24e840758255003a18bc7a894a9091a358c496815114e629dc18f84271cfe05962f88a7e82a303ac1f18a9515320df4552413581ba4b82041ca890a0a29da00bcaab0a0a2a52007c13507c6003c156815101d6284c1d88ab1067e2a52007c2ad02a204d407583270576003c0d28a5a801f096c12b92b107320aec0a88a9f052203ac15680cf026a100400b800f137a020c119806f02ca516412d8259078e0f0c7b642bb87c604d20d2c26d03490ab60a8813507c6263a09ac25b04b201449d08989026a29cc075832b04aa29dc82e80b90473402c16a8ff0826b04d4a3f80c0826b030402893df0269054602893df018104d609a8151075e005c12a8257001e2f0a0a8c151142504d612d825900a24e8409a823907620f8c546423984b6096402893a1047104d612d825900a24e8409a823982a20f8c5074151802e095412b800f1732068c0414135902203ac12a83af02a20cb411c896f046a103445e8135072e260a11cc151034f08e47bb415181d6268419583af13a208f440b825507620e5c9898af5034e29a2060c2ad02a2096c12c8051274203ac15b89e704aa007400782bb07de0b5416d8a7326a203047f842bb96360712156c151059e0b3416c422da562166a0a8c25b04b201449d08151055a08b453942ad84b6096402893a101d60074007826f0182262415d83212015054612c825502a20fa486382ad1636082a156c25902a20fa48a6426fa6a201420a8c26f00a203ac0a889fd0d860c8c15683e313d63c541d683a9072a26ac50089db13c609b40b1875506090ab6075815113fa0c8c12c914c82a3096c12c8051274203aca54815113d509be075801d001e0304116826f13d625cc1d68a01067e27ba114c6c310264d54443822884df0fa40e2422d84b6096402893a101d6054618f82ad229901460758051056e054412c91b304de45aa028c22d00a203ac12a825914e60c7c8d98c6e84df096412a815101d60adc86382e50d3a31ba116c26f04590a4e8b582e518dd09be12d825907b206ec58d422d838a05460a8805104b609641f883f505261d144f5415180a2096c12c8ab702a20f8c1f78a910e8a28120a8c0eb00a22adc18f825904de28a4116826d14de0544a458a90845b03ac0288ab7063e08b2137c051156e09541cb83af076209ba16cc0eb04aa095c12c90d7218e0be485d426f94de275c57d823510222c340d3c1351179069612d825704b244741e0912481eb08fc0a781f680a30694310862f00a252a435880f4834b0ea4310862f00a252a435880eb04aa0964511831d18dd054612d825704b20f6c1ec87f1226503d6075825504b20c8c6374051875203ac12a86210c5e096478180510d6231ba028c05101ea0544039826f034d05460078017010e06944bc40f580a2003c00b808704b6095400e825901ea05440608ab505760f64107947c8577279c05a898882a3096c12c8745001e005c04380f5131203ac11d850b02a24b5c404860c81eb03ac12c83eb056e3dba028c00f002e021c07a905d23660142137c25b04b20fd41f58a0f0e8a276a0d3c01d001e51fc06081c481d7069c12b8259223603aa0dac6790de1069612a8257173103ae07581a7036a) (ReplayFast.packedGroup 6 0x473c24991b882e705cc09945e38a1251822e9c50b023d05be203816f00611746aac931526251736407823b00e623422e2c24501b600c22dbc05f00b600c22d7c705099d16ae1e980308b5319949c5890c8a930794018436b86d615248578553212d15262a38549213d0dae1b590b48b4f02a401845a38206089a2c7d1eb2372117c2288f8f0a7e4712268d0252036117c2288f2f0a7e4072001c00309a11236001848c882f000c20b41f5800607d208bc003022d15ee00193468aef000c34645678006200a2b1c00312b114ce0018d4e87f7000c1fd4527800646f228dc0031c1913ee001879889f3000c92e4139800604e227bc0030e2d1226001870e88fb000c824447580064ff21ddc0030ec10e960018e88865b000c737430180063852128c0030e3109360019518844f000c196412b800604aa112c0032901085e00193a28283000c97e413f80064df2090c0031e4901de00183008093000c090403380062002018c003044d00b6001848d0891009e5de851a800717fc016800303461652001c0310006235402486010bfe00b475884511bf601dc775849f0c7e0504013803700ce122412885450ad615842998efd1de2231c46688c90e0a046c477884b124e14ac26792f30aee1cba018c13f009237dc0a08e1f00623ba424482511e16158476b8033127a21247258ebc806704fc0a0848904a201247858545005a085c0188ee909ee1cbc3b78032842f00c4774863d00050506016848908ea094209fc4f91daa18042d840778ffa1fb43008ebb1b610126585802c8063158c016c049005a36e410b8002805b00b47178030805b259401680491b7200c66e582e11b8500b60a08003005a117c76a402d809204fc00180310c1e17fc03b8225005a009c10b824d0c82351c22f886d10e621d44778595083a122412885450ad615847748ed709ee046c293886908fa20c2112c4891bc2094203bc00300620124300817f033600b410b82a31a8e21cc41d8dd900ed085e22f8e3e827f04fc6ea8e2f1da5050627587fd0fda050437e92b8828313ac6f54049828201242ff859507764e7a024c2170282000c1558893052237f42b380370c1e117c11287fd0632122412887ed0bfe18042b08ddb0236185446a8dd309f6111c6bf86f90092004c6ea8d83074a36fa2bbc22b2605159e001845f1b85087e5d982ac842f0504001860f0556224c6fe829106e21ff43fa821f0bfa18040168dcf1d2a00c41b28eab07ba046410b8eb31da60e9489d8e76874b10741278099254d085e75e8e9505d23b920a0c1410ace37f400183710fea1fb41b9802d1dca3af43e88ee90c761ecc24482510bfa17e42f981cb0ac2235c76b41418ace000c2fe86010282085c99e845f1bc612746ea4217800637f42b383730fda1fd43e88217091209442b083a502362f921d2c0030c7e37f401b87ed0fea0dcc3e882170a8a10c4466884b091209442fe87910285085e244857704a105062b383a506e20dcc24482510fea1fb410b821f0bfa05021d2c3710ace1224128856b0749159e6fe800306e2122412885fd0c023acc9c68b9d0ace15ec2b5856108be372c6f38ddb1baa392c9ac855e8af70dc49c684891e1609422b3c217043e07cc001802d173a3af40e9848904a217f478585f90ad615843d58ee90f0a3b5a1d2c48904a217f410b821f03e61fb43fa8dd687470e941d1859a8ac71224128856b0c25157e31f86708abb006c164455ba5ba23bc44b402d8ab600dc0168db48ab7387c0148dce828b192c0a2453b8cee19ec60a45338c7e00dc218452ba5ea00dc43d44f38ef61934a249046891312242794525960e30f2244c5250b86085c10f84890a5607da244c5c3042e087c5f38488857f055c15f452f96e217245b545258b86087c67f84f28a4332c42e48caa810f00ec0628013010d13ce29084f30b862dca244c4890bfa1492295c5c30fea1fb40ab87d30e7e4e12292c5250bb217146ca45259b1a17246c345239c362f72290c4890bfa146e28d8c570b92314228dc5cb0bc23652279c4890bfa13cc2ed8c4289e731442e28c4e896f18ac30e86b2891312dc244860109e6125424d874089f7180428944b79d7612da279c4890c023b4c2538d9e89131ff43f686fd09f618042fe84f309123b4c27d86010bfa13cc2448003096637fc28a810118b100c6026804f006113ee24d84a3092a170c3fe87ed0df2000c3008df71daa14540808dcf0a3638fc395821f01ee17fc300951b088e13ea28dce950202373c1668e77266e419427dc4591da113ce27984f98ffa1fb437e44f389e61a4431184f91c4613ec77545038012389a27dc4f30d2213e400184511da513e62518b9d0006188c24d85ff0c02111428a8ed1020217da27bc7050e0e3b5c6ce8eaa89e71fb430d862f0c560f2225bc5fd0c024cf42798ee5096e37da279c4b10966381a278c5dd12c113862d985b689a3100c4118716899f046c2a78524899b19242a984b10f6227e44a444cb9d0e0d8a263c0b529f912ee25b91b88973112c73e44a18a0e177498b40f3847603ca248c85b1f85123e1d78084891b018475b448b8bba20f2193c81d092107d619381f488f30df40fa4473815a1a6c1634471837603da236c51d09c911960728022887306f42f78cfe886f0fbc98b442faa36041a216c0bd017e05aa07ac5ed037a)) (q (ReplayFast.packedGroup 6 0x3c3258f3108b240b473d866b1cb649e418e43918d5a206c08b87c10c3d06a617082e3206e40ac362818f05c20b8c2bc8693205606a413e827f0c820a84228902d2b22559c73d8fe5206615cc79186b710da193c47785af207506a617182e10c961b12015c5790d26063c0d480db0dbe1bbc2bc92cd031e06a406d869305c2102437881010d6a040c359829f0f561864327839104fa168c317920d1f3a4844841802b08b2480c73d857d241215446744709ab0e16aa317c7ab05c20a7c01c80110c5e117c91b9217211e15646748e7b0afa48b2317c01100723d0c7d68f9f0ab233a473d857d1e0d0e4631782192b3e0e449bb46f18dde15e40c781a905c21bc435a8cdd01424b34204800f01fe0d0c15d857b02524dda378c30d014210240078cdd007603fc02b8759070605ac2bd416f81b603fc02b875927020e0c0df816e8ddf063c0d480db0af21a4c36f82e105c640dc37782af05c60b8432586ef9e621ba622f902a8c970b84171864a8dbf347418c462f8142063c204824d006203241e9804106f10a7e150829f1f5106a62bc82e1031e18bc0d494d70a2e18de31b8cdc8d8f0dbc03b41a98c5e15e496680a1031e0c2c17081a9001e257c13e86c70a3a3372363c03b16fa53dc0b585668c5f0b8c170903705c60b8481582e305c2116c28e90308af30b34170818f27ee15e498c8fd522c63c4422891608af3063c31782e1059a45840c793f70a2e15e422d8f108d7730dc359462f986e3474a0b420b865a1ada0c7c20b031e18bc35d82e92b391aee105862f0d4319d4874462f8416063c9bc862f059e0ba48698e0f0c4658e423991170c6e040409a911127061154884462f8416063c9bc90f705a6431c70786232c7211cc87a862f020204d4877938308aa43aa317c20b031e4de487b82d30c6e431a261c2b31959067616782e921a5063e0ce820b031e4cdc36f86ef033a082c0c793370cea1b7a0cec18f266e0674080857904161b7c26182cf08b64342261c18f266e06740808579041618bc36f40018c32188c31280011e9d063e0ce820b0da2063c37486bb031f082c26182e704be360cab080a501521b1c0828031031e3fd434982c500261a8437b86f50a2208943788b8d089211447fb46f18d260b146c1801b0026003c5f6832d063a0e2c3b3817c8d43082c26182e704be360c3638ff52ac20294054810500621a4c22886a11fed1b1e261820b05ce18d67fd845b1fe9130e105825f1b0602a405280132ac2130c082803121d218d4288845121d6161422346358416097c6c184c321d2558405280a9020a00c434984510d4243aa12fc25f059e0b9c7f7419d84161b1c31a80b1266e044c36f819d0cea1bbe16790d108be3d4a0ced07125f606740c781388c6b082c36886350d761ba617386e79e56117c7fa46bb84163d5c22f90e88c6b082c35d820b1c763fcc16890c71b06029405486348d8f082c36393370af21b7c22d90f5059e434236fd0e9059e4322363c20b0da21b1c36f82e71ff6118479546dfa1de11847ab46d1a1ea0b9c7fe46c78416130c35dc2cf05ce3fbc35d8d828987082c339424796aa0c7c59b420b85ca0b84123820b0986040466b82cd05c2082c99b916922c2091c261810108be3dba261c20b048e0b9416682e1098645ac91a80a10c53483c22f90711f55130e16682e1266e45a48b0845108be458c7b780590c51082e26182e105c6091c815903704161b1622f8f3084170b8410582e505c640e46c180a90d8a144481580a51be604140188451205a161475846c585c20b8c17290390416360c81580a9014a1a4c6f9845108be40b4798810500621a86ac386190d65130e17082e305ca40e41058d83205640dc22f86c4848f0b9416682e10cb21b4426194a926a21a8499b9229246a091c2308faa848f196436883a9048d130e368865905ca0b8426183b7011a517c3639337257248a2368c65905ca0b8436886c708e64cdcb1c8e0f245248d409a862308c211547d5938324311b1e16682e10d8d1b6e1cb95768da3196416682e11dbe1bec99b86c78af245a422d91608cb30b84171903720620b8417186588d8b3cc435dc1a325f506a6063947f03511ae65c6828e85170a2c334832d17191a8635a916a89872cfca3f80c6848f0b941708161048e03fca5480f9082a1fac27386a108e64cdc1ae92212452486486184c3257632d2350c2e5059a0b848b5857922d2458cac586e7054245942618cb4848f00ec59f947d28fe091c9b0468d84920432345c3872aed19d67ab845f21e91986228866121d519ce877845b21d11996875845121d1198e122810c8cc319acac3465988b640aa325c1610c7340b4228902a8c6f00ec9b5435d8076015c1ae4635a5f6067e0c8819f00610d7670780a10c460d741614633a1de18c6874862f88b643d2314c2cd041600ec73886288c5b04fc1474629810a067c0c8862782720312310cff708a23fd230fc13f055908be00787f308560c4496a822e8c2b06440184613849a03221aec00f00460a3c0df835d0275183e40d86f8824b04940114607838216f2300d0df20420bb48d145ff825205f2237cc9b2389107e20d841f237d09d62378274852750cc058829321be0b5c8aa41c3838617f60df80228bef0e94a8d4499a03646c424c91ae8a7f113c29f8cf68bd3099c35b45e5997e) (q (ReplayFast.packedGroup 6 0x3e8a325c64b242e115c913464b8cc2192a333c421001e0004133818f06320c5410d913b04ca0f9c1ac86930b5d199616782e72021198622a84611f3d108615580008023004421092028cb300041338e3c8c97116490a46399faa39f22bdc365075a023418c8315264e086c2bd913a85a70b4c8b44637828e0cba31acb4d07d62d8a19bc5770ac61ada190c3370642334c1f58cea8c671db42b142c1a5de40120c4c2c103110d161a28c8d058518c68b482d3246918be7d582d31edd18a68b082d3241d0cee7d582eb1e610b96172833706763562310c0a102760b0a30fd3a1024617a22d7d3770d6d168e9bb8b8c86733dbc1688f30833b067419c8b2a8af71f9c1ee4579801e086c109835103e5156e715800900160d941d68395011a0a34745881d111e105447886e4899f19a4470434d801e206c1a686f8845f360c34982c5002602a435b822f0d56360c162801301520cb4b088669051d0b8e1718337064233ac1fa8c1a85c7133c17143fb9eea3de424d8f70848f091c19b832119bd0c8e2fc85fb07c250ba105c001041607f419182eb206e40ac8178f31054a12748ac43239f5648d4907903924420a9424f9158833b067419183fa833b067462343fb99a60fa460d421f8086036c1358dcd267e186430d842b1dde505c06482c907be017c126420b8ca21aea0cec3f507d235e49b98d38831f0ec40464189801e099c10f40018002082c0c4819d0142063c1fd82e921d241c433a43fb8002082c0c4819d0142063c838959c87bf0a341be816d00610cce00a8382831f06240c7800106660ba43184333a22e116c881418f8312000487782e922210626105818f0312535c1ef95ad0a2a0cca1efd3ad07bd0626105818f0ab60fec01d810120e24dac04e8eef27f206222afc21b042607da1fdc55b031e00042af857907f64fdc28a43fb8416156c06386f7031e1b3c00792cd037608941fd832d0cd20c721fdc20b259a156c37b818f0d9e031c0dd8225001e102434983fb06163bbc062804100122e341bc8d2307aa0a341d880330eda168c0f7857a8b47156c105818f08121b3c37b80c71dde0314020830b259a003c34983fb06f20f5401981bb044a2e346918009051a0ec43b68515075e160c274957318ca3b3a2bdc587049915e68328f5a8abf156c28e820b031e06242ad80010812036c61b94170206050435992cd0c32193c7ad870906f1156e105818f0666156c3678eef2012504407f825e8ab70ccc105818f03123bbc8048eef00760e0c20480ff282e4b342bd81bf02524ddc35a43338002569c1998f5908c24402199c45b08ba3d7a198c1ef03d200c2130c29f06620ccc171419d8002067413044cf87e24d0a1efc0db186e1b7a0a0c10302810d7e06d8409017e06ecb0e824d065216dc16c816b0bfd0b965b6833916a90b8e58b83f516c5097e3678eef00760e0c20492cd0af606fc094951507b9082e00082e304be1b440c7820b05ca419431042e580020b8c12f86d1031e082c83282e70cc9097e00086d106be3fd412f845f1e55097e000937904be0b8c1af8ff5001e063c10580db0da2102408284511fee058485e858505ca00c21afc00126f2063c10580db07be1b44173835f0d410f7e0c4831886bf0004173937905c643a41058105031e036c12f8409001e114433090eb00620584172c0a9068623c2171c0010da218d400086d105ce19ca170c0591faa3ae214fd32307de0fc460b4251891209441bc420b853e0b9c0008ffd0dce0b84000829f05ce3ff49bc825f0d26063c7fa84511fee016485e81db0b063f34a6b913b25fe082c28b42e180020a7c17386351ff90b362f6824b00610a7e00086a1000243d4874845121d601640c782cd29ae111c2b9800105c2097c9bc956b21da43d47f986930c7e56442be906321e2046c2a78671118e23bc2ad85af21e60a7c87c42e1800218ca166c00121ea199400090f5059a018c3358e7b0ae61a8400090e900024de412f8693001e0b8415687012ad643b47f995912ace418c878855f27e6133a170c00104be4de4ab58ff30c9e43e48748d572b22559c83190f11c860f7c97a42cd800219ca0d4d26f0d6d000617282e100020b8c81c923503520b8400082e5246a0b348b582e32072028431492290df64ae20d4d20f08b6117c91481011f55050602085a301a616da015c17d00610006015818f000205040d4429f8c9e596a0d4d4d7275a14520a0c00f031e10242bc8693005600040d483fb06160b840509071053e0d7c90686412422004490190650cd6561c0af80c702823c1c0e590830aa257fa1fdc64f07221ada1afc579031e0c2c17081a901420004838829f0056102400780110842419433583fb022e0d7a210d21708be3e7a1fdc0110c9a031c9b581cb0082108422f9237211e0fec90b4421802219347a18fad1f3e0fee2ac8dbb02be046c78340018af206a40c7802b05c200049d68636800300ac0c786cf0dfa15e40d492cd05c21024007830b00023374050800f0076015c9b58023019203fc0df838107f64afc12684210bfd06a60d4818f0056535c9d685150cb106a601582e305c2063c81b81a90cb2419431c41a985c20b8c81b82a1031e00ac36785790d26102400781a90f56206c93783912076187c13f831d09ee40cc333902a8c3f00ac356881b031e1b3c17182e10812) (ReplayFast.packedGroup 6 0x5da10fd17b075a0232105c173013e0604000806b267e0584215917b064234ba0b9c09f030200040358b3f18f205bc01f80cb0756186ca9082c7064259920b7c09f03020004035816f048e0584175416f813e0604000806b063e08bc0b0ce0f0c364cfa04fc00f000201ac0b08173013e0604175800f000201ac0b0817329ae027c99f861908560c64276801082c3027c0c0800100d6082c175800100d6082c0b081810d9e1bec00780431dde05bc062420b881200fc49f93ab175a032c06d8285202e171430d842b25c602a416481bf0705058604f806b04160584008420b813e0004035800f12be337400892af041605be081821e813f0004035800f013e05bc0b9c03f019610ac1f38319002a4fd20b7c09f29ae0ba40c0800100d608bc172933f0c3210ac2768318813f01ac000809f007e4eac1cc8bac813f027c0c086cf000208bc0b980432649027e000809f02de26c449f416f813e0ba40c0806b05ca05861ca92d0813f0b9c17482cf08120604000806b12be05cc01f93ab175a05840658285202e1714af095f10c3610ac04f816f12b905ce1748181000201ac007822f05ca010c99f832100c64b4430d80a112ba0ca40118371037e057c0b94181800201ac715800b052e4e341308d8303020b3c17382d284c30d14000806b1c56002c00482610af651f41b2839504260a349fc88f1111e2e32130c3450d9e00040358e2b001600243288297001e0d94130801119ba1bdc1a6831525ca44ec349821b0b5d0d3620484cf0b5245c4335803311e21e841fe4261800201ac1a2836506761b3c9c6834d062a4b9489d821b0af24ddc130434d800201ac1a28365067638ac004938d099e0f24130834d0af21a4c9fc43c9868a1b3c204800100d638ac0058297271a194440d832d006623c472d8664869b000432886b6868b00040358e2b00160a5c9c683451b062cfc63c897b25de09249a88403020e397c74584ed00220b3c00f4345800201ac715800b0ca20a5c9c68365068a257c2ad857a868b30dc17183390d610cee3678e2b00160a5c9c68651186e1adc19cd41725de4ddc4784321864218c4314824708b604046e84321859e0ba48c6917708b6117c6e881011ef90c7e16782e92bcd0c461fa8bd485fb1b4c1958ab305910b8e012963e80d70004158806a85a308641a184fa8313311c1f48d3882ef387430a40ef847e07ca035c06b05a201ac0bb818901de06020c4c06b02ee0b3c17382d301df360c054818902ee0ea476f800104ce003c34982c517660c44077418980d60624168c2eb045f0ba41738660831301ac977817700020b440c481818672060422f822e8313360c34982c503120d942d142d180d60b3c17382d105a73cb4807845f20290b4603592ef02ee000432c869701dd08be81582d122c1060681b82d122d103be133822f22761a4c35b836526ed034e3f787ff0df101ae0c080ef01a601ac000826526d6091a077c0d300d605dc00080ef02020d146e8863108b618a2077c0d300d605dc000826501de027c12384430585091e317862919aa117c169419d89a64cea077c06b01de03ec0818011033a00c42c283b1075e166a069c0010562034c0bb83a91dbe01ac00082650022337437a80c7018a004c04f819d048e04e4a5b9587171a158c73142478762034c03580c7047e07ac000801106e6060e0f782e281a701ac000826504ce060c08080fb020600440ce82470062034c23183af06e60bee1d882e38b364cc42ce4247ab0e16143118ec30a221aca0cec3f91b92117c763418381de0606158800081df3374035c17700020994133800f033a0ea476f806b069a0b8c0778ab307921f9c9b5951680d70004158806a81df0c8431a831f07c62cca035c00104ca0674062809d013e023c0bb83a9048e031cad9933708420b3c148837106e60d941d883af0c3e1e4c077833b224245e48ad8e731ee245d4835916f049e1974026863d0ee61dc408c870700d601c40c08183083a20a4418831f05fa0bec4338b4d0d122f2a19dc01f0396109c19d918f22ba3dec8378b7700e21eac1f886348677117c1fd81ef0ce1067617482cf02ee0004132819d067604041b295e701420b0c31084438376032219dc19d05d20b3c0bb800106760d148c68dd108b645da1a2c07b001e028470782c30d320d0c1a2433b833a0ba41678177000211ac1b286211efa46342308dd0833b0ea4167817700020994133800f266e110c08080fb0206007c1b8837306ca0ec41d7861f033a1bdc2888667017a19d4339821d03d20cec1be469597e6050a19dc01f06762e3435b84450b0615da339c01f0ce60fe4018467585b23b0a339c6711d0600c43398ec28ce3117c338859a8ccf007c064951b013e111c338867308be0fe433346739d06199a338cdbd0ccf1614018419d859e4cdc080801f001e1ad40ce866706fa33d42894667967203da0cec0c9013e0672221c177266e0b3c00082b111190cee00787d305f2110c2cd42e5abd251a47dd84511f89007e80082e5003e3dca172c45108a63dea0c7c6b70f2e0ab20bbc18f0cce1084a6b92f70f7e0004210833b031e4bdc1d48319062a0294a6b86670a2e0b9434a81768677003c0c792f704ca39e41f342eb8676335417586e9206d14b6296905e8cc3417c79e852d88be41121e2c52d0789192e3258fa90cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x111603a855b08961114a8d92ed037a55ca3a2c0610bee546c126874489c31384ab940ab838202aa256c80927e112562568495094e40f23a5c04902b51d160de93568057085c0154741983e35522ebc7411812175c60647418bb6202a39dc0131b051c5e156866d8ece19b22dfc5bf0b8215849ba470d81020ef2374c001203637a486c407580ea1bea364c009002652cc065416b82da05ac1de46c58cea0b1a22acfcf08aa49fc2308fc488ab115422b8fdc8ceb02a40cf95208cc7000436244638d320b121fbc6750e1a30bc1f58c4a83631a6401940d39ade198ca9040758d92040c0808075103e144404083ad0e2e095499f804307ee186c69080d327a606c41b2932b1c1e0f6c0008bff0dd2118c01646c98da60d941c186c900ea207c04092ef1a424f4c1ee82c28d9301d440f93d30df21b2483392d907051cbe0008df11d460bc471b472b86ca4ac2384c1cf2556032a334c445088e0f7e30c8ef885870b14161861b0016032a0dfc40702f61dac01883d7006505865cd8caf0ba2326203ac511000206fc38b94a900ea0d941cc8669045901d60b080810e2e0f7c99f85110c364cac0d8804301a634840df8f6500ea064c27b84630dd3000435d86e90e121ca68dc91eb0e4f117c7c746bba3521aec7c1471da3523e0c14e912687bf0e0c0b0c0d30e2e0954040871d267e010c08180fb0142058430c861b059203249e993ad03764ad41ef471d8e3a06fc4bd93e70e2e144400083650cd20e4a38ec1bf12f64bbc0698d210e2e1c7412285c5260e13ea38ec08100e91c5e38b87188d8b1b148dc471b8002224238cc00118dd1c5e3698613037e1372309c0a104b203ec081851120ca184c16380090c4611220dfc08101fa041438b803f0196186c38c81bf02020e0e638800118ea4db20dfc0a905920b1c0df86cf07051c6606982172b8600c238bc1010da51c0628890650e011c361f183f118751ba66a18d3307d63572040c0810dd21bc60008cf68ceb0fbc1fa83e91a7902061d880810cea1ba437b86f50de20004386871187f2370422f8e9e8e1f2ec473f85711d511c3632883af06e60dc42ce859b0afa160c19b85708dcb4b34349933701421adc98f835f275919d604086e90de21b9402180d3075e0dc41b9859b0b3a15f42c2857108c613da309c0a12aba19d4309470980020b7449491528dcb144483286e501024bbc6388d21260e1c0616282c30c4625da378c6e909b91bbe8dc82dd229d1ba615880808dcf000481282db22ad1b960408001233e46a4158845f1f050206040800119ee020415980010a2219a235dc45f233d13760008bfe81030ec403f807b0102137415780010df64eb499b8d030d760d7433986fb171a12ac1c0c0f901fe3c5c97695650702502a36fc4ab0df50d7636f91a284bf097c1ae46df88b6467a339c0011cda0b5471b46018002437c16a91548a4b000430044dd8472020415784dc8473000436f823905da0b6c8624239800208e226ed3ad0d761b4c23984dc89e7116c27990e489bb4bb4255c001171a4e0c2274329a7060b46000844e8103040436980af072e0202057d5610955020615793ad02021b4c2888001065202bc5c693830dca0404369868f0d6e193c07e810500f60204007800105a2360ca31803100360efc3d383d502fa0de42ce9533177e151433940af8fe20abc08086d30dea03f4082851109d60204a54800f0522000435682f90f3a1e6c3e2866d22763acc73f8eb10b3a1b7c05784dd0a8a358c68c84f30a4a438a194c2af275a040436986f70dea03f4082851100f6000417383290dcb340c36f8d6308a2454416a90da8dbf0004a85432981020ca2369c0012566435c80c82f123551b465c695a48d8b000465046bb9036009437e46b190361ab41e144ab800239b4a878df0892712642558493203d1a861979304815f01fc03d833f015e0bfa344c9611aa919ce2b980fd020a00c42c080270c8346648f4864123b919a67ea8bfe891303fc33440038806000c24485708ce301c4596452b8ab214aa190c489064119a607c80490575199e2c284e8831b063430a46658aee1aca330c42509ed19660a580228c832d0c47a955a865309641688328850b03e407f803b037202f41424631903616a40194381817a46cc1c04329865200c2317c493209918a605e83808c4339742b84615827203220b9c01302e516be2c1859a8b53105c22587630639168e16c859a8363206c0d84223842a088c083457b880609244c545798b0a13da2adc48d089513f62db828688fb3bd4109847c89ef040c07d803088fb35bc311847c84c7190413142cf859e00ca199c0130665110e2468446885717ec2fc8561220d0bde40c83ba81d70bdc075840900660c6416786690519108609f828c87f715541b543e786d615649cb433380120cca1e4d2790ece0ab21a6c4fd1aa50d166d985710afe166a194c16f00650c8627b8570863f0ebc61a431580864daa175c12b26e90ba66d9803285cf105c22442d38ca238f2167c7690eca0ab2142c16b00610986164862b06c5091e03f80c8845f186c4ae421f8ab2155c932420b8eda00ca0c0d13b062905de34982ac82e7006c0be416f8b0e166a04fc0a911e101ae3be87810065000604f8181000201ac0b986fb01a6082cb32821f1a5e05bc01f80fd0196186c16395210152) (ReplayFast.packedGroup 6 0xc6a3b6c033082e1db23c2c0012372467c179901a8f071e0c5ef4733ab523562396c21b0635184639986110e5919660ac86588f071a8c5f1478180021a8c37647778d86308a3b8c0db1add17f697493c08947143c59643db87b60f7415e85fc87db0f944ad84a30cf21dc469d83ed1af51dce9b784e489df075c7f544b3a77e1f4a251c3e512b619e45f444958a0e13bc5ab40d381a6125425984a28ee32fa4624435786ae22923b4c7c70f820b3a3acce1909c912ce2598eac807f022c01f875900b2040416845c183821702096d1e30b2d04a6094812c8ec300b435a418996560622332c6650d690fee016858f0d690f9e4af92e51a5d0dae1f3836b0aae0fea33dc67b0ec11abe32785770d5d151e83a854720f11d9e6728cad0cee32ba268c67917c112ee268901b097646d2268c4d1096212cc81344d1a3ce12d4811401989a2006229ec5ad0a79128e81f84a3248d1d9675895650daa04d203bc00f00ed1d8e584850f17bd19ee33e867b1aed1d8633d8ca2830b061423983828e771f84a2e431789a20c5c00c471590321f4a389c0250d690b3e20382ce8dd7489482981d321511b260e38e1889a31344a44902689a31274268468d98822e2c63086971841163e012856289a3129480d438f8bde07ea199c3d31d2e0d8a165d3f726de433a01fc001007d08b602c87148387409483e91ed233646dc0e987b30dc9015e0dd82ca807f00fc1cd8057071e1c549d5805903860e0c364833329ae163c17984d08367144c27480899c32071cac2403f811608b4082838f0e2a015402c8365007e022c39d83bd080626c420a86c90fd206cc044438f80ae1b4a116c08b0dd6003c02b822d071e00fc369422d80ae0ef4369803f06ca2eb4116438f865e1a3218bc473161d070e8d481c3233d08565b3850f1b11048610a81f280af015c14b808b0e260e6c40c81212a420e3a090c08b02420c5a044c59d2b922eec044453b8a76319c33e8c1280af015c04593510e251d7e19583188e8b409487282ed2351015e14b80568e771c542cd876b2abd19ee33d867719491c366298d592be6366202bc05701165484389838f804a4bdc6c1823880af0ef41c78057080e1c3438992df1a46199632787c70cc91c4e38686b4862f54bc02b952d01b60c5a387c62b24b11c36016808a88df000423743fd801e0ff234bc2350d2d0f1e00783c688fb000459e40d389d6034a185c30b08f9173628585cc85c700b417147018002332a334c3f50cd11b962ac8b76860b003c18242f580020bd22d4c7a10b51171620485c48dbf207445d46c58d5a1aac00782ac80eb09ac03a430380020c0a34bc6c3126d19d601692da8a67101c299466980022222317c0011a050d361a68b548933337c6fa8c9884f30f0413c4493892612648e3849f204118861b083dc81d303a401840058a160012309cd5d0bc230f22edc80f101235ea24ac0d3250a414c24f925281a7125406943fb8a960fec930440f9f4e469c152922e864b02ac018412d825a00c2183c40f064a0c1a0e4c00f065d0226a9086eb0112166c10b873718ca07221f2c5db191e0fcc1f28c968bb7305c6778c068b530d6c1ed453f8c420de2288c5111e6a127479e4511896a127c7e542cb81520b2a1f3d39707ce4e9c1b5445198c61142255cfdf0bf111466ee85d90bb6315a222c5dd0bbe312a069c0d326ca18ba18ec6ad10360c7417c927887c3009417b43df820a03f401843c9879200ca1ebc4ef023d0e0614483df050d0d763898378867702f405f8022865b1cac2cd427382f218a2090d52102421e74478413f828e054c01140818016470a03acdcd027d0116958890d04e500b6016808100ea38ac0228297271a0cb416094a900161944b2a85111c724bbc11180090d2e0954000836506e60cec6c183d907ee2ffc31886690afa1f14387432d80ea00b40408297033d03ae69b83e91881034e9299365208100b61ae832d00ea00b435686ab1036034c007808107021bd408180fb07ae50444ae86e50f3a002407543d780024cdc68183bb80020eec16a914f08be3daa1ddd0d908be3d521c0c32d0de10d760cf832d805a034c080828b903609be000825f8dfa06fe366853e805b034c00081bf005a097c3098bfe805b034c03a81bf001e000435d867304be144437b86f5020603ec5c68e1317fe111401684492b0e160c137951b049a15dc3a283e10f51097e37881bf837e097c33980d300ea040401d8001171a12ac22780590701097e06981bf0002340c080835c837f034c08080ff00ea4cdc12f93ac81a700040698bff037e01d4069810b0dee1a5c0578239001e41943808d83065a1e7400985a8837f01d4069810b0a2208e40008b8d17fe419439d8448833f000435d40d3833e01d4356881b04721a4c057808101a61bd407e81bf00ae0eec3ce80eb05150eee33a88f0837f08e403a80af033e206c06980fd0d2602049d686c4833f01d411c8693015e003c04084510dee1bd408280fd171a1b7c33a93ad06660b249c0819f037e01f42cd83bb07ae54e401846df9ade1b12228d4a91e1e08e4069881f253e1b7c63692ed048a4dbcb1d870c81a701d4349808127ba034c6c141c388a246820cfc0890386067a3aec00f03f207ec01e837c8eb707042dd475387aa518a293c37d0a4d1d462e385df18211d361f183ef1861)) (q (ReplayFast.packedGroup 6 0x14ec33d83ef233d0636020818c829f32cc3ee413784ae018c0114133801e0be438a40f5815204a41e98260819703d405880cb00f210140a78191001e06e4142833b01ee025c09b40f5819601e41228405029e01f41e340cb880a16e405f8245029e163401680f504aa10b41d780cb06e618741d583650a8607a42b085c5026631e41978711066104de2b0813281eb16e40588405029e026c122858d032603d4235844281eb0eac2dc84050162053c04d819301f60cc4016851301ea003c2c8858d07321ff410587490e721d1c0008335104a1ac43b680e3026e1c6231ec7e90fe23a84a47440587321e8c2028001020201f42c6844f0202502c3b242a185423e3a207d1ad081e49ac3219268881f18ec31e926c8247048c20748a5a0fa117c7a04405848a0ebc1d5840504d200b49e888a519f510161d583af080a00b4454840918f21c42454c7a30086064c1228614880b0ebc2c68591075613ac20288a7a5a21372202c02d000210120edc1db17fd229606e85b0912f225c7cc845b1f29225e230845d23ed110e2218e7c9127010c064420b8c9e1d1c1054891858a188cac3488bab0e13a23d1c1a30b711d9e8c2929d05ba489a357c0190ece070a084c02d09d604242d84405973210122dcc245090300b4240810a8b531fc43f386ae8593364c9b782c90f4616e22bdc02d0af512062268106881f16a41564269805a09a463c44059aea047c64f8ca50cf612021f6c4051d220fb474f4333806204a4199420bac7e3a2c1054393844204cc07041d583aa103a0e1d1eb038646a2074c00f02da03a41c945c996ba17245b142a588ee2d52150cf6b05ba3e0a14dc2a11f710a6614c82a505363d9a444cfe109623f6a252cfbb1f621294799488790ee08e2313c0c703de189a339c6731d2109ee13d94d68abb031c020855c832f065c01f45438a8615c2427cd6321d112b61fa84ac8f731a3c3dc85768ebf3cbc14e900286472e3435b869128fa51fc10783228e1f53b43878d9a8e5f17842ef8b708d2f2c642ee8b1c80eb01d414740c381861a5a384c5dd0bbe305a19ec33d088907560ea8ce68a5f1c24297470fa9da177c63547098bba171c5bc43918d560e4217ec25905f917de2fb8502898f0004263433381520cca298c00f0ebd10fe36a843e89af17b4298422d834608b2057c0af0e5d0c2e10d830a84b70e5c26b412584b604920bbc25902ed060e11f818282833bd40a0435f817a0d7a35fc4d30e11000e41180028723095c1c842fd85fa213a358c1a317fd0f6e35886fa84171c3c6a0882504150d6e1ad83da8d7b1af435f886a90f721ec86c42d7a2c20b5c81544ef8002221c8d141d59e520a940ea84ef206d221e81082db22a921fe010963e90f7467c176901a8dd70df40fc414982aa052401140c381861baa2a1c1f7036e06f42a148778d262fb4a314309a77e0c22165c829038e0b2a1b1ce79018e524c1b1487587aa00ca434c7cb0f8a1ee42b146018c02468a433c5c717f11f663f487d88f4b158c3d248638c5a0aca1c5c407071615da271d2e109c61b542254855962a474a143d2d1219e0a1a0ecc0e1066a4b82061c1d90185173e2e78d949087159467e40a58152029208ac1a3076200fa03bc11500ed20fe0d18b7c907b068c01f483b8b0a166a221ce5f08850396072901a8d2f30f45c48c530d2e3072032c0650b35111eabb8305a7ee0c12071c98701c6039c2234839a12a42ac22f8f46906f380c8f242999fae0a648a34305860a3f5430c95d083b3075c0ec8fe68fdb03ec85941d583aa0764847440f881e3ca406a82a50fd920d666485e11829149e0a9852685430a941508f58905f535c97b851690534fdc70c90ce901735142a58e9890074bbc40190048d8f096413f830d0d8d1b6e86c91b705463e12309c6db12191116222861281d316dc1c680e8860b4fdc7ea83051e020c4a253c4a7281a4752253ce012036129c81048078436084c0f9480382920554350415182a24b8a400d0e323ca0a8c7c54287921a0a1c5cf84e780b613a2232c80f1012204c6d640e181c21192192c05b09cd00863f580208103020419247fd959a0de20d5c7e903551fee2be859a8feb3544759443f887e19b20f6c5fb1c16066c07741e783da079c01847eda162074c82d472daa7e331a1ecd23321190cae00785a907b20cac39647dd823e3272200c40122cd1f663f887f90ff60f2218dd34f25a20c6a26bc399007d0c9634884d706490d76098835d0a811a6624f84b5252515760f5862689f33f1c6b8924508b249aa1eac69907aa157427c47d5a6be32a23e7c81b0f411d363a68c2918791efe2858b26898f08ec26347bb9c1e1c62052c48d006202940114789a86e327a2d3c0a50b4d0c461888789170d0c461f783108f73160c3b647a9903e1e9e01687a1a1fe1be23cfc43f0b291e6608f8d5c8f130fc45c941798f12302405a8b2680cb05e403247978b160c84a6f40e5a04a117c797406581ca01920d8ce59036225723a1cc01056e301231ac56d0bf517fe31a83f10e8516ae2ff85aa8e872d8c1f18b528a6314c476747358e6a1d0c1564495995232649408c08869b12541a6400580e20012112d38f044a4dba3cac49b239d1e4e0f880c681d70fbc0754791a97213a23c7c02d0a291e3636c90cf01ce3c223c4c0bb01722c4a18dc6d901ce) (q (ReplayFast.packedGroup 6 0x1aa402341b388ee328a0cfc1b30582003c0d98241017e03ec05e819f02da13dc126837d038601940168395002a31e43098bfe83870a0c5cb419f836602f407d80bf001e090400a8079005a0ef49e589b10fce1fac0cf95171ffe09341ac847305b201843f6419f8366005403c83bd136202f407d80bf001e557438c838105fa02fc007819f01ed06ce00a81b30612070c17592ef2c220ccc1bc82c307050bae18481c305d60d941a9831baaba1c62175c10306120de4021861502f60baa0e1c3090366009418d81c306670d9436941c3800206cc012830906360cd401681c30666339219ac015000206cc012830906360e543eb85c309d636ac199c025282e4bbc00c937726dd0c6e97b931f0086348a184c1b3002a01e49a883bc836706cc1ca8309049210543f5848100f2010c0648615014605cc01685850fd906ce00a830906ca00b428980dd06360ccc35f84d5059606cc1c14333805a0004357431b89d600b4021800101920cd4050831b23510c2618489b1072a0de4016851301ba092403c80010e322ffc41d83328613005403c83bd005a0de46918353173200041f285fd23550be606c842e844b46ec7c8845f23d906267d6921108be48da060c0db25ee030429841418e4e46e200ac015001e05040c4814702a61a820c4c189002a0dc41b3814100f200b435a82250e16221c0128338844b00b40c486b5075200541b883670282221c01686b5004a505c977937726de15b400081f99cfe1d3435d41c9848207e40a381530391062600a83710da605060a08015001e08941208188844b00540208397044a00b435a802506e200b4aca82b3263e2362112c01502820dc400780410312090406480a10e310626020887d021e18dc30a4141802a03ec081804906e20e5c0078041005a0acc212814109ee16dc01180a30a26111c9fb8aff09d103d63f194ce81d7142462940cb814252ea00ac0cb002a03d4075802d096e03d401283b1072e00540c488691cf9062603c817c81d71f5c18f85eb072e01e4159887d01d63f543098759088d03d600a80cb01ea00b435a83970566042c235887d0bee0a3c31187ba81eb0ea41d8839700f200b4159846b21fa09ac13f88250d6a08940c480f50e420fc41f7800118ae0f5c62e40f580021c641fb80f523aa1bfc2154189805a1ad40c492bb05f21c32112c4e527ee1b6432a822485f301e4016872119e2368ca74800107ae34aa0c4c001234505f617d8e7c82df225c8fa40f5888a3fa42e8870e80c301840be40478d4a35e200ac189005a565425b80cb05660be40128379072e144c0238613051e22540098015238611cc2654047831200b425b80cb05660be40128379072e09f4a0b80f5008e0c2400d835911e103d617c8025282e032c159827d005a144c06e818906f20ec41cb807902064b3407a85ab09ee10140b783fa880b54ac18f42f98ec20622171d1911b361a8c6cb428580f200b45c28079005a1e0a0c4c0cb056606241cb84dd0c260de408180fb088e038c07a857884cf1164237418981961b4a075c3b1063e1f5c31e95c881970aac0658267072e0ec41d4836501d61bc20c2c74d031206142828bf0830b061461983e3187d06161f483ef1a6903ae32882e325ee4cdc02182550c3e03ac01686b5020601e40c286150192343c0b985870ac60a142b840eb8ca200b435986910d1e12dc17192f70d3a010c12a80eb030b06140cfc06506f9061605e802d0d6a13dc07b82d9080903ae08184eb00f200b430a8d0f0002067c0c280eb0d19061610c81851a91099e13386f0854300b42d8426786ca099c0658043055603ec17c800105421aea17ec0790b460cc217cc0a11df603240dd82fd25ee04ea150c6ef0636117c150406580f200b4032851285d701e42cd4285aa362f2430a42458b020baa0c2c5f5016e16042df40cb830a00b435a8185019609142b88651005a21fc08580792b2a1acc09986910902144c2cd82130afa13a2122c02d030a19443e287cb0d6658c43488033005a042c03c84810a26084c27481b980d616ba0dbc8a520e906160658255100606143eb800101aa1aec25d857b18ae0fc461e4185819600042bd82ab0d76095440192ef06ca061400c874d26ee10aa0cec6430c7647b20c8ce5f0ce9032e1d8809b8b3a01e60c8814d00f208740c880ef016239641d780011d22032c0808e9b07f2026c14b845b0635032e03c807d80021c4203cc191019601e4007828480f306440a680cb00fa01e40c88245078d032e12283ab075e06e420b80cb032202fc1d7865309ba0e6496880bd01f600b41d981930ace3bec38c86b5096e193c3e386b305c61ee2065c0cb082e03ec0c880bd017e00b40c9819b0a3613742b38331036e04dc0ce8b9707660e641d783ab0002352417c88370d7646dc8e6912d093612641f18d3e839307240f34417832200b42269304880b12dcaca8632813f1b4c04f823887db105c22543d38a22129214dc29b0db50cd608f867a8637455c16e91ea84c3037413042f99ada3602134c773063506460d1819084c300b4289420b8cc61c6c22f847c83230ecc1d5824503220ebc0dcc26919ed06460c983af0b720914016819100864e345ed83ab0c2a1fbc3fb80010fa20fb20c8c3ab019600b41d780010732066c3588593000213ac2be92d117321f7424a8d73084e) (ReplayFast.packedGroup 6 0x25e058809707f20cf40d28371022600e40008ea51d1e3a742a9957d10e2249c0a287b51d2106961b88291032e06921a2c7ff0fde1bf437c802d01110cf61bb83399cb20004339433583ae1554199c03702864d64218432f85824bbc4bd81c8865b171c290432b81c64d3a194d25f24da154484e432580f20ef420395390cc23492191c6490e610c76293874a82e705cc2d3430f8a16203c039944681bf39ec9a780de831f063c3e986b6831f1a3c0c743098bc212b2182c2af007d065601482a319d1049e01e8199024d06360ca818c8007002c0018d82860316b470c42fd856220f2175c00123390b4e157883c859b0ac400a42cb903a206c4af42c3ac6e183a14cc6c30dad08760ab859c82430874090427d8a162d9a139c00f04e64b12128c82327a5092e110879083db1b642728e1925c506060a880890556000c14b93f70c7105463288151061e06020a8c65106ca000c19540c58ca2003c9c6804303da0544966869301421e7412581dd0189092e13e827f06b60ab20f6c0430ca207b477786b5048f00b406241ed8d9e58fa0a8c0430ca213fc73c830f02a1079e13594d683ab0824a7c41bf8e0e046434a41b18d2224220d4c07900f600fa0d0c03f0215066e03c803f021d0646409874e82970eb40cb84dd032201e42ce814b001e0cbc0cd81970492041c4d8890d00f220ec007859d0492100c09c80650cb1066e0cb8191049201e41d6859d0296003c197810e83230104201803d25de09244bd8190832701e401f418b917a4c4a060c0c10b2905de03c8247007d056696b80f082a700b4430413781c6433a099c78f0a2501862c2806080071a4c1698651081200b400181a8814b029408bc0890de1037eabb8325051d029605282af075e4bec76080892572037ca6b8d830525037eaca8089065102961d88089014a1aac40d86ad0dfa3d3c0df40a5855e0ebc97d8ec107520ec41488089171a037c9c194d71b0600042ce95870a8a029424984a70d22470c26f85b50599037e04482d0814b0a4c27986e88113000c2048403011255e4052938d1a5e19ca052c0890a06000c1d78b7d00f90226001840908060224697883d0e2102260018089056201f2044c0af0007000c04380030a2a068c97d8fcd29ae360c7608238810f00ec281848f010d01de2598378806715f433640038066031c001864f06e6147428a811728fe01dc3bf80890e8e0e44362843f0b2502265c68177026d01de28e86f50006045c37b8373072e0acc1c880888067000c1b98033075e0e5c18f8cf30e720acc28e86f7014900ce001877f0c9e0dd41b9800f00ee33cc3a387cd0f8e1f041d5859300661bd435583c880ef000c28e81170c9e0dcc03b40a58dea0226327800f171a1adc28a817721021a3c9fb844709ce18b203bcb8d02ee08e2019c1fb12be035429d87448007000c06380890a3a51fc37a86f700660e641cb839b271a166c1bc8d230ed60d4c1c580df036204ca019c003018e022428e947f0dea1bdc28a8033271a0d941d783b1055601da019c37904a2054c1d783b105660c7c2cd8033014a4cdc1ea8ee11051054e2818137266e0f5421094d6826f4fdc099cd2f0d760eec31740338a064fdc1b186b880070224001851d0dee1bd4019839705560ebc1d8859b06f21374052c68b060a160c43a40338006147428a86f50dee029432883651c560024267857700661adc72d82cb07022ffc1ca8d2e814b000c044837926821372040d19b1f020a8c86a40038112147400183af072e0ec4159836500ef166c13286f50dee003c28a843f063a17a470986910aee1ee4274857f04360e4a001c0890a3a0564328800302a607ec715800b00121bd437b800f0a2a535c09b8d2f1b061c7403b83b30342064c05286e70fa61e743cd875f0e9a0204a3a40779c560034328818b0efa01ac2bb86b702661e6c03b87970f3d062e19683bc82a738ac00486510dea1bdc0078515066e535c3f8877d1a5e054c0cd81ed0316164a0cdc58d07da1ac20a9c77d0fe2054c0dc8d0080071bd437b800f07560eb42ce859b03360d1400185710aee15f438b419b8dea003c28a8323031710fc18e41598112147437a86f7173205640c581fb0a2a04dea6b8d2f026d062e5cc84eb0b861454a6b8d2f1b562ffc07286bb10f6127c26982ed21b905661bc800f07560e541d6947f264e166c11c86930ea644ec43a847307920d142bf91072601054e1de872b0b3104de0bc80e4814b07540528299067a1a5a052c8370d621c3c34b84330b99022604480410aba1e4c06395b30442062c0ab80a50dea14543338594814b088428b86b52b2a008444540898a3a0dc41b380a50472145435586ad0dea003c43b808929ae018c72d8630814b1bd40cd800f014a15b428a86350b2a17cc180814702a616cc070866703cd02961b8823906ce02941d683b107361bd434984eb0a2a0224968956b09b60f9c35d82251cfe1e643da88368113145404482cb1add02960cd8367001e16742cd81570296056409b82c3072a210c958824b01490b0e0cd859b0ae616742b281570a8a1bd41b383bd28fa083c109808925a255ac89d85bb077e009c0008640826f066c2ce81590296055c2cd86f506e20d9c007839707520acc125830b014a02260448514814b04dc2c280a4811313a4165808885071e2464040478e66)))) (q (q (ReplayFast.packedGroup 6 0x60c97a418186ca0bf40c080011f01029e2b080a683030d9422f818083fb0d9417e91f31f26117c8f841f388be47e20c0c001232905be1b282fd02de225c8fe845f112e3e5a0bec5610a7a006c84d415185564b42091d2f51192249c466884b118e04442ac81190e0e4be49bf80092aa214ac1919235100a08ac3d894230ad20d3a004c55900110486398893902220fa49bf40078232094c44f800725f2013c1bd92d12405029637281bf005200047c2407d8e0e4f6a033c24303e500ce3218649241d002e0e9802f02321c1c1e08e690285002632481190e0e3252001c00305620a5a001c6f10112004c0018009271a0a5c0008f2f1ed60b6c7c1400986e60224009802d0006194408b836505620b343598dcd1bca0fe46ef8dc91b7a3714340865d0832192413c400386e219440018033014a38ac00581230012201c03e808902421ad45c690fb00cd04861b88651000600cc0528e2b0016048c004880700fa022409096312b2a4b84033c44900cd04860018371006607ec3e587c50ca20294715800b02460024090880700fa022487d82e700cf019c73e41238d22470c1c786b6806701f4001806706e60dc49c683b1075e16740448033075e05f2019c5f100661ad203ec06706e6048c03e938c8247000c03383710581000e0c08265014a09541b286510006048c03381172c621acc35a868f0d220544111800126a21aec072874d03a601ac29d8bd2830300b404480670de105460448265014a019c0c08b3f19ed0296033837307520aac0fe8151014a016c76f871084cb4e340338373018e01f603e82cc83fb088c166411786e207f408b800120fd048e9d08b8d0245045e17e811706e20a34044883904ca3382146c37306e20b341fc8daf1c59045e9c68371022e004c000828c822f0bf408b426590721184132428da0e641a416d8fe284f7190c39893cd12a9092e18a8e59059a4cfa113c69b0d9225720fec371000241cc0fe8371000241d483e845f107a3d020fec37306e20bcc0fe8001056238447f18015062907f6000837120e60b7483441f99f3a0b747b841ed871a13f20f5c2d505250766aac8915128e203cb01875517de548a0dac80d0369073e0af8010831b4d442fe4183831a060a098c5f10bde04c20c6c49d030b00048db4183800247320bbc1770bf617d42ce8819084505de2b595630f921f0c174416183de09141984097812e1222081c0970319038e04b855c81bf025c11340d38ff2092a062d36b002700b400940c383d6025c2a440c1848218a2050c00f0dd5015e19f92ee806300b45b24003800638aa009c00100f200c418280570186004a018c0310182004a018c0570d6a0284062801325de07f40188e3d061a10245ff81cf01c64b443b596110ac607e2062c01329ae19d4050c0570d6a004c01882d70206040417c95950142030ea6b8132814303142048101002a4b343ce810301b60c3414682f70a66223c19240578062015c050817719ed030620482d70029015e009803100f21a749f089af00ae0af4a6582a1030a468a02bc10b0026068478786b501b6102416b80570c32030436c934f04f6535c06f81ed2ace160c3d240c185c2113a02bc1a104b2042c15d88f100f601fc42f8f0f01b6102403c86930306015c17083c50d8e0bb41b085390181015e3ce81d90c420ff2009c6b500f2004c34982c72a420b5c02b94630dbe11cc99b80310d3a008443b807906ce0bec44a81330542034c0614013a8c61e7402b82d70e2a0c7416b805728c61b7c34982c7002611ccab0933700f238f4aca8651051e042c275801518f239fc5cc8160863b1a4c16380a92c22518a0c1c7d90305015e02b956100f2166c3be83fa80af55843498d6f08e64cdc71e865107f600942c184e90a2616c4292403180f21a4c12c82410d6a558419e933700ae0b1ca318d6f200a00c400580132c3a4dc42b683fb06a6161c18e433d867a036c35a824105ae1a4c12c952700424b341af8318867b01e435a95610be236cc2c7432184b2364cac2875a85db036c29842d78c9e38f216ac2d5109e116c19042d585ae358c16a82ed08b6405216bc8e308b60b5a190cffd21a20b6c47142ad8cc6116c23e4281875200fa0d0c079034109967a6845b1e8903ce285953101e50766a6b866b269d029eab485ad0c56029c2a08edb0255063e269813280bf00ecad9405b805a022402d80a4806700b404483af00b6029402f8033018e17b4ab984e500022d9467d405f96fa388402980550661016e3f7818e806700cc01681d904d63734052826504d63734aa1805b00be0cc2132c0330da207660168089001e0acc7098b8d0ca217a413283c30d221fbc0528e790a060764abd41a596de2c245aa8d6b16d100ce019881b005a0294044818f8ffe1bf20c1c36f0b3500ce1a2802d018e17c435686ab103600cc365818e8067060c016881b018e17c40d285750a061ab4355800f03ee157c0dd837d259a00ec02193f900661da43e08862806717c40fb81bb001e0ab4262854300660a0429f4183805a15d406385f11cf2206c0c1873d27621e5a0c1c02d018e08fc109800f0d561ab440d85f1034a15d42cd83c90f8213840c184e90a2a0f6a0c7c00f0e6a063a0d2c5750641056e25887948227148c2ee8866819307c43eb4097812e07c402080c9018e006c03c856d02b5) (q (ReplayFast.packedGroup 6 0x3e401684c2805f007c3b8862301f2037407d84ed08aa0bbc3254029852238cc5cc401f81f203ec13a871b08c211f2008c1530a39002e0018339015d001e02c9590800705bc0088707000e045c0178029009a190c3d98033001600bc003804d0006117c16e8001229d002e08b80110aa21514017804d0006117c1fc800b06ca0dcc1b881f3062a0604125802d059a09040dd961d156604ec30c85fd29aa036c14e833102c254e489c4003830a001c008804d0f66190c00580b102de0bf400181170dca048c16e81cb030607cc00f818f111901360058043002205bc08b804f009a023c034937f113a2124773891a80d3002c0b78007005e000c1df83c10302117c8c6404d8022045c003802f005205bc08c800308a601a4026807d02224be49bf837b078202441df8180812345fc0a8912280fb15640148845178901a620c811904a6209c416884512722264004404f80060dcc207800b02de00443838253022e0dc4934809326fe227444c8069043e0ca403e804f0146024477f92430d02196c20d8616809f045c017802902de04641298003249a1074418804d009e44f40af924280fb0dc41b980030652004408b821f0a8a00bc047889303d201f422c924280fb000c1b280910afa49340e2809907ba01f2034c117002205bc005809326fe04440018373081e001c034802e8127001c0b78003077e0f0403ec18122ed01a638380290232211449c814307ea1cc2005c00300d2045c17e816f005e001c0088373081e024c93483f90a5a0dc4172846124ae002c2a2821f065204cc2be84d9038a01ac2c9400b822e001c0e98011005e00a40b7811904a6000c005807d028645dc1bd88472ad60544926913d083a0254026882c812714b40e981190ab20ccc00582e508be12bc34c956b231902462be817c80d3001c008800306e6103c0b78117005e01a42ac80030f0901a63d98707005200ce09081be8023000417e83730449001e003837305fa0622003c2fd0022045c0b7802f0122000c01980a700d21c1c014811904a60294903920d031e04cc90284c1083a1a1404a847f298e236c89782ab000d01a638380290232156425a895504f614ac19988c711921ebc088892725f24dfcaa8841908be01a4a1180932a09029e17e800319ad0246001809105fa335a048c0910c8605bc08b802f05fa000c00880a719ba117c091818f0305029e17e8091039600440538cdd0d0e190c0e640a7a05607cc8b0409185fa337432180910d0e0ad405382fd002207360e6818f2409073617e8011241a05bc3838117005e00a408c8253083a02640e6912f0556073c73d8007241215cc47b85512ab5073620e8099298d029e321816f022e00bc08c80030ab20ccc22f845d08a6060c90b818f0ecd02460b78707022e00bc01480a70ab24f6c1ff8090814f045c017802902de04640538143108a04449bf83bf205606048b040a7822e0dcc1b885450aae15441ec83f920564584904824b062a07cc30d861d04c9029601784612419024632187070052046412984190ab21b9448d93db06661ebc3d68845108e212422f869f0222185c49e937f0eae554443287790cbe250c45088ab1eb900be08b816f02320bf4001836506e6088c0178fad1b8e00cc7ce8559014a0ad40488f31044e07cc7d081cb093a0cca048c559006e10643838119096a09ec4aa852b06661ebc3d688c7119208ac0e68111124e4be49bf955102c651943aa88af116222b4451820d0fca0e14048868304ed029617e802f1f3a088c1b98fad022e00dc0b78707099a156420c80030066371c08c82531ede1a1c05292f50a560ccc46388c904560444435892725f24dfc3988163079a0f2c3d780a705be077a053c75710ba216445189210cbe0e12052c223005e0bf47b786871f3a0dcc7d68117006e05bc38384cd1f4e000c01984a9096a12747d18f311f42010c0528fa528163eb47ce855908321c1c6e48253039607bc0f4891b108a23bc435955b0cae15cc21d855b1f3d029617e802f1f3a088c1b98fad022e00dc0b78707099a3e9c6e480a6805f088c08b816f05fa0dcc052802f05ba3dfa017c7070c861ecc0fc80370ab21b9416e802f0646072c796893d0086232caef940b1ee90296111811702de046417e800306e60dc40fe822f0f66095437280a484ab072c0f98f28845f3ef47ed88890c8a0cd20fec22305fa0dcc0fe822f05e63cfa117c2fd06e63794125831503e6186430d87710662561c27c41fd844605bc17e811706e60dc438386430f6608bc49c87310a8a156468b83f904aa07f40c0824b062a2acc30d82658ee20582117c22302de0bf408b811126fe0efc0c0822f04ab0bcc799422f8f660fa4372422382de0bf4001811706e63f847d58fbb045e3df411186e512361ed442288471fb2044447788c926fe4bd41df818107a63864180859f23023f4a117c37300060bf47f081171f7615640b787071f560f049bf889d0222212449c891b07ea0c8a111c1cb03a607cc79e41fd83e607e2052c7b30c8605bc17e81171f6e155c05241f38086552a0c0c373030100be01781d3037d0606117824a82df0d9417e800302de48040f98f9a82df0d941b982eb03fa1ecc0b782fd0006045c1b881811f323ad4111876f033e0954179902884ab0c5416e915c844747dc2ac861108a624f48fd88cb031e) (ReplayFast.packedGroup 6 0x41fc177804c801b053402e800d004200bc9ef83692c3a013c3e68089259a157c0218032809f00341b4961d073210e40a6823f02fe01743a3873f009e008401793df0396017c40d87c905962f3c2af842902560d7438c936f12ba3bec31182872702024403a807720c2438c86e90e50a9616840a78da90cf2369a03bc08305de026483f8d8500ed020e8d4804d054601de08d826280eb43848d282ef23c1017e000802f00421e8404e405d809e011411f814d01de4f3c04f404f86e60032022ccf3001900860068747001a1cfc0e8400d801a01140fd85f100bd00360018045001a00bc1cb8021009e01da010c00d00ba00842f881d0804300341cb83af00060174022802f0fae157c01080890b3a14fc3ce9517266e0c6495c82af000233ea02fc05d03a20032027c2c3001a00bc28186ab0d5a206c001800f0bde1f1498e805f0dfa054c0be82cf009e145409b807480bf000437a825e80bb0ec40064045801a055c18f404392be4fe4697400d808a010c017808906ce000c006852500ba49bc443405d805e4ae2022c003001a1b4c022800d000600bc04486ab001e0f6c9378ab3058a08e2022c05f001a07ec0988003005e4f7c3d581cb008602244af92b90105010e00680030da5003601793df008a017401d80410086017c00680970fae04c401793df12be2ec42e18d270f56072c0ca87191caa02bc2f28214815f020c34485190d4a0a1c0348cb8813b1474019409792be022467b400d808a0174006804100be4efc017881b21720224137405d808a00bc9ef805d00be02740f7809705860224062821706c606fc28183bd0c4a048c0b884b8812f017402f8003008a00bc04b936b0e31027602e805f0006011401787d700ee025e06284b706c501de40d8e7900ed020e86f907710aa476a02ec045005e4f7c064814d032e02241de81e912be33da022c083008a0274109821b005e003c02e81f1028e0d9c1a881ab01c203a202ec39b0732020c022809d0426086c007805f03ee0d542f785f1004601740964083808a084c10d8041073207dc1cd8b38808b0e6c1cc821d000600bc02f83571a460e241a98b970002063caae87d7011200bc00783db25721802017c0af012e020c1208429005e040406b8045002a1d1c04d40659016151c6a24045815e0904214809701ae03dc0de84710106003c19d802f01f601e49ef83bd038601943a38369160a01142cb406581064f7c01780af012e003c1208429067601e406b80030202349403240d78006206439f839b00ed025e041802f03ca058412080af01f607340ab8096815f00bc04185f1017e003c05e80fb031e0b6404bc0790b29020e12084810106025c03c803f00f20ec45df4097812e4c14130802e812f090403c803f00f61d72041c24100f2120401f807f00f60f1a017c02f1e1e4014120802f021a035c06d81a1021601fc78780af10be088c092961d027213ba017c09701b2020c016819b08925654017419b812e03e473e40978482066c087807b017a02fc00780a7067e025c03c80f70be21652041c2410105088e12082230542020e06e819b021e01ec06e80bd017e09040078097067e029c07b84e30bde4c7404186232ac9088e08680dd0541087e280827c842f00b404481e9903e09ba02ac05529d5030e03c8cf280ab015402980c280cf07240334123807607a409140ed800203b410b83ad19c5061e0388233122a245c4288841030e0824052421783da174c59d420d800210da076cd071482290c0f68b3b101e142c11d8c03122a245c4678841126208346828677042e03b463b834100e616745f586d70eea03c4234864312aa231c78a86bd0e4a3422076c0ed1a0d085e0f68b3b101e300c48e88c316b24c4c671420d83da2cec683850b041a338c0008d18841b3fb42ce40ed83da2cec1ce83b5199e03b45d541fd87e2307a0fac0230a6e181a0f6c02d03da00040fa811f0a0236220fac1ed047a07b4000840d118224642f141ed83ea07b41d6800100f21ef411b802d1aca355428286a52bde245c4988beb076232720fcc00111d507d63b7809a83db359c4d88d0680eb01d41594195a3d63e3c83f91e121ce06548f7400b801607b20bbc00b02ed07ce005961682e7002c0b941df80160cba0e7c00b0b4d07360058272802b002c00a41c9801607220cfc00b033d071600582448373002c0dc41bf8016189a074c00b01d1063e00583308253002c09440c1801603020c4c00b0b51061600586648303002c1ef417d80160f22015c00b005505be005855a82c3002c27b415380160cda0a8c00b0919050e00581f48273002c27d412b801604e2091c00b08e904860058e44822f002c47940f580160e92069c00b025502be0058216814f002c17f404980160122052c23328ad028e11a949a8133000487282ef23d500c601885b0812b104c33b850901e901ae005806a81272f1c03c8b5481231f1c3e48f8f1f163e0c0488f411f0a4c3c25882ef1eaa0db419a81191f0102467c187c71f1e0ddc1778f54811f0acc3bf802880a3002c2be805080d301a403ec291107901a60018b9880bf000c1bc404f801600ec313805f01a604ca026c00120e500cea148cf6805f000c00f402980160b3200fc01f01b611cc00080d901f203ec06b821b005200bc86f90e721ba43943708497208600cc1c3830a8067))) (q (ReplayFast.packedGroup 6 0x9040a1914081b3090401880dd038a07ca068c501019200b42848c2c819313ac95c828b0a16140427585c300624ae40228049037a2dc42ec8b67057e1b34064823f000223b494f8ee1034903265b885d916ce00040248045037a4ae427586fb253e2e34770816f089d012602480c90a1600b4297404981a200b4280850900923642068c5010a162dac024c5cb00910326280850926c502d639d8d7c806f00dc05a8835199230540648cc5005a2cb407084c71e32081c2488912819302d46648037182a0fd40009321195d02d601b8c15016a177c65740b5800203246628037182a034459684a3016a08346d28ca51e2a19c45d040d1819206446628037182a08c4068891d0c1103464618e4726a23292064c02d165a00dc60a8caf0a0e177c1068ca50192330478a83951742322c0b180d10e3e32ea068c79b0bd60c9a064c037182a06b42cf802d165a32bc28385df041a329405a8001103608c478a83951742322c1ff81630802526463d80d10d9e4c9c65b92d1105100de01b8ca500020324596800d19920fc407340c9806e329400080db001a33241f89353262d00de0648caf01b23314000880907562e8411b825d0d8631ec4d880371659039e2508cae81c3036c5968507195d036e0168cc50a0a32ba06cd47f005a2cb40068cc9195e141c652800109e103260068cc880fb01bc03e85cf1b19031606d8001018a2f1c06c8c1e818b03245f180c517be00745848f1b00de1a8c0708bc107d61e2c9f785c3022606f4a6482bf17b103860708ba701922f8c0628bdf003a2c2478d806f138603a415e80e70b8617644a8947917b2140c0a440e781922f8c0628bdf003a2c2478d806f01d6071c1a380e1174e090c11d8763269607e448a86c111460eb41ca8bd717c22ee40738ef702ba0932075c0e901c22e9c0648be3018a2f7c00e8b0904761d8c0898e1903f21b042368bd681d303245f180c517be007458486a300023a1c089843d07522e6c1d684d081c303245f180c517be007458487630d460004361822910ae0dfc15a8bc11d0e044a06fc3f50462178435181f90fc22e5206dc0c50a122f7a06cc0c907e22f8a064c0c9178e03145ef80010a12003406bc06f01ab0fbc60f40c9818a00049a8876300c1031606280c9075a2f82064c0c5005a2c241d48395173610445dc40c5978e00b458480af8002174a052c00101aa07ec0374097805a025a03ec5e70baa361a030c51d000d01660ed8cf680a743647aa845f21c9014608c83328093003403740378a16061c601401f8092037c15d8106803b000c00e80130002092403c802d075200fc028801f021e0eb41ca9351006e26c47078623051201a40a5872d033e1aec0a08e570f6e20da028c01d00261b4a00ec3a900a2014c016801d031a11f40008140803b014c23e80510e3600744d8890d04cd014e016847a80a301e41404037800202648d440358002001a00dc0012351002602c8052800f33dc0049077034601f401f91d70562437c01a80072362068c00490770a8a15648ed877f0b32002483b91b10a9e3b148e94009807a066401f800906ea476c03d800f236200dc1be801b0aa647540f8885f0391006e00d90df033200fc8d8803923ae0a4400340378036437c0cc803f06ea476c8d8803923ae0a4409391d30a9a001a00dc199056200fa004c199007a021402c844e800f46c4003907708be113c00d800923b5006e8d8800720ee33dc22780590c7e068c001811506d2437c8cb91a3127604644368dbb11de075c05791d5107e15ac07f80f90b3201442b9955b23a5001e67b844f000e006c1ba91da803700b4001836721be468c8cb893b0e0e21c4493814512c61eac00d40099f120b4c7c4912900d2197400491b10ab200dc32491a3045a437c49d887110de249c41586110cfe1eac3d986dd00371ad48ec4009818a01a48d88559006e3e2402c86490ede08b40d190df007e24ec436887310e2003c8d181111092249c00491970192074c8108b7d01fe029400d806102550326aff87fb23a5031612d8f88815f40840e991a2814b0aec07c812881430cb465585dd1985027e44d87d4813b00044004097801a1ad2033d2ef12f6019a048c5092bdd020e40b85da80ef0904a48800f067607ec0aa80a080df01bc03b8c3d000234642e980eb005a2c6203bc06f00ee2c64016807918a6020c5c4407780ee30ac0378001101e142c6018187073e2e2203bc091171201dc04b8091171201e458c806f000206ba03bc091171201e458c806f0eaa314c03b86770a1a2d7c61e409182c601bc4078f2701062c640168c5280df024458c806f00f22e22037c00100de314c04e8815187902760378c5318aa0e846158163076e3d84604409180de314c4098c550a1e069c0488c3c80df027462a83a118560ee45c48163005a2c641db8c0900de08ec0009535109a214c42888a1108224542858c03014a4d6c3ed80cf189a0e140f38c1c813b00b458c80010ba630f204bcfed187902461dc83a1076e2e2461585a51811020e0008237012901de6298f1518ae203c03c8b191806245c498850b0cee1e0203ad1b9125246ba02fc159175d017640f82170f4d015640780f280a7014c274404f80aa3882026c02d001a031a022c72f0d2d010e2ba8e0910f100be1a0850f101e01bc0ea951e801b00340224021a0c2) (q (ReplayFast.packedGroup 6 0x41403c802d02ee17ac70c88b300ea017c182882e80eb09640c98079068606041d8883a80bf224409c405b802600a43eb403381fa01e43f98305063100a60c980150762026c080856b0ade0294080800109750056001805f001a2e3403a8015005a00cc01483af072e016c5be828f056500a600a802d0a0600a203ac05f00660054016808900b64a7c03a93f709ca0cac349931d1dc20c7a03ac015005a022406c407384fe535a02fc015005a031c014c01500b600ca00ac0150002036c28e8015802a193c02f813301ba01e40d88189030a58c405184e8802b017c009803300520054080823880bf017c01980030566004c1cb844705a1017e02f803300fe025ca05803505421c4c09a405f8066042c158801303d500ce0198001000e017c044403389d600cc02fc003002618bc0c9800107761aea02ac0731b120004284806100be0154062823700e63624017800103da0edc36184131b1501560398d890a120152039c02f00e60ed46aa802d000201d410f8c1f001a3aa203acd8d005e01cc1da8d55005a087c1f880c880e701cc02fc05f1aa901ce0168b67018a00042858187005a2d9c285802f175e0edc6c5405f8002047c0608476805f32a402f805d005d017e0008d890a12001c28e807903da0784062402f9952362c017805f005a2d9c039867d0002203c11d830f0c1a0334067891501da2204972826b054d017e017802d043d00be03b8d89079e32a4017807916ce017c0d38d5480bf32a46c483cf005e4f2465480751b120f3c041802f00ab01e402f402f9b160004062802f046e1b5c02a8b66810701d403bc5091b1101d66c58001005a208c5b381af1aa901b60f1815b00e900de01b92b900bf147401a4037806e00746514037800232b401b840b0365015636181ec807b4e5401e8c1e8083534ca8f4037806e003444d85dd008200dc2e180a1037a0afc5978507194e08ec40b860d123a230c00093128083028404f80370b8606f4020404f805a17f2020c24117cd00de38485c30bbe1d442eb803709922e04020802d162600040bc80c7005a01c40458f2e80831a745c082370f36304c2828091121e245c4988c130a76000437640378bae177c03c8b130476164401b880f00aa1a740278c1301220e9c48b86c10b1a24c40208c0a809f01e402a81790002170c3a885df0bae2c4c2838591006e203c11d80f30c1a013c10489150a3e14a447f8821181d015603c87cf0bbe304c2e185d700f22c4c2838591006e14ec28e87d7253a1c8c25886e30ee9013e72487f51b264f0c026800102f20b249fb874320150106589853b18261474a57832b180100e60ab8039029a165201cc00f03e2079401c8077017a03d409f4039829a013c071858509b9005e1cc83b3075e0eac0a6823f00f205fc00b94d50b8600e40208b25168e2d8433e8169129624644a985010125010601c814d047e005ca6a85c3279e02c403c83af037600041cc83b307560104407850b175e015402f8915019a01cc47f8947022e3204a1184590505010601b807301c2142ca384039829a08fc00b94d50b86000423b4017875e00041cc8079010600e4036811f00024c4c45e8947015e005c33e8040815f13ac4088001168a2c84989823d09ea0f8c33e88b916922c0445582690fbe1f8c598945b056e081c183406d815e00e2019c001006500e60418399075e0eac03c80b9007201b46408073168d01b603c80b9029a1d540738b25169a264433e806d101e533ca11820103fe252c4a189451232228445588850c0a03a41c28ef70b860a541a5800d0bfe2d8c2e4878b228a0f4405886f30d4e0bd2073c75500e6203c6018b510476245422c88ff0506163464e9589001a329a05cc4eb069a09a400694d90eaa02e42858b2504da2cd205cc50b169a2cd41818b628073020c1d7800107320eac03c880f01722c945a68b47132219f43aa8edd2846533c59a894b128625341008919116e22844418ef7070a254c234846701d20aa41a5826b04e2170c326803908661e345ab843516b605c4073811d0625039e11f81cb02fe073c3378845027a039a05cc00100be02e464c84111a35020e1d783b3075601e401b80eb16c201cc28580ef1082245c601800d010503be0008b6101e202e46ad40ebaa06000408f40e98692059c77b40e7829a068c00081b681c308f411d8b6081b74ae400340d9806200d2005c219001501de1088076819300043a040a38ff206e203bc221039901261188308808314043df403d809201dc3cd80c1019200b42e1803d064e309201ec0010316032401685010a12170c02480c100ee00f4694807917be180c42888ff128e028c016846108ae508ca1b8d970b16363a01ec5010a121e6c0168ac30062037427580d91b1e14a43b5914302f616f472485892786083c242844103ea1cd42b8803d0082042206cc501000201e4016850917be35ac1f08d9680ef01dc064802d0a12140455040d18bc201ba03bc0c9005a2b0c060803101ba01242e184eb037a0904068848700ee42fc3f984d701b606a408740778b86012406480c1048206f40a8807681a34b843f99426818303240168049006213ac06881bd01b242fc09a8487158609040a885c300f203042ca40db8676036a060c1f301ba05d406080da81b3170c02480c901a206f403c87f31d9e036429a859481b7) (ReplayFast.packedGroup 6 0x2002c0028003003900160028007007638a412340078006005400086bb00a602641778140800b00140118009000e0012004c00500020024015800f000a017400b801317fe136c41d818e80130004004800f09d60054a3f8013003601b4006400980020014a8d805d009a002400a8141036e20dc02c86bb007e075c3db870f006a06bc6254005800200440028039001e13ac0048015002603940a0801b0032009c1798c1e80230014157801e800b001400080110026006e00784d317fd004600a80010032003c27580291046003608f8026800b00040d182fd001e13ac00a8013005a00840028703004d001601380c5007a0fbc037800d005e001467c4009875e00240188011000203147c68071004a20dc00d80e500060bc4872401b809a006c01740258002003c2e18133005a00da008c0030012003c018818305664abc26e4009802a0ac4007802500261ea4004803b220900260d1859b002200cc004873718ca386423e4031802a00048f5401b8f6e006a013c001001601740188d5b004e010464c84110732346a020c3af004f00c46ad850b047600040628071004d00b600a802c807f00548bd4039802a0942011c0390045008600083168017002c01040238016008a008c00b002100de00582a4806b002c022403380160212018c00b16a900be0058b70805b1b348bd402b8016031a003c007010d00a600a87a6804f556448b88410081009600a93e680434ae4030400b8002001c0058cf6800f005400186d30002002c00382a100f200fc15794d701ba032c00180150559007ea6b8012803b00543694013806204cc01a400f802a1bea005c00b018601e400580150fae004c0128bbf033d002e00e84eb003e002c007802101be1784106802d006e009c27585e1041a0fd4009802d0d6a011c7d5402180f226bc00084eb005a00846038c470d4601bc245891712622faa010c4eb07e200ac98b401f8002002c2758021003e00a408f8c4a803f00b400f8d788053002c0078021005201e44d78001005a0594275860d122e247449888c31c8e011c5f54029800200b401b829f182e329c1028cb08043003c000800b09d600b44d88021006e305c63e82310bfa1dda010c9b1075a002c2758079005a00846348b93184e31ac11b8028804326c403c802d005e00845fe402f93620eb401783ad09d600b46d681d9072a34c2017c4eb046200b4232860d122e24c401786c3012a344a017c4eb0e0206d46cd40298cf20a62010c079176a1b0c38080c4801f0ea4000800b0042003c014802f09d60352017c4eb001601e44d78021001e00a40178b930ba20ec4635402f805e01bc1f885dd016900be2f083f3016900a6016816500f226bc27586b5088a182c48b89310dda004c0a0400f805a0594010800b00f226bc14884eb0052003caa981fd1226311c42d888511be24ac1fa85e1009253bc3c383f509d6356409980bb016612fc33484c1097a120c3bd401f89d6007c1f893170bc200ae2ee806e803f00b400f4021801613ac0168021005600bc00fcc69003e080c6cc402f89d61aa41f880d1262d00ae0168046805300b400f8c1f1af1008601680470d4a002c27580d6801f13ac03c802d06222e3c15c8bd0801713ac016800b001e0084000800d050a17f41d882e30ba2011a007c003002a26c4019831b0376004c0ef803902760da40074021802600540008728801700040e58013002a000c01480430016151400783690c8e0a6c04080510041003e00a80130055002e021802900060a44120802f001e26c401980fb031e002c034400f8086004c1608291000600a4021802f001e03ec05f80bd031e00940b5402f8002090407b8429037a0d74032802e8087004c0214029802600a4021c03903bd00ce00980668053000c00a8291000209040098079005203ec05f80bd00d20a6c6968257096202740c7800b02da0094497402b804a067a014c013058100960008029004a090400984810482095c07d80bf017a00ac73d8063014d00ae0098bfe804b00ac0148025006601e4009951b17fe016473d858b02ee114441b4033805600a4012801325de01e45ff815f2a6e4abc73d80190b1602dc03e8177106d00ae012876080530094009802d00d2023c000804f0d6a1ca2012c013004a00a40ee8015000601ac3ce8463041500a6009839b0762229a013c079005a394a011c1030085007e0168c6907de35e2009c013020200541c1401384b2064c03d807f01fa041403c8013015a3864a1e869b0156008c09081750b36007c2d9806a803f03f412c819300fe01ec011810501a60c8401985bc8027016c00982590052064c03d807f020203f4082802b004e015c0e080a90bf2007c1b5812f0ae20152013c19300f201cc0c0819302f60ec40c9807b026600b402f88b30daa433c147804b04b201fc01587f30b82130402d80130052040403c859d011a107c03a80272382479c89591cb23d2479481191dd0cb60674127868508fe1c14419407584b2064c03d807f020204140ab8478809700b402f88b30fe600ac02d81010956012c6fc40738762166a02fc1810266064c08280792b0e16143118073074605cc163402b84b2064c07e810500f2034c15d80a9039e16041d1802a80b7016c012800d0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37795 : (runProg 6 (evenMask 217) (s37795,get4 s37795 0) p37795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h48 h86 h88 h90 h92 h94 h98 h100 h102 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37795 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3263 127),Z6917,(R u1 Z4 1)⟩,⟨(R u15 Z727 15),Z4182,(R Z7630 u116 116),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5058,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6074,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z184,Z3510,(R Z7094 u88 88),Z184⟩,⟨Z952,Z4488,(R Z7795 u116 116),Z952⟩,⟨Z1896,Z5236,Z1896,Z1896⟩,⟨Z2700,Z6336,Z2700,Z2700⟩⟩,⟨⟨Z392,Z3721,(R (R Z7254 u98 98) u116 116),Z392⟩,⟨Z1148,Z4734,Z1148,Z1148⟩,⟨(R u48 (R u36 Z2041 36) 48),Z5486,(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,⟨Z2912,Z6608,Z2912,Z2912⟩⟩,⟨⟨Z567,Z3992,Z7461,Z567⟩,⟨(R Z1363 u28 28),Z4904,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2219 108),(R Z5793 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 (R u92 Z3116 92) 108),(R Z6793 u88 88),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3297 127),(R Z6952 u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z751 79),Z4236,(R Z7710 u94 94),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5095,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),Z6134,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,Z7139,(R u65 Z226 65)⟩,⟨Z983,Z4531,Z7838,Z983⟩,⟨Z1932,Z5263,Z1932,Z1932⟩,⟨Z2767,(R (R Z6392 u88 88) u116 116),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z434 65),Z3767,(R Z7297 u98 98),(R u65 Z434 65)⟩,⟨(R u22 Z1185 22),Z4771,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2084,Z5603,Z2084,Z2084⟩,⟨Z2961,(R Z6704 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4038,(R (R Z7513 u88 88) u94 94),(R u108 (R u92 Z610 92) 108)⟩,⟨(R u92 Z1427 92),Z4935,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2300,Z5825,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z6831 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R Z6997 u98 98),(R u65 Z66 65)⟩,⟨(R u79 Z786 79),Z4341,(R (R Z7738 u98 98) u116 116),(R u79 Z786 79)⟩,⟨Z1809,Z5141,Z1809,Z1809⟩,⟨(R u49 Z2545 49),Z6198,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3618,(R Z7185 u116 116),(R Z294 u86 86)⟩,⟨Z1069,(R Z4604 u102 102),Z1069,Z1069⟩,⟨Z1977,Z5305,Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R Z6510 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z483 u26 26),Z3854,(R Z7367 u116 116),(R Z483 u26 26)⟩,⟨Z1201,Z4811,Z1201,Z1201⟩,⟨Z2134,(R Z5678 u102 102),Z2134,Z2134⟩,⟨(R u90 Z3007 90),(R Z6734 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z657 79),Z4080,(R Z7535 u88 88),(R u79 Z657 79)⟩,⟨Z1452,(R Z4993 u102 102),Z1452,Z1452⟩,⟨Z2347,(R Z5974 u88 88),Z2347,Z2347⟩,⟨Z3208,Z6849,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,(R Z7039 u88 88),(R u65 Z129 65)⟩,⟨(R u22 Z877 22),Z4440,(R Z7758 u98 98),(R u22 Z877 22)⟩,⟨(R u36 Z1837 36),Z5175,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2610 49),Z6260,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3675,(R Z7209 u88 88),(R u79 Z341 79)⟩,⟨(R u22 Z1087 22),Z4668,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2024,Z5456,Z2024,Z2024⟩,⟨Z2871,(R (R Z6560 u98 98) u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z517 15),Z3882,(R (R Z7434 u94 94) u98 98),(R u15 Z517 15)⟩,⟨Z1280,Z4857,Z1280,Z1280⟩,⟨(R u108 Z2163 108),Z5730,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3051 127),Z6762,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z696,Z4132,(R Z7555 u88 88),Z696⟩,⟨Z1499,(R Z5027 u102 102),Z1499,Z1499⟩,⟨(R u48 Z2364 48),(R Z6020 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3238 63),Z6883,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 (R u48 Z3267 48) 63),Z6930,(R u65 Z19 65)⟩,⟨(R u15 Z735 15),Z4194,(R (R Z7691 u94 94) u98 98),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5064 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6098,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩⟩,⟨⟨(R Z191 u100 100),Z3538,(R Z7121 u94 94),(R Z191 u100 100)⟩,⟨Z965,Z4502,Z7801,Z965⟩,⟨(R Z1918 u102 102),Z5244,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2717 49),Z6344,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z401,Z3738,Z7263,Z401⟩,⟨Z1155,(R Z4742 u102 102),Z1155,Z1155⟩,⟨(R u48 (R u36 Z2047 36) 48),Z5493,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨(R u49 Z2926 49),Z6628,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4002,Z7484,(R (R Z591 u28 28) u44 44)⟩,⟨(R u92 Z1370 92),(R Z4912 u102 102),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2241,(R Z5799 u102 102),Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z6799 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,(R Z6968 u116 116),(R u1 Z37 1)⟩,⟨Z758,Z4250,(R Z7716 u94 94),Z758⟩,⟨(R u36 Z1724 36),Z5116,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u113 Z2533 113),Z6148,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3579,Z7154,(R u65 Z237 65)⟩,⟨(R Z996 u28 28),Z4541,Z7851,(R Z996 u28 28)⟩,⟨Z1936,(R Z5278 u102 102),Z1936,Z1936⟩,⟨(R u22 Z2773 22),(R Z6410 u98 98),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3794,(R Z7313 u88 88),(R u65 Z446 65)⟩,⟨Z1189,Z4776,Z1189,Z1189⟩,⟨Z2110,(R Z5622 u102 102),Z2110,Z2110⟩,⟨Z2977,Z6713,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z620 15),Z4048,(R (R (R Z7519 u88 88) u94 94) u116 116),(R u15 Z620 15)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4958,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R Z2319 u47 47),Z5845,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3175,(R (R Z6836 u94 94) u116 116),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z88,Z3418,Z7009,Z88⟩,⟨(R u79 Z792 79),Z4350,(R Z7742 u98 98),(R u79 Z792 79)⟩,⟨(R Z1814 u100 100),Z5146,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2549 49),Z6210,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3637,(R Z7192 u98 98),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),(R Z4620 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1989,Z5312,Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R (R Z6524 u94 94) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z492,Z3861,Z7394,Z492⟩,⟨Z1247,Z4830,Z1247,Z1247⟩,⟨Z2142,Z5692,Z2142,Z2142⟩,⟨(R u90 Z3011 90),Z6742,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z669,Z4096,(R Z7540 u88 88),Z669⟩,⟨Z1456,Z5004,Z1456,Z1456⟩,⟨(R u48 Z2351 48),(R Z5986 u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3215,Z6859,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3465,(R Z7068 u88 88),(R u36 Z150 36)⟩,⟨(R Z913 u86 86),Z4458,(R (R Z7766 u98 98) u116 116),(R Z913 u86 86)⟩,⟨(R (R u36 Z1844 36) u44 44),Z5191,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u113 Z2635 113),Z6286,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z349,Z3683,(R (R Z7238 u94 94) u98 98),Z349⟩,⟨(R u22 Z1091 22),Z4684,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2029,Z5462,Z2029,Z2029⟩,⟨Z2880,(R Z6568 u98 98),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z531 15),Z3915,(R (R Z7441 u94 94) u116 116),(R u15 Z531 15)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z4870 u102 102),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2169,Z5737,Z2169,Z2169⟩,⟨(R u127 Z3062 127),(R Z6776 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z706,Z4144,(R Z7563 u88 88),Z706⟩,⟨(R u22 Z1508 22),Z5033,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2368,Z6030,Z2368,Z2368⟩,⟨(R u127 Z3249 127),Z6897,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3271 63),Z6937,(R u65 Z23 65)⟩,⟨(R u79 Z743 79),Z4208,(R (R Z7696 u94 94) u98 98),(R u79 Z743 79)⟩,⟨Z1630,Z5068,Z1630,Z1630⟩,⟨(R u49 Z2511 49),(R Z6114 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3546,(R Z7128 u98 98),(R u1 Z195 1)⟩,⟨Z970,Z4510,Z7814,Z970⟩,⟨Z1923,Z5251,Z1923,Z1923⟩,⟨(R u113 Z2732 113),(R (R Z6358 u88 88) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3758,Z7276,(R Z405 u88 88)⟩,⟨Z1174,Z4750,Z1174,Z1174⟩,⟨Z2066,Z5507,Z2066,Z2066⟩,⟨(R u113 Z2943 113),Z6658,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u108 Z600 108),Z4007,Z7488,(R u108 Z600 108)⟩,⟨Z1381,Z4919,Z1381,Z1381⟩,⟨(R u108 Z2284 108),(R Z5808 u102 102),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3138 63),(R Z6805 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,(R Z6985 u94 94),(R u1 Z41 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4322,(R Z7728 u94 94),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1737,(R Z5129 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2537 113),Z6172,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z247,Z3595,(R Z7167 u116 116),Z247⟩,⟨(R u92 Z1010 92),Z4546,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z1941,(R Z5284 u102 102),Z1941,Z1941⟩,⟨(R Z2801 u86 86),Z6426,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z452 65),Z3829,(R Z7346 u94 94),(R u65 Z452 65)⟩,⟨(R u22 Z1193 22),Z4800,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2116,Z5651,Z2116,Z2116⟩,⟨(R Z2990 u26 26),(R Z6720 u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z632 15),Z4055,(R (R Z7524 u88 88) u98 98),(R u15 Z632 15)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z4963,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2328,Z5956,Z2328,Z2328⟩,⟨Z3194,(R Z6840 u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,Z7015,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4362,(R Z7748 u98 98),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1821 36),(R Z5160 u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2574 113),(R Z6224 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3656,(R Z7199 u116 116),(R u15 Z309 15)⟩,⟨(R u22 Z1079 22),Z4632,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2002 u47 47),Z5440,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z2846 127),(R Z6536 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u90 Z501 90),Z3868,(R Z7402 u88 88),(R u90 Z501 90)⟩,⟨(R Z1260 u26 26),Z4847,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2146,Z5707,Z2146,Z2146⟩,⟨(R u63 Z3023 63),Z6748,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z683,Z4110,(R Z7545 u88 88),Z683⟩,⟨Z1471,Z5009,Z1471,Z1471⟩,⟨Z2356,Z5994,Z2356,Z2356⟩,⟨(R Z3225 u94 94),Z6870,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3493,Z7080,(R u36 Z159 36)⟩,⟨Z926,Z4468,Z7774,Z926⟩,⟨Z1875,Z5211,Z1875,Z1875⟩,⟨(R u36 Z2657 36),(R Z6306 u94 94),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z376,Z3701,(R Z7242 u94 94),Z376⟩,⟨(R u22 Z1095 22),Z4704,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2033,(R Z5475 u102 102),Z2033,Z2033⟩,⟨Z2884,Z6580,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z545 79),Z3976,(R Z7446 u98 98),(R u79 Z545 79)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z4875 u102 102),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R Z2187 u98 98),Z5744,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3073,(R Z6783 u98 98),Z3073,Z3073⟩⟩,⟨⟨Z715,(R Z4156 u102 102),(R (R Z7578 u94 94) u98 98),Z715⟩,⟨(R u22 Z1515 22),Z5041,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2393,(R Z6046 u88 88),Z2393,Z2393⟩,⟨(R u127 Z3253 127),(R Z6903 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3291 127),(R (R Z6948 u88 88) u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z747 79),(R Z4220 u102 102),(R Z7703 u94 94),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5090,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6126 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3555,(R Z7133 u98 98),(R u1 Z213 1)⟩,⟨Z976,Z4522,Z7822,Z976⟩,⟨Z1928,(R Z5259 u102 102),Z1928,Z1928⟩,⟨(R u113 Z2744 113),(R Z6368 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3762,(R Z7291 u116 116),(R u1 Z414 1)⟩,⟨(R Z1180 u88 88),(R Z4759 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5595,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2953 113),Z6670,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 Z606 108),Z4020,(R Z7497 u88 88),(R u108 Z606 108)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4926,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z5815 u102 102),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3152 127),(R Z6815 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3341,(R Z6990 u94 94),(R u1 Z45 1)⟩,⟨(R u15 Z766 15),(R Z4334 u102 102),(R Z7733 u98 98),(R u15 Z766 15)⟩,⟨(R u36 Z1772 36),Z5136,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2541,Z6182,Z2541,Z2541⟩⟩,⟨⟨(R u22 Z263 22),Z3614,(R Z7174 u88 88),(R u22 Z263 22)⟩,⟨(R u22 Z1031 22),Z4552,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1945,Z5295,Z1945,Z1945⟩,⟨(R (R Z2805 u86 86) u102 102),Z6448,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z463,Z3842,(R Z7356 u98 98),Z463⟩,⟨(R u22 Z1197 22),Z4805,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2125,Z5660,Z2125,Z2125⟩,⟨(R u90 Z3001 90),Z6727,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4072,(R (R Z7529 u88 88) u98 98),(R u79 Z646 79)⟩,⟨(R u92 Z1439 92),(R Z4982 u102 102),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2342,Z5964,Z2342,Z2342⟩,⟨Z3198,(R (R Z6845 u98 98) u116 116),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,Z7023,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4424,(R Z7753 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1828 36),Z5167,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2595 49),(R Z6238 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3668,(R (R Z7205 u88 88) u98 98),(R u79 Z331 79)⟩,⟨(R u22 Z1083 22),Z4648,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2009,Z5451,Z2009,Z2009⟩,⟨(R u127 Z2852 127),(R Z6553 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z505 90),Z3878,(R Z7409 u88 88),(R u90 Z505 90)⟩,⟨(R u90 Z1267 90),Z4852,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2156,(R Z5722 u102 102),Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R Z6754 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z691,Z4120,(R Z7550 u88 88),Z691⟩,⟨(R Z1494 u94 94),(R Z5022 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u48 Z2360 48),Z6006,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3229 u94 94),Z6879,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨Z172,Z3500,(R Z7089 u88 88),Z172⟩,⟨Z940,(R Z4480 u102 102),Z7783,Z940⟩,⟨Z1885,Z5219,Z1885,Z1885⟩,⟨Z2665,Z6322,Z2665,Z2665⟩⟩,⟨⟨Z380,Z3710,(R Z7247 u94 94),Z380⟩,⟨Z1130,Z4728,Z1130,Z1130⟩,⟨(R u36 Z2037 36),(R Z5480 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6594,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z556 79),Z3982,(R Z7452 u98 98),(R u79 Z556 79)⟩,⟨(R (R u90 Z1339 90) u94 94),Z4897,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5751,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6789,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R Z721 u94 94),Z4169,(R Z7595 u98 98),(R Z721 u94 94)⟩,⟨Z1553,Z5050,Z1553,Z1553⟩,⟨(R (R Z2398 u102 102) u112 112),Z6066,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3257 127),Z6909,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3264,(R Z6918 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z728 15),Z4184,(R (R Z7688 u94 94) u98 98),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5060,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 Z2468 48),Z6078,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z188,Z3515,(R (R Z7118 u94 94) u98 98),Z188⟩,⟨Z960,Z4492,Z7797,Z960⟩,⟨Z1897,(R Z5238 u102 102),Z1897,Z1897⟩,⟨(R u49 Z2701 49),(R Z6338 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z394,Z3724,(R Z7255 u98 98),Z394⟩,⟨Z1150,Z4736,Z1150,Z1150⟩,⟨(R u36 Z2042 36),Z5487,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u49 Z2917 49),Z6616,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z576,Z3998,Z7466,Z576⟩,⟨(R Z1364 u28 28),Z4906,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2223 108),(R Z5794 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3124,(R (R Z6795 u88 88) u94 94),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3299 127),(R Z6955 u88 88),(R u65 Z34 65)⟩,⟨(R u79 Z754 79),Z4242,(R Z7711 u94 94),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5099,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),Z6136,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,Z7146,(R u65 Z227 65)⟩,⟨Z986,Z4532,Z7839,Z986⟩,⟨Z1933,Z5265,Z1933,Z1933⟩,⟨(R u22 Z2768 22),(R Z6394 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3771,Z7305,(R u65 Z437 65)⟩,⟨(R u22 Z1186 22),Z4772,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2096,Z5605,Z2096,Z2096⟩,⟨Z2965,(R Z6706 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4040,(R (R Z7515 u88 88) u94 94),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u92 Z1428 92),Z4936,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z2312,Z5835,Z2312,Z2312⟩,⟨(R u127 Z3164 127),(R Z6832 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3399,(R (R Z6998 u98 98) u116 116),(R u65 Z67 65)⟩,⟨(R u79 Z787 79),Z4343,(R Z7739 u98 98),(R u79 Z787 79)⟩,⟨Z1811,Z5142,Z1811,Z1811⟩,⟨(R u49 Z2546 49),Z6200,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3619,Z7186,(R Z295 u102 102)⟩,⟨(R Z1070 u86 86),(R Z4610 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1978,Z5306,Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R Z6518 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z484 u26 26),Z3858,Z7375,(R Z484 u26 26)⟩,⟨Z1202,Z4812,Z1202,Z1202⟩,⟨Z2135,(R Z5679 u102 102),Z2135,Z2135⟩,⟨Z3008,(R Z6737 u94 94),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z658 79),(R Z4086 u102 102),(R (R Z7536 u88 88) u116 116),(R u79 Z658 79)⟩,⟨Z1453,Z4999,Z1453,Z1453⟩,⟨Z2348,(R Z5976 u88 88),Z2348,Z2348⟩,⟨Z3209,(R Z6853 u116 116),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R Z7042 u94 94),(R u65 Z130 65)⟩,⟨(R Z888 u26 26),Z4444,(R (R Z7763 u98 98) u116 116),(R Z888 u26 26)⟩,⟨(R (R u36 Z1839 36) u44 44),Z5177,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u113 Z2632 113),Z6264,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3677,(R Z7211 u88 88),(R u79 Z343 79)⟩,⟨(R u22 Z1088 22),Z4672,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2025,Z5457,Z2025,Z2025⟩,⟨Z2872,(R Z6562 u98 98),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z518 15),Z3883,(R Z7435 u94 94),(R u15 Z518 15)⟩,⟨Z1287,Z4858,Z1287,Z1287⟩,⟨(R u108 Z2165 108),Z5731,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3056 127),(R Z6765 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z697,Z4138,(R Z7556 u88 88),Z697⟩,⟨(R u22 Z1502 22),(R Z5028 u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2365,Z6024,Z2365,Z2365⟩,⟨(R u63 Z3241 63),(R Z6887 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3268 63),(R Z6932 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z736 15),Z4196,(R (R Z7693 u94 94) u98 98),(R u15 Z736 15)⟩,⟨Z1606,Z5065,Z1606,Z1606⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6102,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩⟩,⟨⟨(R Z192 u100 100),Z3539,(R Z7122 u94 94),(R Z192 u100 100)⟩,⟨Z966,Z4504,Z7804,Z966⟩,⟨(R Z1919 u102 102),Z5245,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2719 49),Z6346,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3739,Z7268,(R Z402 u88 88)⟩,⟨Z1167,Z4745,Z1167,Z1167⟩,⟨(R u48 (R u36 Z2048 36) 48),Z5500,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨(R u49 Z2930 49),Z6630,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u92 Z594 92),Z4003,Z7485,(R u92 Z594 92)⟩,⟨(R u92 Z1371 92),Z4914,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u108 Z2271 108),(R Z5800 u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3128 63),(R Z6802 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3320,(R (R Z6982 u94 94) u98 98),(R u1 Z38 1)⟩,⟨(R u15 Z759 15),Z4252,(R Z7719 u94 94),(R u15 Z759 15)⟩,⟨(R u36 Z1725 36),(R Z5118 u102 102),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u113 Z2534 113),Z6156,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3589,(R Z7155 u116 116),(R u65 Z238 65)⟩,⟨(R u92 Z998 92),Z4542,(R Z7852 u116 116),(R u92 Z998 92)⟩,⟨Z1937,(R Z5280 u102 102),Z1937,Z1937⟩,⟨Z2781,(R Z6412 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R Z7316 u88 88),(R u65 Z447 65)⟩,⟨Z1190,Z4781,Z1190,Z1190⟩,⟨Z2112,Z5629,Z2112,Z2112⟩,⟨Z2986,Z6714,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z621 15),Z4050,(R (R Z7520 u88 88) u94 94),(R u15 Z621 15)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4959,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R Z2321 u47 47),Z5850,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3177,(R Z6837 u94 94),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3420,Z7010,(R u1 Z89 1)⟩,⟨(R Z810 u112 112),Z4352,(R Z7744 u98 98),(R Z810 u112 112)⟩,⟨(R Z1815 u100 100),Z5147,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2550 49),Z6218,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3639,Z7193,(R (R Z299 u86 86) u102 102)⟩,⟨Z1075,Z4624,Z1075,Z1075⟩,⟨Z1990,Z5431,Z1990,Z1990⟩,⟨(R u127 Z2837 127),(R Z6526 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u90 Z495 90),Z3863,(R Z7395 u116 116),(R u90 Z495 90)⟩,⟨Z1248,Z4835,Z1248,Z1248⟩,⟨Z2143,Z5700,Z2143,Z2143⟩,⟨Z3012,Z6744,Z3012,Z3012⟩⟩,⟨⟨Z671,Z4098,(R Z7542 u88 88),Z671⟩,⟨Z1464,Z5005,Z1464,Z1464⟩,⟨(R u48 Z2352 48),(R Z5988 u94 94),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3217,Z6861,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3467,(R Z7072 u98 98),(R u36 Z156 36)⟩,⟨Z917,Z4460,(R (R Z7767 u98 98) u116 116),Z917⟩,⟨Z1871,Z5192,Z1871,Z1871⟩,⟨(R u113 Z2636 113),Z6292,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z353,Z3684,(R Z7239 u94 94),Z353⟩,⟨(R u22 Z1092 22),Z4688,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2030,Z5463,Z2030,Z2030⟩,⟨Z2881,Z6572,Z2881,Z2881⟩⟩,⟨⟨(R u79 Z539 79),Z3922,(R Z7442 u94 94),(R u79 Z539 79)⟩,⟨(R u90 Z1322 90),(R Z4871 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2174 108),Z5738,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3063 127),(R Z6779 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z708,Z4146,(R (R Z7564 u88 88) u116 116),Z708⟩,⟨(R u22 Z1509 22),Z5035,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2380,Z6032,Z2380,Z2380⟩,⟨(R u127 Z3250 127),(R Z6898 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R u48 Z3272 48) 63),Z6939,(R u65 Z24 65)⟩,⟨(R u79 Z744 79),Z4210,(R Z7697 u94 94),(R u79 Z744 79)⟩,⟨(R Z1631 u28 28),Z5070,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u49 Z2515 49),(R Z6116 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3547,(R Z7129 u98 98),(R u1 Z200 1)⟩,⟨Z971,Z4512,(R Z7815 u116 116),Z971⟩,⟨Z1925,Z5255,Z1925,Z1925⟩,⟨(R u113 Z2733 113),(R (R Z6362 u88 88) u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z406,Z3759,(R Z7280 u116 116),Z406⟩,⟨(R Z1176 u88 88),Z4751,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5508,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2946 113),Z6660,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z4008,(R (R Z7490 u88 88) u94 94),(R u108 (R u92 Z601 92) 108)⟩,⟨Z1393,Z4920,Z1393,Z1393⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z5809 u102 102),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u63 Z3139 63),(R Z6807 u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,(R Z6986 u94 94),(R u1 Z42 1)⟩,⟨(R u15 Z763 15),Z4324,(R Z7729 u94 94),(R u15 Z763 15)⟩,⟨Z1765,Z5130,Z1765,Z1765⟩,⟨(R u113 Z2538 113),Z6174,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z256,Z3596,Z7168,Z256⟩,⟨(R (R Z1019 u88 88) u116 116),Z4547,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1942,Z5285,Z1942,Z1942⟩,⟨(R (R Z2802 u86 86) u102 102),Z6434,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z455,Z3830,(R Z7351 u94 94),Z455⟩,⟨(R u22 Z1194 22),Z4801,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2119,(R Z5654 u102 102),Z2119,Z2119⟩,⟨(R Z2991 u26 26),(R Z6721 u98 98),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z633 15),Z4056,(R (R Z7525 u88 88) u98 98),(R u15 Z633 15)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z4964,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2329,Z5958,Z2329,Z2329⟩,⟨Z3195,(R Z6841 u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3436,Z7018,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4364,(R Z7750 u98 98),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1822 36),(R Z5162 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2576 113),Z6226,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3658,Z7200,(R u15 Z314 15)⟩,⟨(R u22 Z1080 22),Z4638,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2004,Z5443,Z2004,Z2004⟩,⟨(R u127 Z2847 127),(R Z6540 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u90 Z502 90),Z3873,(R Z7403 u88 88),(R u90 Z502 90)⟩,⟨(R u90 Z1262 90),Z4848,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2153,(R Z5717 u102 102),Z2153,Z2153⟩,⟨(R u63 Z3024 63),Z6749,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z688,Z4112,(R Z7546 u88 88),Z688⟩,⟨Z1490,Z5010,Z1490,Z1490⟩,⟨Z2357,Z5996,Z2357,Z2357⟩,⟨(R Z3226 u94 94),Z6872,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3495,(R (R Z7084 u88 88) u94 94),(R u36 Z160 36)⟩,⟨Z934,Z4470,(R Z7779 u116 116),Z934⟩,⟨Z1879,(R Z5213 u102 102),Z1879,Z1879⟩,⟨Z2658,(R Z6309 u98 98),Z2658,Z2658⟩⟩,⟨⟨Z377,Z3703,(R Z7244 u94 94),Z377⟩,⟨(R u22 Z1096 22),Z4708,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2034,(R Z5476 u102 102),Z2034,Z2034⟩,⟨Z2885,Z6588,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z550 79),Z3978,(R Z7449 u98 98),(R u79 Z550 79)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z4877,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2189,Z5745,Z2189,Z2189⟩,⟨Z3082,Z6784,Z3082,Z3082⟩⟩,⟨⟨(R Z718 u94 94),Z4160,(R (R Z7585 u94 94) u116 116),(R Z718 u94 94)⟩,⟨Z1516,Z5042,Z1516,Z1516⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6058 u94 94),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3254 127),(R Z6906 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3292 127),(R (R Z6949 u88 88) u98 98),(R u65 Z28 65)⟩,⟨(R u79 Z748 79),Z4224,(R Z7706 u94 94),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5091,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6128 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z218,Z3559,(R (R Z7134 u98 98) u116 116),Z218⟩,⟨Z977,Z4524,(R Z7827 u116 116),Z977⟩,⟨Z1929,Z5260,Z1929,Z1929⟩,⟨(R u113 Z2745 113),(R Z6374 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3763,Z7292,(R u1 Z415 1)⟩,⟨Z1181,Z4766,Z1181,Z1181⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5599 u102 102),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2955 113),(R Z6692 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z4024,(R (R Z7498 u88 88) u116 116),(R u108 (R u92 Z607 92) 108)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z4928 u102 102),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z5816 u102 102),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u127 Z3153 127),Z6816,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,(R Z6991 u94 94),(R u65 Z62 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4336 u102 102),(R Z7734 u98 98),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u36 Z1773 36),Z5137,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2542 49),(R Z6190 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3615,(R Z7177 u94 94),(R u22 Z267 22)⟩,⟨(R u22 Z1032 22),(R Z4592 u102 102),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1946,Z5296,Z1946,Z1946⟩,⟨Z2806,(R (R Z6494 u94 94) u98 98),Z2806,Z2806⟩⟩,⟨⟨Z472,Z3847,(R (R Z7359 u98 98) u116 116),Z472⟩,⟨(R u22 Z1198 22),Z4806,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2130,Z5661,Z2130,Z2130⟩,⟨Z3002,(R Z6728 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z647 79),Z4076,(R (R Z7530 u88 88) u98 98),(R u79 Z647 79)⟩,⟨(R u92 Z1440 92),Z4988,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2343,Z5968,Z2343,Z2343⟩,⟨Z3200,(R Z6846 u98 98),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,(R Z7031 u116 116),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4426,(R Z7755 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1830 36),Z5169,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2597 49),Z6244,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3670,(R Z7206 u88 88),(R u79 Z334 79)⟩,⟨(R u22 Z1084 22),Z4652,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2010,Z5452,Z2010,Z2010⟩,⟨Z2855,(R Z6554 u98 98),Z2855,Z2855⟩⟩,⟨⟨Z507,Z3879,(R Z7413 u98 98),Z507⟩,⟨(R u90 Z1268 90),Z4853,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2157 u44 44),(R Z5723 u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3045 127),Z6755,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z693,Z4122,(R Z7551 u88 88),Z693⟩,⟨(R Z1495 u94 94),(R Z5023 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 Z2361 48),Z6008,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3233 63),Z6880,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z173,Z3501,(R Z7091 u88 88),Z173⟩,⟨Z948,Z4482,Z7792,Z948⟩,⟨Z1886,Z5220,Z1886,Z1886⟩,⟨(R u36 Z2666 36),Z6326,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z383,Z3716,(R Z7248 u98 98),Z383⟩,⟨Z1135,Z4730,Z1135,Z1135⟩,⟨(R u48 Z2038 48),Z5481,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6596,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z557 79),Z3983,Z7454,(R u79 Z557 79)⟩,⟨Z1341,Z4901,Z1341,Z1341⟩,⟨(R (R Z2214 u44 44) u47 47),Z5752,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6790 u116 116),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R Z722 u94 94),Z4172,(R Z7602 u116 116),(R Z722 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5054,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6068,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3259 127),Z6910,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3265 63),(R Z6921 u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z731 15),Z4186,(R (R Z7689 u94 94) u98 98),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5061,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R Z6092 u116 116),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩⟩,⟨⟨(R Z189 u100 100),Z3528,(R Z7119 u94 94),(R Z189 u100 100)⟩,⟨Z961,Z4494,Z7799,Z961⟩,⟨Z1911,Z5239,Z1911,Z1911⟩,⟨(R u49 Z2706 49),(R Z6340 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z397,Z3733,Z7258,Z397⟩,⟨Z1151,Z4738,Z1151,Z1151⟩,⟨(R u48 Z2044 48),Z5491,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2920 49),(R Z6620 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4000,(R Z7471 u116 116),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1366 u28 28),Z4908,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2224 108),(R Z5795 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3125 63),(R (R Z6796 u88 88) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨Z35,(R Z3316 u112 112),(R (R Z6956 u88 88) u116 116),Z35⟩,⟨(R u79 Z755 79),Z4244,(R Z7714 u94 94),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5100,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),Z6140,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3577,Z7148,(R u65 Z232 65)⟩,⟨Z989,Z4534,(R Z7849 u116 116),Z989⟩,⟨Z1934,Z5266,Z1934,Z1934⟩,⟨(R u22 Z2769 22),(R Z6398 u88 88),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R Z7307 u88 88),(R u65 Z440 65)⟩,⟨Z1187,Z4773,Z1187,Z1187⟩,⟨Z2107,Z5606,Z2107,Z2107⟩,⟨Z2966,(R Z6708 u116 116),Z2966,Z2966⟩⟩,⟨⟨Z618,Z4044,(R (R Z7516 u88 88) u94 94),Z618⟩,⟨(R u92 Z1429 92),Z4955,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2313,Z5838,Z2313,Z2313⟩,⟨(R u127 Z3165 127),(R Z6833 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,(R Z6999 u98 98),(R u65 Z69 65)⟩,⟨(R u79 Z789 79),Z4344,(R Z7740 u98 98),(R u79 Z789 79)⟩,⟨(R Z1812 u100 100),Z5143,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2547 49),Z6202,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3620,(R Z7188 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),(R Z4612 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1983,Z5310,Z1983,Z1983⟩,⟨(R u63 Z2821 63),(R Z6520 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z485 u26 26),Z3859,(R Z7380 u116 116),(R Z485 u26 26)⟩,⟨Z1207,Z4826,Z1207,Z1207⟩,⟨Z2136,Z5685,Z2136,Z2136⟩,⟨(R u90 Z3009 90),(R Z6738 u98 98),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4088 u102 102),(R Z7537 u88 88),(R u79 Z659 79)⟩,⟨Z1454,Z5000,Z1454,Z1454⟩,⟨(R u48 Z2349 48),Z5978,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3211,Z6854,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z139,Z3463,Z7047,Z139⟩,⟨(R u90 Z904 90),Z4448,(R Z7764 u98 98),(R u90 Z904 90)⟩,⟨(R (R u36 Z1840 36) u44 44),Z5186,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2633 113),Z6272,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3680,(R (R Z7212 u88 88) u116 116),(R u79 Z344 79)⟩,⟨(R u22 Z1089 22),Z4673,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2027,Z5459,Z2027,Z2027⟩,⟨Z2875,(R Z6564 u98 98),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z519 15),Z3885,(R Z7436 u94 94),(R u15 Z519 15)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z4868 u102 102),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u108 Z2166 108),Z5735,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3057 127),(R Z6768 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z702,Z4140,(R (R Z7561 u88 88) u116 116),Z702⟩,⟨Z1503,Z5029,Z1503,Z1503⟩,⟨Z2366,Z6026,Z2366,Z2366⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6890 u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3269 63),(R Z6935 u94 94),(R u65 Z21 65)⟩,⟨(R (R u15 Z741 15) u47 47),Z4204,(R (R (R Z7694 u94 94) u98 98) u116 116),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1627 u28 28),Z5066,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),Z6110,(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩⟩,⟨⟨(R Z193 u100 100),Z3540,(R Z7124 u94 94),(R Z193 u100 100)⟩,⟨Z967,Z4506,Z7807,Z967⟩,⟨(R Z1920 u102 102),Z5246,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2727 113),Z6348,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3741,Z7270,(R Z403 u88 88)⟩,⟨Z1168,Z4748,Z1168,Z1168⟩,⟨(R u36 Z2049 36),Z5501,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2932 49),(R Z6644 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u108 Z595 108),Z4004,(R Z7486 u116 116),(R u108 Z595 108)⟩,⟨(R u92 Z1375 92),Z4916,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u108 Z2272 108),(R Z5801 u102 102),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3136 63),(R (R Z6803 u88 88) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,(R Z6983 u94 94),(R u1 Z39 1)⟩,⟨(R u15 Z760 15),Z4318,(R (R Z7720 u94 94) u116 116),(R u15 Z760 15)⟩,⟨Z1729,Z5124,Z1729,Z1729⟩,⟨(R u113 Z2535 113),(R Z6158 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3591,Z7159,(R u65 Z239 65)⟩,⟨Z999,Z4543,Z999,Z999⟩,⟨Z1939,(R Z5282 u102 102),Z1939,Z1939⟩,⟨Z2790,Z6416,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z449 65),Z3826,(R (R Z7317 u88 88) u116 116),(R u65 Z449 65)⟩,⟨Z1191,Z4782,Z1191,Z1191⟩,⟨Z2113,Z5644,Z2113,Z2113⟩,⟨(R Z2988 u26 26),Z6716,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),Z4052,(R (R Z7522 u88 88) u98 98),(R u15 Z622 15)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4960,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2326,Z5872,Z2326,Z2326⟩,⟨Z3182,(R Z6838 u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3432,Z7012,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4358,(R Z7746 u98 98),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R Z5157 u102 102),Z1817,Z1817⟩,⟨(R u49 Z2551 49),Z6220,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z300,Z3641,Z7195,Z300⟩,⟨(R u22 Z1077 22),Z4625,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z1999 u47 47),Z5432,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u127 Z2840 127),(R Z6530 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3864,(R (R Z7400 u88 88) u94 94),(R u90 Z497 90)⟩,⟨(R Z1257 u26 26),Z4838,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2144,Z5705,Z2144,Z2144⟩,⟨Z3018,(R Z6745 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z676,Z4100,(R (R Z7543 u88 88) u116 116),Z676⟩,⟨Z1465,Z5006,Z1465,Z1465⟩,⟨Z2353,(R Z5990 u98 98),Z2353,Z2353⟩,⟨Z3220,(R Z6866 u116 116),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3488,Z7078,(R u36 Z157 36)⟩,⟨Z922,Z4464,(R Z7768 u98 98),Z922⟩,⟨Z1873,Z5209,Z1873,Z1873⟩,⟨(R Z2645 u116 116),(R Z6294 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z365,Z3686,(R Z7240 u94 94),Z365⟩,⟨(R u22 Z1093 22),Z4692,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u36 Z2031 36),(R Z5473 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2882,Z6576,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z543 79),Z3966,(R Z7444 u98 98),(R u79 Z543 79)⟩,⟨(R u90 Z1323 90),(R Z4873 u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2175 108),Z5740,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3068,Z6780,Z3068,Z3068⟩⟩,⟨⟨Z710,Z4148,(R (R Z7565 u88 88) u116 116),Z710⟩,⟨Z1510,Z5037,Z1510,Z1510⟩,⟨Z2381,Z6034,Z2381,Z2381⟩,⟨(R u127 Z3251 127),Z6901,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3273 63),(R Z6943 u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z745 79),Z4211,(R Z7698 u94 94),(R u79 Z745 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5071,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2518 49),Z6118,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3548,(R Z7130 u98 98),(R u1 Z201 1)⟩,⟨Z973,(R Z4518 u102 102),Z7817,Z973⟩,⟨Z1926,Z5256,Z1926,Z1926⟩,⟨(R u113 Z2738 113),(R (R Z6364 u88 88) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3760,Z7288,(R u1 Z408 1)⟩,⟨(R Z1177 u88 88),Z4753,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z5587,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2947 113),(R Z6662 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4016 u102 102),(R (R Z7491 u88 88) u98 98),(R u108 Z604 108)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4922,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z5810 u102 102),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u63 Z3140 63),(R Z6808 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,(R Z6988 u94 94),(R u1 Z43 1)⟩,⟨(R u15 Z764 15),Z4326,(R (R Z7730 u94 94) u116 116),(R u15 Z764 15)⟩,⟨(R u36 Z1770 36),Z5131,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2539 113),Z6176,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3602,Z7169,(R u22 Z261 22)⟩,⟨Z1023,Z4548,Z1023,Z1023⟩,⟨Z1943,Z5289,Z1943,Z1943⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6438 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z459,Z3831,(R Z7353 u98 98),Z459⟩,⟨(R u22 Z1195 22),Z4802,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2121,Z5655,Z2121,Z2121⟩,⟨Z2997,Z6723,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z634 15),Z4062,(R (R Z7527 u88 88) u98 98),(R u15 Z634 15)⟩,⟨(R u92 Z1437 92),Z4965,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2330,Z5960,Z2330,Z2330⟩,⟨Z3196,(R Z6842 u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,(R Z7019 u116 116),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4366,(R (R Z7751 u98 98) u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1824 36),(R Z5163 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6230,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3661,(R Z7202 u88 88),(R u15 Z320 15)⟩,⟨(R u22 Z1081 22),Z4640,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2006,(R Z5445 u102 102),Z2006,Z2006⟩,⟨(R u127 Z2849 127),(R Z6544 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z503,Z3874,(R Z7404 u88 88),Z503⟩,⟨(R u90 Z1264 90),(R Z4850 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2154,(R Z5718 u102 102),Z2154,Z2154⟩,⟨(R u63 Z3025 63),(R Z6750 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z689,Z4116,(R Z7548 u88 88),Z689⟩,⟨Z1491,Z5011,Z1491,Z1491⟩,⟨Z2358,Z6000,Z2358,Z2358⟩,⟨(R Z3227 u94 94),Z6873,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3496,(R (R Z7085 u88 88) u98 98),(R u36 Z161 36)⟩,⟨Z935,Z4472,Z7780,Z935⟩,⟨Z1880,Z5214,Z1880,Z1880⟩,⟨(R u36 Z2661 36),(R Z6310 u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z378,Z3704,(R (R Z7245 u94 94) u116 116),Z378⟩,⟨(R u22 Z1102 22),Z4722,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u48 (R u36 Z2035 36) 48),(R Z5478 u102 102),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨Z2888,(R Z6590 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z551 79),Z3980,(R (R Z7450 u98 98) u116 116),(R u79 Z551 79)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z4880,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2203,Z5746,Z2203,Z2203⟩,⟨(R Z3092 u44 44),Z6785,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z719,Z4164,(R Z7590 u98 98),Z719⟩,⟨(R u22 Z1520 22),Z5044,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6062 u98 98),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3255 127),(R Z6907 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 Z3294 127),(R Z6950 u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z749 79),Z4228,(R Z7708 u94 94),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5093 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6130 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3560,(R Z7135 u98 98),(R u65 Z221 65)⟩,⟨Z980,Z4528,(R Z7830 u116 116),Z980⟩,⟨Z1930,Z5261,Z1930,Z1930⟩,⟨Z2753,(R Z6386 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z423 1),Z3764,(R Z7293 u88 88),(R u1 Z423 1)⟩,⟨(R u22 Z1183 22),Z4767,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z5600,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2956 113),Z6700,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u92 Z608 92),Z4028,(R Z7500 u88 88),(R u92 Z608 92)⟩,⟨(R u92 Z1425 92),Z4931,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z5817,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u127 Z3154 127),(R (R Z6829 u94 94) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3366,(R Z6993 u98 98),(R u65 Z63 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4338,(R Z7735 u98 98),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1784,(R Z5139 u102 102),Z1784,Z1784⟩,⟨(R u49 Z2543 49),(R Z6194 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z275,Z3616,(R Z7178 u98 98),Z275⟩,⟨Z1063,(R Z4596 u102 102),Z1063,Z1063⟩,⟨Z1948,Z5297,Z1948,Z1948⟩,⟨(R u63 Z2808 63),(R (R Z6496 u94 94) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3848,(R Z7360 u98 98),(R Z480 u26 26)⟩,⟨Z1199,Z4808,Z1199,Z1199⟩,⟨Z2131,Z5662,Z2131,Z2131⟩,⟨Z3003,Z6729,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z648 79),Z4078,(R Z7532 u88 88),(R u79 Z648 79)⟩,⟨(R u92 Z1445 92),Z4990,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2344,Z5970,Z2344,Z2344⟩,⟨Z3201,(R Z6847 u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3454,Z7032,(R u65 Z127 65)⟩,⟨Z864,Z4428,(R (R Z7756 u98 98) u116 116),Z864⟩,⟨(R u36 Z1831 36),Z5171,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2598 49),(R Z6250 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3671,(R Z7207 u88 88),(R u79 Z335 79)⟩,⟨(R u22 Z1085 22),Z4656,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2015,Z5453,Z2015,Z2015⟩,⟨Z2859,(R Z6556 u98 98),Z2859,Z2859⟩⟩,⟨⟨Z512,Z3880,(R Z7420 u116 116),Z512⟩,⟨Z1273,Z4854,Z1273,Z1273⟩,⟨(R Z2158 u44 44),(R Z5724 u102 102),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3049 127),Z6757,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z694,Z4124,(R Z7553 u88 88),Z694⟩,⟨(R Z1496 u94 94),(R Z5024 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 Z2362 48),Z6016,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3234 63),(R Z6881 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z178,Z3503,(R (R Z7092 u88 88) u116 116),Z178⟩,⟨Z949,Z4484,Z7793,Z949⟩,⟨Z1891,Z5221,Z1891,Z1891⟩,⟨(R u36 Z2667 36),Z6328,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z386,Z3718,(R Z7249 u98 98),Z386⟩,⟨Z1136,Z4732,Z1136,Z1136⟩,⟨(R u48 Z2039 48),Z5483,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6600,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z562,Z3984,(R Z7458 u116 116),Z562⟩,⟨Z1355,Z4902,Z1355,Z1355⟩,⟨(R u108 Z2217 108),(R Z5789 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6791,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R Z723 u94 94),Z4178,(R Z7615 u116 116),(R Z723 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5055,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6070,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6914 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3266 63),(R Z6929 u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z732 15),Z4188,(R (R Z7690 u94 94) u98 98),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5062,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z6096,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩⟩,⟨⟨(R Z190 u100 100),Z3536,(R Z7120 u94 94),(R Z190 u100 100)⟩,⟨Z964,Z4496,(R Z7800 u116 116),Z964⟩,⟨Z1912,Z5242,Z1912,Z1912⟩,⟨(R u49 Z2707 49),Z6342,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3735,(R Z7262 u116 116),(R Z400 u88 88)⟩,⟨Z1153,Z4740,Z1153,Z1153⟩,⟨(R u48 Z2045 48),Z5492,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2921 49),Z6626,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4001,Z7472,(R (R Z590 u28 28) u44 44)⟩,⟨(R u92 Z1369 92),Z4910,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u108 Z2225 108),(R Z5797 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3126 63),(R Z6797 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R Z6957 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z757 79),Z4248,(R (R Z7715 u94 94) u116 116),(R u79 Z757 79)⟩,⟨(R u36 Z1723 36),Z5101,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2532 113),Z6142,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3578,Z7151,(R u65 Z233 65)⟩,⟨(R Z995 u28 28),Z4536,(R Z7850 u116 116),(R Z995 u28 28)⟩,⟨Z1935,Z5267,Z1935,Z1935⟩,⟨(R u22 Z2771 22),(R Z6406 u94 94),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u65 Z441 65),Z3774,(R (R Z7309 u88 88) u94 94),(R u65 Z441 65)⟩,⟨Z1188,(R Z4775 u102 102),Z1188,Z1188⟩,⟨Z2108,Z5607,Z2108,Z2108⟩,⟨Z2976,Z6710,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z619 15),Z4046,(R (R Z7518 u88 88) u94 94),(R u15 Z619 15)⟩,⟨(R u92 Z1430 92),(R Z4957 u102 102),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2318 u47 47),Z5844,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3166 127),(R Z6835 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3417,Z7007,(R Z87 u98 98)⟩,⟨(R u79 Z790 79),Z4348,(R Z7741 u98 98),(R u79 Z790 79)⟩,⟨(R Z1813 u100 100),Z5145,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2548 49),Z6204,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3632,(R Z7191 u94 94),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),(R Z4616 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1987,Z5311,Z1987,Z1987⟩,⟨(R u63 Z2826 63),(R (R Z6522 u94 94) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z491 90),Z3860,(R Z7392 u116 116),(R u90 Z491 90)⟩,⟨Z1235,Z4827,Z1235,Z1235⟩,⟨Z2141,Z5691,Z2141,Z2141⟩,⟨(R u90 Z3010 90),Z6741,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z660 79),Z4092,(R Z7539 u88 88),(R u79 Z660 79)⟩,⟨Z1455,(R Z5003 u102 102),Z1455,Z1455⟩,⟨(R u48 Z2350 48),(R Z5985 u94 94),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3214,Z6855,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z141,Z3464,(R Z7050 u116 116),Z141⟩,⟨(R u90 Z905 90),Z4452,(R Z7765 u98 98),(R u90 Z905 90)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5190,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2634 113),(R Z6284 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3682,(R Z7213 u88 88),(R u79 Z346 79)⟩,⟨(R u22 Z1090 22),Z4676,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2028,Z5461,Z2028,Z2028⟩,⟨Z2878,(R Z6566 u98 98),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z524 15),Z3902,(R Z7437 u94 94),(R u15 Z524 15)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z4869 u102 102),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2168,Z5736,Z2168,Z2168⟩,⟨(R u127 Z3061 127),Z6775,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z704,Z4142,(R Z7562 u88 88),Z704⟩,⟨Z1504,Z5030,Z1504,Z1504⟩,⟨Z2367,Z6028,Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z6894,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 (R u48 Z3270 48) 63),(R Z6936 u98 98),(R u65 Z22 65)⟩,⟨(R u79 Z742 79),Z4206,(R (R Z7695 u94 94) u98 98),(R u79 Z742 79)⟩,⟨(R Z1629 u28 28),Z5067,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2509 49),Z6112,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z194,Z3542,(R (R Z7125 u94 94) u116 116),Z194⟩,⟨Z969,Z4508,Z7813,Z969⟩,⟨(R Z1922 u102 102),Z5247,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2731 113),(R Z6350 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3756,(R Z7275 u116 116),(R Z404 u88 88)⟩,⟨Z1171,Z4749,Z1171,Z1171⟩,⟨(R u48 Z2050 48),Z5506,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2940 113),Z6650,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u92 Z599 92),Z4006,(R Z7487 u116 116),(R u92 Z599 92)⟩,⟨(R u92 Z1376 92),Z4918,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u108 Z2278 108),(R Z5804 u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3137 63),(R Z6804 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3324,(R Z6984 u94 94),(R u1 Z40 1)⟩,⟨(R u15 Z761 15),Z4320,(R (R Z7727 u94 94) u116 116),(R u15 Z761 15)⟩,⟨Z1730,Z5127,Z1730,Z1730⟩,⟨(R u113 Z2536 113),(R Z6160 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z244,Z3593,Z7162,Z244⟩,⟨(R u92 Z1004 92),Z4544,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z1940,(R Z5283 u102 102),Z1940,Z1940⟩,⟨(R Z2800 u102 102),Z6420,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3828,(R (R Z7343 u94 94) u98 98),(R u65 Z450 65)⟩,⟨Z1192,Z4783,Z1192,Z1192⟩,⟨Z2115,Z5650,Z2115,Z2115⟩,⟨(R Z2989 u26 26),(R Z6717 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z631 15),Z4053,(R (R Z7523 u88 88) u98 98),(R u15 Z631 15)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z4961,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2327,Z5954,Z2327,Z2327⟩,⟨Z3188,(R Z6839 u98 98),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3433,Z7014,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4360,(R Z7747 u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1819 36),(R Z5158 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2572 113),(R Z6222 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3654,Z7198,(R u15 Z308 15)⟩,⟨(R u22 Z1078 22),Z4628,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R Z2001 u47 47),Z5436,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z2841 127),(R Z6534 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z498,Z3866,(R (R Z7401 u88 88) u98 98),Z498⟩,⟨(R Z1259 u26 26),Z4841,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2145,Z5706,Z2145,Z2145⟩,⟨(R u63 Z3019 63),Z6747,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z677,Z4104,(R Z7544 u88 88),Z677⟩,⟨Z1470,Z5007,Z1470,Z1470⟩,⟨Z2355,(R Z5992 u98 98),Z2355,Z2355⟩,⟨Z3224,Z6867,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z158,Z3489,(R Z7079 u116 116),Z158⟩,⟨Z925,Z4466,(R Z7773 u116 116),Z925⟩,⟨Z1874,Z5210,Z1874,Z1874⟩,⟨(R u36 Z2655 36),Z6298,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z375,Z3697,(R Z7241 u94 94),Z375⟩,⟨(R u22 Z1094 22),Z4700,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u48 Z2032 48),(R Z5474 u102 102),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2883,Z6578,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z544 79),Z3974,(R Z7445 u98 98),(R u79 Z544 79)⟩,⟨(R u90 Z1324 90),(R Z4874 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2178 108),Z5742,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3071,(R Z6782 u94 94),Z3071,Z3071⟩⟩,⟨⟨Z712,(R Z4154 u102 102),(R Z7566 u88 88),Z712⟩,⟨(R u22 Z1514 22),Z5040,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2384,Z6040,Z2384,Z2384⟩,⟨(R u127 Z3252 127),Z6902,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 (R u48 Z3274 48) 63),Z6944,(R u65 Z26 65)⟩,⟨(R u79 Z746 79),Z4212,(R (R Z7702 u94 94) u116 116),(R u79 Z746 79)⟩,⟨Z1659,Z5072,Z1659,Z1659⟩,⟨(R u49 Z2524 49),(R Z6125 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3553,(R Z7131 u98 98),(R u1 Z207 1)⟩,⟨Z974,(R Z4520 u102 102),(R Z7820 u116 116),Z974⟩,⟨Z1927,Z5257,Z1927,Z1927⟩,⟨(R u113 Z2739 113),(R Z6366 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3761,(R Z7290 u116 116),(R u1 Z411 1)⟩,⟨(R Z1179 u88 88),Z4757,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5591,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2952 113),(R Z6664 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u92 Z605 92),Z4018,(R Z7494 u88 88),(R u92 Z605 92)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4925,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z5814 u102 102),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u127 Z3151 127),Z6811,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,(R (R Z6989 u94 94) u116 116),(R u1 Z44 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4328,(R (R Z7731 u94 94) u116 116),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u36 Z1771 36),Z5135,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2540 113),(R Z6178 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z262,Z3613,Z7173,Z262⟩,⟨(R u22 Z1025 22),Z4550,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1944,Z5290,Z1944,Z1944⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6440 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z460,Z3832,(R Z7355 u98 98),Z460⟩,⟨(R u22 Z1196 22),(R Z4804 u102 102),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2122,Z5656,Z2122,Z2122⟩,⟨(R u90 Z2998 90),Z6724,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4064,(R (R (R Z7528 u88 88) u98 98) u116 116),(R u79 Z645 79)⟩,⟨(R u92 Z1438 92),Z4980,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2338,Z5962,Z2338,Z2338⟩,⟨Z3197,(R Z6844 u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,Z7020,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4368,(R Z7752 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1825 36),(R Z5164 u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2594,Z6234,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z328 79),Z3665,(R (R Z7204 u88 88) u94 94),(R u79 Z328 79)⟩,⟨(R u22 Z1082 22),Z4644,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2007,Z5447,Z2007,Z2007⟩,⟨(R u127 Z2850 127),(R Z6548 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u90 Z504 90),Z3875,(R (R Z7408 u88 88) u116 116),(R u90 Z504 90)⟩,⟨(R u90 Z1265 90),Z4851,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2155,(R Z5720 u102 102),Z2155,Z2155⟩,⟨(R u63 Z3036 63),(R Z6753 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z690,Z4118,(R (R Z7549 u88 88) u116 116),Z690⟩,⟨Z1493,(R Z5021 u102 102),Z1493,Z1493⟩,⟨(R u48 Z2359 48),Z6004,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3228 u94 94),(R Z6878 u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨Z162,Z3498,(R Z7088 u88 88),Z162⟩,⟨Z937,(R Z4478 u102 102),Z7781,Z937⟩,⟨Z1881,Z5215,Z1881,Z1881⟩,⟨(R u36 Z2664 36),(R Z6312 u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z379,Z3706,(R Z7246 u94 94),Z379⟩,⟨Z1129,Z4724,Z1129,Z1129⟩,⟨(R u36 Z2036 36),(R Z5479 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2899,(R Z6592 u116 116),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z555 79),Z3981,(R Z7451 u98 98),(R u79 Z555 79)⟩,⟨(R u90 Z1334 90),Z4886,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2204,Z5750,Z2204,Z2204⟩,⟨(R (R Z3094 u28 28) u44 44),Z6786,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R Z720 u94 94),Z4168,(R (R Z7594 u98 98) u116 116),(R Z720 u94 94)⟩,⟨(R Z1523 u26 26),Z5048,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R Z2397 u112 112),(R Z6064 u98 98),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3256 127),Z6908,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u127 Z3295 127),(R Z6951 u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z750 79),Z4232,(R (R Z7709 u94 94) u116 116),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5094,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6132 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3561,(R Z7136 u98 98),(R u65 Z225 65)⟩,⟨Z982,Z4530,(R Z7831 u116 116),Z982⟩,⟨Z1931,Z5262,Z1931,Z1931⟩,⟨Z2761,(R (R Z6390 u88 88) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z426 1),Z3765,(R Z7296 u94 94),(R u1 Z426 1)⟩,⟨(R u22 Z1184 22),Z4769,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2083,Z5601,Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6702 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 Z609 108),Z4032,(R (R (R Z7512 u88 88) u94 94) u98 98),(R u108 Z609 108)⟩,⟨(R u92 Z1426 92),Z4934,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z6830 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3392,(R Z6994 u98 98),(R u65 Z64 65)⟩,⟨(R u79 Z785 79),Z4340,(R Z7737 u98 98),(R u79 Z785 79)⟩,⟨Z1808,Z5140,Z1808,Z1808⟩,⟨(R u49 Z2544 49),(R Z6196 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z284,Z3617,Z7181,Z284⟩,⟨Z1064,(R Z4600 u102 102),Z1064,Z1064⟩,⟨Z1950,Z5300,Z1950,Z1950⟩,⟨(R u63 Z2811 63),(R Z6498 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z481,Z3849,Z7363,Z481⟩,⟨Z1200,Z4810,Z1200,Z1200⟩,⟨Z2133,(R Z5673 u102 102),Z2133,Z2133⟩,⟨(R u90 Z3004 90),Z6730,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z656 79),Z4079,(R Z7533 u88 88),(R u79 Z656 79)⟩,⟨Z1447,Z4991,Z1447,Z1447⟩,⟨Z2345,Z5972,Z2345,Z2345⟩,⟨Z3203,Z6848,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,(R Z7034 u116 116),(R u65 Z128 65)⟩,⟨(R u22 Z876 22),(R Z4436 u102 102),(R Z7757 u98 98),(R u22 Z876 22)⟩,⟨(R u36 Z1834 36),Z5173,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2607 49),(R Z6256 u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3672,(R Z7208 u88 88),(R u79 Z340 79)⟩,⟨(R u22 Z1086 22),Z4664,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2016,(R Z5455 u102 102),Z2016,Z2016⟩,⟨Z2866,(R (R Z6558 u98 98) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u15 Z513 15),Z3881,Z7421,(R u15 Z513 15)⟩,⟨Z1274,Z4856,Z1274,Z1274⟩,⟨(R Z2162 u44 44),Z5729,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6761 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z695,Z4130,(R (R Z7554 u88 88) u116 116),Z695⟩,⟨(R Z1497 u94 94),(R Z5026 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u48 Z2363 48),(R Z6018 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3237 63),(R Z6882 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z179,Z3505,(R Z7093 u88 88),Z179⟩,⟨Z950,Z4486,(R Z7794 u116 116),Z950⟩,⟨Z1894,Z5235,Z1894,Z1894⟩,⟨Z2669,Z6334,Z2669,Z2669⟩⟩,⟨⟨Z390,Z3719,(R Z7250 u98 98),Z390⟩,⟨Z1141,Z4733,Z1141,Z1141⟩,⟨Z2040,Z5485,Z2040,Z2040⟩,⟨(R (R Z2911 u88 88) u116 116),Z6604,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z565,Z3990,Z7459,Z565⟩,⟨(R Z1362 u28 28),Z4903,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2218 108),(R Z5790 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 (R u92 Z3113 92) 108),Z6792,(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u15 Z726 15),Z4180,Z7629,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5056,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6072,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),Z6915,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37795 ok37795)

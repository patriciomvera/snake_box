import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s31251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 8117233999950018412552) (lf 57349)) (node (lf 12953329809) (lf 1080977171206242382) (lf 1044949469739221040) (lf 12953329809)) (node (lf 1695823) (lf 16107044904) (lf 1695823) (lf 1695823)) (node (lf 136355549880548) (lf 828739303625916428) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 79174032212100) (lf 3391869) (lf 6789149493632830849036) (lf 79174032212100)) (node (lf 1392780) (lf 117657408552976) (lf 1392780) (lf 1392780)) (node (lf 7852433491) (lf 7822284280641524072506) (lf 7852433491) (lf 7852433491)) (node (lf 13724936103172250681428) (lf 122608700391460) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 79724190736521) (lf 837759151358033948) (lf 909808496374530068) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 1008911876090232856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 123159530176596) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 122608700391472) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 1080963977066709046) (lf 801731997163995174) (lf 14698127515)) (node (lf 1153027620231119008) (lf 10469605404) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564843680) (lf 9150593983432754987092) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375389) (lf 107764958265412) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3227987) (lf 747672308961034248) (lf 1597575)) (node (lf 1368103) (lf 1117010368419266646) (lf 882806689819557944) (lf 1368103)) (node (lf 8781650092566125297806) (lf 1135026961187029032) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2072817) (lf 1044912086343999500) (lf 2072817) (lf 2072817))) (node (node (lf 11476885643) (lf 837759150552727568) (lf 891789696731414540) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 7896161305839299887120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 8265105217603160948794) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 127556167467044) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 1134996726765027356) (lf 93461709930532) (lf 3422740499)) (node (lf 11511308769138242404392) (lf 123151745384472) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 51133398229021) (lf 136355548954736) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105473) (lf 127550328922160) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 1080966176089964602) (lf 828755793683021866) (lf 121506572230805)) (node (lf 11953940565910645915652) (lf 7896134290838605381660) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892515) (lf 12818743391) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 936859779543466058) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3342685) (lf 7231952413996934955016) (lf 4630683653)) (node (lf 26940786663461) (lf 1135039058432458864) (lf 945866977925742652) (lf 26940786663461)) (node (lf 12396716473473078771728) (lf 9298023799943902789678) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040911023) (lf 1004410478975811604) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537279629) (lf 1116999919636250640) (lf 7748569336651822268428) (lf 10537279629)) (node (lf 32439284424723) (lf 85767007469592) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 1080969471202000960) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186360) (lf 1004411579695415334) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10182981046450943836164) (lf 119857706909736) (lf 882806686598234148) (lf 10182981046450943836164)) (node (lf 138001260044443) (lf 1117015860944044056) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053766869) (lf 1008923970718318668) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249018081) (lf 882810542673657912) (lf 17249018081) (lf 17249018081))) (node (node (lf 778267) (lf 1335372) (lf 101159096746032) (lf 778267)) (node (lf 118211393151111) (lf 11677319208) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876165) (lf 882810539452432392) (lf 1876165) (lf 1876165)) (node (lf 3359031) (lf 122609506091088) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 8117504215927661133832) (lf 11208302727)) (node (lf 31339370061833) (lf 963849490866176016) (lf 8560235113882099269700) (lf 31339370061833)) (node (lf 102157552558725185994768402) (lf 9150593962542034059310) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731804368) (lf 122605479559188) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13892706439) (lf 116561319460888) (lf 81371645476884) (lf 13892706439)) (node (lf 1507476) (lf 11677319192) (lf 1507476) (lf 1507476)) (node (lf 8120967193) (lf 14227767372) (lf 8120967193) (lf 8120967193)) (node (lf 9298289549712696230074) (lf 1004410480452206634) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 1080971124630487086) (lf 945870276460675108) (lf 12282159239)) (node (lf 516155) (lf 8855220867485170778140) (lf 516155) (lf 516155)) (node (lf 778319) (lf 8855401038958056620110) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 1004411581708681284) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 113262784528460) (lf 891820483057057840) (lf 1826959)) (node (lf 1053962173398212802) (lf 1008908577555300392) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9076870068535266164902) (lf 105012488208392) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522881) (lf 5460866824533992112136) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 90119) (lf 3359055) (lf 765686706262540296) (lf 90119)) (node (lf 303139) (lf 1135020368882270286) (lf 1044956066809086000) (lf 303139)) (node (lf 100949364644900102929465414) (lf 117653516156968) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958123) (lf 1004410478438940684) (lf 1958123) (lf 1958123))) (node (node (lf 9664798852) (lf 3359103) (lf 882782497342357516) (lf 9664798852)) (node (lf 25841409253391) (lf 136349106503696) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 12482871354) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 111063492804644) (lf 2023543) (lf 2023543))) (node (node (lf 114908697043081) (lf 89620667269148) (lf 8560235087493820203028) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 622616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 119861129461846) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 111063492804656) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 1135014320695902262) (lf 8560118003799113007142) (lf 8043618171440365453450)) (node (lf 565315) (lf 119857237147676) (lf 565315) (lf 565315)) (node (lf 876647) (lf 9150593984532266614870) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 1004413780866187334) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3178841) (lf 8560036922513145774088) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1080983770423492698) (lf 8560226100085774745656) (lf 88858040197222780681601030)) (node (lf 53331750412365) (lf 1117024657037197352) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211051) (lf 105013292859412) (lf 7584211051) (lf 7584211051))) (node (node (lf 42332338626571) (lf 89619861962768) (lf 1044912086343712780) (lf 42332338626571)) (node (lf 35737416622097) (lf 8855401004873196158992) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510330671253) (lf 9298276008120105762874) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926621122665) (lf 14966226980) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10403094675) (lf 100066497314856) (lf 101158828245028) (lf 10403094675)) (node (lf 16711688377) (lf 963883575726948376) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 963883575726948428) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067521) (lf 882810542271004722) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506840682637) (lf 1135014320964337722) (lf 1044928579018031146) (lf 121506840682637)) (node (lf 125357547602052) (lf 8855392004271011168284) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990851) (lf 666607518017028104) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 1044946177043005514) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 828737106011947016) (lf 13221568645)) (node (lf 31339370061863) (lf 79167521751056) (lf 990906273405468732) (lf 31339370061863)) (node (lf 132505178595473) (lf 119858445107246) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 1004413777510744084) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3154255887) (lf 13086556184) (lf 81367081975828) (lf 3154255887)) (node (lf 12550856883) (lf 95660598951960) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553951382) (lf 8043708263219759530048) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 945860936248999974) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295408787) (lf 131954482479144) (lf 1044936275599491108) (lf 14295408787)) (node (lf 1126004372998013082) (lf 864776894657396764) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709890928797) (lf 1117012562409111628) (lf 123709890928797) (lf 123709890928797)) (node (lf 17248821441) (lf 1044940129259290680) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319063) (lf 14362632278) (lf 936849882931986480) (lf 1319063)) (node (lf 1035941177349128326) (lf 1135002771930857512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927751) (lf 1004411577682149384) (lf 7449927751) (lf 7449927751)) (node (lf 3277113) (lf 1044957723190165586) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 666609713080860684) (lf 11208417415)) (node (lf 1400875) (lf 783705505100316688) (lf 1044942873474957380) (lf 1400875)) (node (lf 133605092925651) (lf 8265006136212335362102) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255332403) (lf 122606955348004) (lf 8255332403) (lf 8255332403))) (node (node (lf 26939175854089) (lf 123156241842200) (lf 909808493555843092) (lf 26939175854089)) (node (lf 30239992635415) (lf 1135002771930857496) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 16107044940) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227422780) (lf 1004418177033715754) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 31337759285257) (lf 878304194132918326) (lf 127551134302244) (lf 31337759285257)) (node (lf 1564859) (lf 7822257242551085383708) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 9150566958536455831630) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 936856487451033668) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 119857706909772) (lf 990899676335603760) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 105558217064488) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751488355205487820840) (lf 1004384090159480844) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227973) (lf 630578718649188360) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 882780298319003656) (lf 1106053)) (node (lf 1368227) (lf 1080980471888609364) (lf 7674728338052042227762) (lf 1368227)) (node (lf 131405666967755) (lf 136347495530536) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 936825694683004940) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3539327) (lf 990868890009862156) (lf 2885804043)) (node (lf 91277957943850287122137102) (lf 1080943082922934288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852499029) (lf 123157785346106) (lf 7852499029) (lf 7852499029)) (node (lf 16712130803) (lf 114355585286180) (lf 16712130803) (lf 16712130803))) (node (node (lf 7674566190327676371080) (lf 963877533110681628) (lf 91262686642212) (lf 7674566190327676371080)) (node (lf 66524816023607) (lf 14630469656) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 138552827412566) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 114355585286192) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 13087752250) (lf 936839987327369254) (lf 51131384569877)) (node (lf 1614019) (lf 138548935098396) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 9150593986731289870426) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 990900782491205702) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3342681) (lf 828737101985349640) (lf 872488965)) (node (lf 100617059360903) (lf 1080987066810892384) (lf 936856480001851452) (lf 100617059360903)) (node (lf 53331750412305) (lf 102266258800686) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 1004393986301149204) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797112474236461066) (lf 954852740864573456) (lf 7748515293456293724172) (lf 9887797112474236461066)) (node (lf 62126769446953) (lf 8855419019271705673744) (lf 62126769446953) (lf 62126769446953)) (node (lf 117112082825364) (lf 117660629778496) (lf 117112082825364) (lf 117112082825364)) (node (lf 8658034793) (lf 1004400584578973734) (lf 8658034793) (lf 8658034793))) (node (node (lf 14161207443) (lf 105564055535656) (lf 111055640854564) (lf 14161207443)) (node (lf 33539064422427) (lf 1117005965339246616) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718556749) (lf 1117005965339246668) (lf 68725718556749) (lf 68725718556749)) (node (lf 8657969249) (lf 1004413779524010034) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489084564) (lf 963875884313002048) (lf 990885382684377130) (lf 990879889489084564)) (node (lf 47834057990151) (lf 9150566931048665137180) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852597349) (lf 122604673597448) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 122609103437898) (lf 3457327) (lf 3457327)))) (node (node (node (lf 882786900221427845) (lf 3539297) (lf 74774575808520) (lf 882786900221427845)) (node (lf 57728185999399) (lf 1080943082922508304) (lf 7453376426261984362564) (lf 57728185999399)) (node (lf 131955422773392) (lf 138550143057966) (lf 131955422773392) (lf 131955422773392)) (node (lf 13577380161132323012656) (lf 945837291984273428) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 5301985295) (lf 107214866432024) (lf 828743699055116308) (lf 5301985295)) (node (lf 16308986035) (lf 327704) (lf 16308986035) (lf 16308986035)) (node (lf 8120885333) (lf 8265105220901695832128) (lf 8120885333) (lf 8120885333)) (node (lf 16980599019) (lf 1044940128051331110) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295408773) (lf 878307492130979886) (lf 114354578489380) (lf 14295408773)) (node (lf 68723570860061) (lf 954848888546983964) (lf 68723570860061) (lf 68723570860061)) (node (lf 1008927827197329564) (lf 1135030259721961548) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3219847) (lf 107758515421244) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 15033720928) (lf 101162854842416) (lf 1269911)) (node (lf 50033081294923) (lf 1008906378532012072) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577798375) (lf 936823495659749384) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 1044956066809110620) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3277173) (lf 7674512144379207122956) (lf 1122313)) (node (lf 10994736881380117200906) (lf 105562780467216) (lf 1044950570056351826) (lf 10994736881380117200906)) (node (lf 8929206034056162730178) (lf 116560447045686) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 105015306240036) (lf 16846315731) (lf 16846315731))) (node (node (lf 44533509398541) (lf 136350381572120) (lf 81371645575188) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 1116992771199516696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 117661569302606) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249050845) (lf 93466273767466) (lf 17249050845) (lf 17249050845))) (node (node (lf 84626873552489231146975240) (lf 100066497495094) (lf 91263492030502) (lf 84626873552489231146975240)) (node (lf 35738222010417) (lf 9297996768450533867548) (lf 35738222010417) (lf 35738222010417)) (node (lf 6510321697) (lf 9150666037728258162766) (lf 6510321697) (lf 6510321697)) (node (lf 3457297) (lf 945863680263340100) (lf 3457297) (lf 3457297))) (node (node (lf 4362346521) (lf 131952334995532) (lf 936857579513495600) (lf 4362346521)) (node (lf 51132458688581) (lf 1116998268757737512) (lf 51132458688581) (lf 51132458688581)) (node (lf 13282196226605860028456) (lf 860278797688422412) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162439) (lf 6124985639985762959368) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 1044909887320260616) (lf 1597573)) (node (lf 1315106069458231330) (lf 1008923975214694486) (lf 7305793459875714990136) (lf 1315106069458231330)) (node (lf 131405532717255) (lf 1080980466318344232) (lf 131405532717255) (lf 131405532717255)) (node (lf 15772246187) (lf 1004418175020449804) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 89619861667856) (lf 7453313345080875483148) (lf 11476770955)) (node (lf 855780147877691534) (lf 8265069165716397735952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433429) (lf 1116994970222952506) (lf 7852433429) (lf 7852433429)) (node (lf 16577880279) (lf 122609640030244) (lf 16577880279) (lf 16577880279))) (node (node (lf 936836693155217544) (lf 1008913529384468508) (lf 909818389160312868) (lf 936836693155217544)) (node (lf 35737953443865) (lf 16912449560) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398294605) (lf 138553095848026) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023615) (lf 120959097602096) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 927848738104918074) (lf 8560199068592405823526) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 1080949679992700956) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 12818571300) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 108864469893190) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 936823494652854280) (lf 1409392645)) (node (lf 1035927981531652258) (lf 1135030262339436640) (lf 107759924707388) (lf 1035927981531652258)) (node (lf 62127843418129) (lf 7822284274044454305838) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 122605479002132) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940491) (lf 1008895936393117712) (lf 7674737324360576057356) (lf 9731940491)) (node (lf 11216124835161333678120) (lf 783712100156669976) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5839151175) (lf 136352327729216) (lf 5839151175) (lf 5839151175)) (node (lf 140754200477928) (lf 882810541465698342) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1220629) (lf 13086851112) (lf 7785021476) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1117010363385823256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105181121531399715726983196) (lf 1008922871206674508) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249050865) (lf 1004423675128807474) (lf 17249050865) (lf 17249050865))) (node (node (lf 270363) (lf 1080971125838446656) (lf 97860561813552) (lf 270363)) (node (lf 12027736546106338197510) (lf 9298239962830412316700) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852564517) (lf 105012487651336) (lf 7852564517) (lf 7852564517)) (node (lf 3195187) (lf 1004423677142073424) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 882780301540491272) (lf 2617368583)) (node (lf 57727649128485) (lf 864770297587630096) (lf 7748569367438147846212) (lf 57727649128485)) (node (lf 1728595) (lf 7822347324439237607470) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 1044916484390510612) (lf 16175194321) (lf 16175194321))) (node (node (lf 13892722831) (lf 1597464) (lf 936830091722620948) (lf 13892722831)) (node (lf 12349489300) (lf 131948911853592) (lf 12349489300) (lf 12349489300)) (node (lf 8120885273) (lf 9150666030031676768320) (lf 8120885273) (lf 8120885273)) (node (lf 16846315707) (lf 105014769352746) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 927848737299611694) (lf 936856480001851428) (lf 5838675991)) (node (lf 1423205656064114716) (lf 1134992876326158364) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1826911) (lf 7896161339924160348238) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 127556167467068) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 16644595832) (lf 114354578489392) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 864793387331960872) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911015) (lf 1004423672310235144) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 122610311397468) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061023700435124228) (lf 3449251) (lf 76969035464716) (lf 9740061023700435124228)) (node (lf 12550758539) (lf 9150449830861283524624) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 138550679928886) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159701) (lf 12818284580) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 82209907429028706310520840) (lf 89620666974236) (lf 8560172037099036901396) (lf 82209907429028706310520840)) (node (lf 101717107957911) (lf 1116994970222805016) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 136353267253326) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 12818284592) (lf 1056863) (lf 1056863))) (node (node (lf 6107389979) (lf 954870335600754742) (lf 936839987327270950) (lf 6107389979)) (node (lf 96718788228421268288176160) (lf 8265006121918684200988) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1153045214564942032) (lf 8855401042256591503444) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277077) (lf 1004423676336767044) (lf 3277077) (lf 3277077))) (node (node (lf 6510092321) (lf 138551552344140) (lf 1044946171204288560) (lf 6510092321)) (node (lf 44535388872717) (lf 14227767336) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465828) (lf 105012756086796) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293511) (lf 7231790284410349322248) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 8559955857719852957704) (lf 90117)) (node (lf 15100813457) (lf 1080977173353726030) (lf 114356994572336) (lf 15100813457)) (node (lf 44535523139655) (lf 16643981352) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925227) (lf 76972189777932) (lf 1925227) (lf 1925227))) (node (node (lf 79174032212100) (lf 3416479) (lf 8560036924712169029644) (lf 79174032212100)) (node (lf 1433647) (lf 119856431841296) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 8265006138411358617658) (lf 5704933397) (lf 5704933397)) (node (lf 13724918087124272316500) (lf 108864469516324) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 114908697059469) (lf 864780749122306076) (lf 8117504222524730900500) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 1080969471201902616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 131955623329876) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 108864469516336) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 1080971125167358006) (lf 7231952430489609371686) (lf 12550627475)) (node (lf 140750441922720) (lf 113260167282716) (lf 140750441922720) (lf 140750441922720)) (node (lf 843877) (lf 9298167936022699835476) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 107759924928580) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3277139) (lf 7231871349203642138632) (lf 1204363)) (node (lf 30239724216359) (lf 1135024766928781398) (lf 891813889074315320) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 1080987063388209192) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072805) (lf 1044957718492545036) (lf 2072805) (lf 2072805))) (node (node (lf 13624369291) (lf 878304191582781456) (lf 909804095509331980) (lf 13624369291)) (node (lf 35737416622121) (lf 8265096187314162008080) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785989) (lf 9150593969139103825978) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 127550328922148) (lf 2039929) (lf 2039929))) (node (node (lf 5570224147) (lf 1135014318951071772) (lf 93462515236900) (lf 5570224147)) (node (lf 12953526455) (lf 131948912148504) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605853) (lf 138554572243056) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 12818743344) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230797) (lf 1080971125435793466) (lf 93462515286058) (lf 121506572230797)) (node (lf 97926681115943859833552900) (lf 8043708243428550230044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 630578720997998600) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 1004417079669555274) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 7674674271766769500168) (lf 4630814725)) (node (lf 31338833174565) (lf 1135039060579942512) (lf 990902974870536252) (lf 31338833174565)) (node (lf 12396716473473078755344) (lf 11677564974) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16040714415) (lf 891817739512496148) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537246853) (lf 1134996725959720976) (lf 8117504218126684389388) (lf 10537246853)) (node (lf 11289920815357227327522) (lf 1008892084880637976) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 135804116066455) (lf 1116998268757835840) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754200363192) (lf 909832139229970470) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10182981046451145187332) (lf 123156241842216) (lf 891813885987192868) (lf 10182981046451145187332)) (node (lf 855786745484361882) (lf 1135043453861691416) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 121510733455517) (lf 1117010363385823308) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018049) (lf 882806688410271800) (lf 17249018049) (lf 17249018049))) (node (node (lf 188431) (lf 1597516) (lf 882806686598234160) (lf 188431)) (node (lf 127008023044231) (lf 954858784151683112) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 882780300131205128) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 990907379560972370) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 8560226073697495678984) (lf 13355786375)) (node (lf 57728186064937) (lf 1008885487810969616) (lf 945863681672626244) (lf 57728186064937)) (node (lf 102158438002440724053245970) (lf 105565330604086) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 105014500835364) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 117658683621400) (lf 828743699323617300) (lf 13892968591)) (node (lf 1499191) (lf 95662612267032) (lf 1499191) (lf 1499191)) (node (lf 1549304248956272724) (lf 14362001484) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2072701) (lf 891817740988891178) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 1116999921649516590) (lf 990906273405468708) (lf 14429642887)) (node (lf 516151) (lf 9297942725255005323292) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 9150548944137946316878) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 909834889686761540) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 116559171977292) (lf 909834881834975280) (lf 8191210140627507527822)) (node (lf 981897982089117834) (lf 1116994970222805032) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1908841) (lf 74774576095240) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 630578717038575624) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3408207) (lf 74770012209160) (lf 155655)) (node (lf 319523) (lf 963886881576763476) (lf 120954064437296) (lf 319523)) (node (lf 100949364644900102929465358) (lf 119852807847976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056427) (lf 891817738975625228) (lf 2056427) (lf 2056427))) (node (node (lf 1138699) (lf 3383707) (lf 891789696731316236) (lf 1138699)) (node (lf 61026049810471) (lf 138548129792016) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 113262180548666) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 111057050353700) (lf 8121147479) (lf 8121147479))) (node (node (lf 114909770817677) (lf 107212853313564) (lf 945837293393559572) (lf 114909770817677)) (node (lf 1515577) (lf 13825064984) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 123159664394326) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 111057050353712) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 864793393975787578) (lf 882796790993616934) (lf 1286173)) (node (lf 581699) (lf 123155772080156) (lf 581699) (lf 581699)) (node (lf 942183) (lf 9298167937122211463254) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 1004417079401119814) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3211609) (lf 747672312719130632) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 1117012567442522202) (lf 936849885348102200) (lf 88859811120685952419553314)) (node (lf 62127843434573) (lf 1135043453861691432) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 81370236092436) (lf 7584211023) (lf 7584211023))) (node (node (lf 42333143965709) (lf 107212048007184) (lf 76973599064076) (lf 42333143965709)) (node (lf 62126769446959) (lf 9150548910053085855760) (lf 62126769446959) (lf 62126769446959)) (node (lf 120960574963908) (lf 12885524544) (lf 120960574963908) (lf 120960574963908)) (node (lf 8121131113) (lf 860280998456541222) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013707411) (lf 107214597963816) (lf 4026925092) (lf 12013707411)) (node (lf 136352328261814) (lf 981897974504865816) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725987057741) (lf 981897974504865868) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034801) (lf 882803389875388466) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 13087801408) (lf 801734196187250730) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 9298113862040845713436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990819) (lf 1004384089891045384) (lf 1990819) (lf 1990819)) (node (lf 3260715) (lf 1044946171204460618) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 882780298319200264) (lf 10000375941)) (node (lf 26940786663433) (lf 864770297587499024) (lf 1044949469739221052) (lf 26940786663433)) (node (lf 132506252353681) (lf 123156980039726) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577380161132323209296) (lf 936830092729516052) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301739535) (lf 107214061027352) (lf 81367887282196) (lf 5301739535)) (node (lf 12282388627) (lf 100059182333976) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553853078) (lf 8043735284817523802176) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 1004418176765280294) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 136352529055784) (lf 101162854842404) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 10469310492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218653) (lf 1135026961187029068) (lf 139103322218653) (lf 139103322218653)) (node (lf 9482761497348356702400) (lf 1044936275599810616) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1319055) (lf 14362894422) (lf 945857082320945200) (lf 1319055)) (node (lf 1035945575395639430) (lf 864791188308672552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 909832137216704520) (lf 7986798663) (lf 7986798663)) (node (lf 3359035) (lf 115461539659858) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 666609713886167052) (lf 13355901063)) (node (lf 10994520702000933650442) (lf 9150368766067990708240) (lf 8117504252211544850506) (lf 10994520702000933650442)) (node (lf 118211795902611) (lf 9150449851752004452406) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 12818186276) (lf 7718199347) (lf 7718199347))) (node (node (lf 44533509398543) (lf 123158389325848) (lf 936830091722719252) (lf 44533509398543)) (node (lf 65424633258023) (lf 864791188308672536) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 16643981388) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020088513050675216444) (lf 1004423674591936554) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1677893641) (lf 864791194952532022) (lf 765703199339659302) (lf 1677893641)) (node (lf 1564855) (lf 8264979100320919928860) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 9298140911126400680014) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 936856481008582724) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 119859854393420) (lf 1044942872669356080) (lf 4362346525)) (node (lf 44535388921925) (lf 954868679756480552) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282160193960349040680) (lf 105012755988492) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260741) (lf 7231754255613330292744) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 891787497707962376) (lf 1138821)) (node (lf 1400995) (lf 1117009268907638868) (lf 882806686598266936) (lf 1400995)) (node (lf 114912858300559) (lf 138546787221544) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 1004417075508805644) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 107212047581200) (lf 1044912086343614476) (lf 5033517067)) (node (lf 96218744414351) (lf 1116971880478769168) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820693) (lf 131953878499386) (lf 6241820693) (lf 6241820693)) (node (lf 16712130791) (lf 122609505796132) (lf 16712130791) (lf 16712130791))) (node (node (lf 936828446616682632) (lf 981874339434151964) (lf 828753594659684388) (lf 936828446616682632)) (node (lf 31339772715033) (lf 15033171992) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555817037) (lf 123159932829786) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056383) (lf 115461539381296) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 102265520750650) (lf 990883183661121574) (lf 51131384569869)) (node (lf 1630403) (lf 954848888547278876) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 9298276025712291807322) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 1004423676470984774) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 74770817613832) (lf 1409359877)) (node (lf 127005875364007) (lf 1080987068958376032) (lf 945863679390810172) (lf 127005875364007)) (node (lf 62127843434513) (lf 7822257252446690033710) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 1004396185324437524) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797112474035109892) (lf 954870333050617872) (lf 8117450174931155845132) (lf 9887797112474035109892)) (node (lf 62125695639569) (lf 8855446040869469945872) (lf 62125695639569) (lf 62125695639569)) (node (lf 990909030104334484) (lf 119859653066816) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121032761) (lf 860288695038050342) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013756563) (lf 107215269134376) (lf 114354578391076) (lf 12013756563)) (node (lf 67624059232299) (lf 1117009263874179096) (lf 67624059232299) (lf 67624059232299)) (node (lf 51132995575837) (lf 1135020364117164108) (lf 51132995575837) (lf 51132995575837)) (node (lf 8657969217) (lf 936846585403932722) (lf 8657969217) (lf 8657969217))) (node (node (lf 990879889489084556) (lf 981890282822516800) (lf 93466273480746) (lf 990879889489084556)) (node (lf 56630687883271) (lf 9298140883638609985564) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047258181) (lf 860278797419986952) (lf 7047258181) (lf 7047258181)) (node (lf 3244337) (lf 945870277333106768) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3162467) (lf 7674728314962298044424) (lf 1105927)) (node (lf 57727112241161) (lf 1116971880478343184) (lf 7674755369545411149892) (lf 57727112241161)) (node (lf 1080987069898670224) (lf 1008901980485681198) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279995991730552880) (lf 1004418175557320724) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9731956875) (lf 105564055535640) (lf 81367887380500) (lf 9731956875)) (node (lf 16308920467) (lf 5100601368) (lf 16308920467) (lf 16308920467)) (node (lf 5839167513) (lf 8855446067257749012544) (lf 5839167513) (lf 5839167513)) (node (lf 16980599003) (lf 105014501474342) (lf 16980599003) (lf 16980599003))) (node (node (lf 954848892909928580) (lf 11678277678) (lf 127550328635428) (lf 954848892909928580)) (node (lf 68723839311901) (lf 1008892084880736284) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520860) (lf 1117024657037197388) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3260675) (lf 108864469516348) (lf 3260675) (lf 3260675))) (node (node (lf 1269903) (lf 15033983072) (lf 107756703416368) (lf 1269903)) (node (lf 58829979639883) (lf 1080963973643681832) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257863) (lf 945830694914506760) (lf 15638257863) (lf 15638257863)) (node (lf 3277117) (lf 1044957723861254236) (lf 3277117) (lf 3277117)))) (node (node (node (lf 22541666230281) (lf 3309941) (lf 7748299120674179547148) (lf 22541666230281)) (node (lf 12550791339) (lf 864770298393133072) (lf 1044956067614490716) (lf 12550791339)) (node (lf 8043744303020015894674) (lf 117659958689846) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 122607492284452) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398537) (lf 136352529055768) (lf 7674728321559367811092) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 1135007169977434136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 119860592590926) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468946140) (lf 105015306240048) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1269787) (lf 107214598144054) (lf 882796790993518630) (lf 1269787)) (node (lf 70922862567473) (lf 105563585773596) (lf 70922862567473) (lf 70922862567473)) (node (lf 106390194929471084095471648) (lf 9298239990318203011150) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490065) (lf 1004418178778546244) (lf 3490065) (lf 3490065))) (node (node (lf 6509830169) (lf 131954482479180) (lf 990900775847247920) (lf 6509830169)) (node (lf 42336231399437) (lf 1135012667535654952) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 747674510333100044) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211591) (lf 666607514862911496) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 74774575611912) (lf 1138823)) (node (lf 10773348921001831055364) (lf 1008923977362178134) (lf 7453367412465659838520) (lf 10773348921001831055364)) (node (lf 113813078204559) (lf 1117009263874179112) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974507) (lf 990868890211549196) (lf 1974507) (lf 1974507))) (node (node (lf 13624254603) (lf 878297594512916496) (lf 7674674273965792755724) (lf 13624254603)) (node (lf 1071961176664260774) (lf 8855364976076177129488) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045637) (lf 7896134307331279798330) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 120959097602084) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 1080953531236483100) (lf 936839987327189028) (lf 1204243)) (node (lf 66524816023593) (lf 113254932774936) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605909) (lf 131956428636256) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 120952655151152) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663780156267462668) (lf 981891933633462330) (lf 8560226090190170095654) (lf 85837127663780156267462668)) (node (lf 11953940565911115702338) (lf 1116978477548535836) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925351) (lf 122608700391487) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 108859436556358) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 990866690986606600) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1135030264486920288) (lf 909835981346619452) (lf 1035923583015338118)) (node (lf 62128917192721) (lf 8043645202929371578414) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943823) (lf 1004400583371014164) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246859) (lf 1008913528579162128) (lf 7674755338759085572108) (lf 10537246859)) (node (lf 11216124826914795094032) (lf 837755296490422296) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7986667591) (lf 138551351017536) (lf 7986667591) (lf 7986667591)) (node (lf 1153058410315186360) (lf 882796792805621798) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 46731190542357) (lf 113262784528424) (lf 97860561813540) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 1008926169741606936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890978005) (lf 1117009263874179148) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249050849) (lf 1044957721042681906) (lf 17249050849) (lf 17249050849))) (node (node (lf 270351) (lf 1116998271643877440) (lf 882803388063301680) (lf 270351)) (node (lf 12027736550504384708614) (lf 9298275991627431346204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 74773166424072) (lf 6778560549) (lf 6778560549)) (node (lf 3227955) (lf 1044949469739343952) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 891787500795248648) (lf 4765048839)) (node (lf 31338833158153) (lf 9664004112) (lf 8117504248913009967172) (lf 31338833158153)) (node (lf 50033618231379) (lf 8855392014166615818286) (lf 50033618231379) (lf 50033618231379)) (node (lf 17248952553) (lf 1044957719029415956) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222795) (lf 10939367448) (lf 945837291111579668) (lf 11745222795)) (node (lf 1507506) (lf 136347495235608) (lf 1507506) (lf 1507506)) (node (lf 8120967253) (lf 9298239982621621616704) (lf 8120967253) (lf 8120967253)) (node (lf 16846250203) (lf 93464864096298) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 963877534318641198) (lf 1044942872669356068) (lf 5838921751)) (node (lf 1423205656265465884) (lf 6862972507520915324956) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 794719) (lf 8043735292514105196622) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 7785406524) (lf 3326211) (lf 3326211))) (node (node (lf 1564823) (lf 16912769148) (lf 120952453562416) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 12482723880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 1044940126038065160) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 127556167565416) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 76969840771084) (lf 9740061028098481635332)) (node (lf 102816082649227) (lf 9664299024) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 9150539923744552026166) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 6375833636) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072140) (lf 107212853018652) (lf 882786898610257940) (lf 82209907429036952849072140)) (node (lf 135802102669491) (lf 1135009369000722456) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 138552290541646) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 6375833648) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 981884785264377910) (lf 990883183661023270) (lf 10537361555)) (node (lf 96718788228421268019740704) (lf 8855301932278463594524) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1013431976714698912) (lf 9150548947436481200212) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293461) (lf 1044942878508122180) (lf 3293461) (lf 3293461))) (node (node (lf 10805813393) (lf 963883583041880142) (lf 111058459639856) (lf 10805813393)) (node (lf 51132727140365) (lf 14362001448) (lf 51132727140365) (lf 51132727140365)) (node (lf 131957033582820) (lf 76972189679628) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342663) (lf 7305577260705321746440) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 666607519426314248) (lf 155653)) (node (lf 15101075617) (lf 1117005970372755534) (lf 990907372917112880) (lf 15101075617)) (node (lf 61028197556295) (lf 16912449576) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255266859) (lf 882810539720867852) (lf 8255266859) (lf 8255266859))) (node (node (lf 9195012228) (lf 3506557) (lf 828739301008605196) (lf 9195012228)) (node (lf 26941189349415) (lf 123154966773776) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995625029) (lf 8855301948771138011194) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936101522781798484) (lf 108858027065380) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 114908697059465) (lf 10940022812) (lf 936830094138802196) (lf 114908697059465)) (node (lf 9076653869361651925142) (lf 1116998268757737496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 136353669906516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 108858027065392) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 1116999922186387510) (lf 7453313359374526644262) (lf 12550627467)) (node (lf 1153027620231119008) (lf 116558702215196) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876645) (lf 8265123247394833252438) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 122608700784708) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3293523) (lf 7453232278088559411208) (lf 1335435)) (node (lf 30239724199943) (lf 1008926176385433690) (lf 8117477220718175928376) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 1117015860944044072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554573144292) (lf 105012756643852) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 13624500363) (lf 864780748316999696) (lf 936825693676208140) (lf 13624500363)) (node (lf 26941189333009) (lf 8855391997673941401616) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510330785941) (lf 9298167921729048674362) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440393833) (lf 12818743332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570453523) (lf 95668450738216) (lf 936842186350477348) (lf 5570453523)) (node (lf 16711622839) (lf 136347495530520) (lf 16711622839) (lf 16711622839)) (node (lf 53332555767885) (lf 138555109113976) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658067569) (lf 7785406512) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 1116999922454822970) (lf 936842186350526506) (lf 88521223348365)) (node (lf 125358554259650) (lf 8043735265026314502172) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925315) (lf 666607515869544456) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 1004418179181199434) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 8117396129536604045320) (lf 9463472261)) (node (lf 22542605918217) (lf 1135043458626453624) (lf 1044946171204288572) (lf 22542605918217)) (node (lf 132506252353743) (lf 116559910174766) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855513644349823500462) (lf 1004411578487455764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 1135014318145765392) (lf 936825696092291084) (lf 702640716170477700)) (node (lf 11289920813158002606098) (lf 1116978477548142616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108007568553951430) (lf 1135012667535753280) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 1004413778718703654) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 123158389325864) (lf 909828284765110308) (lf 10537312403)) (node (lf 1126004372998078634) (lf 783712100156768284) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103053766813) (lf 1135024762163740748) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952545) (lf 1004411580903374904) (lf 17248952545) (lf 17248952545))) (node (node (lf 86441664369572614215221262) (lf 13826023502) (lf 891813885987192880) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 1008901980485435432) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 1004410478170505224) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 1004423677276291154) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 945830696323792904) (lf 11208351879)) (node (lf 57727649128457) (lf 1116971880478474256) (lf 8560280149878373056580) (lf 57727649128457)) (node (lf 102158438020455122562727954) (lf 864791189114060854) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 122606686879780) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 117660831105048) (lf 828743703081713684) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 1080959575597105176) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054145634328) (lf 14630469708) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68727329235005) (lf 1004411579963850794) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 1135014320159031342) (lf 1044949469739221028) (lf 14429905047)) (node (lf 516143) (lf 7084369465202851627036) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 9298122896727891165262) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 909834883244310596) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 116561319460940) (lf 936856480001851440) (lf 1318945)) (node (lf 1053955576127045770) (lf 1135009369000722472) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642281) (lf 122604674252808) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 630578717843881992) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 828737101985251336) (lf 155659)) (node (lf 352291) (lf 1008922877850550356) (lf 127551134302256) (lf 352291)) (node (lf 100949364644900102929432590) (lf 123151745384488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925323) (lf 1004411577950584844) (lf 1925323) (lf 1925323))) (node (node (lf 2885787659) (lf 3408255) (lf 909804095509233676) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 927820693310636048) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135158293) (lf 116560715481146) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 122609103093796) (lf 8121147447) (lf 8121147447))) (node (node (lf 114909770817673) (lf 927848736091652124) (lf 990873289667346452) (lf 114909770817673)) (node (lf 35737953558569) (lf 14227767320) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 131955757547606) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 122609103093808) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 878307492936286266) (lf 891803990382575654) (lf 33537050976269)) (node (lf 614467) (lf 131951865233436) (lf 614467) (lf 614467)) (node (lf 942187) (lf 9150666042126304673878) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 945864786217418822) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 765686706665242632) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1135026963804553306) (lf 891820483057057852) (lf 88859811084653856798556166)) (node (lf 44535523155985) (lf 7084369475098456277038) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 122605478903828) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887580933094851559428) (lf 927831143100301328) (lf 7453367388276404027404) (lf 9887580933094851559428)) (node (lf 62125695688721) (lf 9298122862643030704144) (lf 62125695688721) (lf 62125695688721)) (node (lf 990909030104334484) (lf 113262583201856) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306077753) (lf 105014500917286) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 102265520603176) (lf 107756703318052) (lf 14161191059)) (node (lf 1531963) (lf 1008919572671741976) (lf 1531963) (lf 1531963)) (node (lf 53332555702301) (lf 1008919572671742028) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034785) (lf 891817741525762098) (lf 8658034785) (lf 8658034785))) (node (node (lf 720662262378037388) (lf 105564055633984) (lf 882798990016872490) (lf 720662262378037388)) (node (lf 1026937276495052932) (lf 8265105201110486532124) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 105012487553032) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 1044957722653294666) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 936823494652952584) (lf 13221601413)) (node (lf 57727649128487) (lf 9663873040) (lf 115456506216508) (lf 57727649128487)) (node (lf 131956429430990) (lf 131953073193006) (lf 131956429430990) (lf 131956429430990)) (node (lf 13577380161132323209264) (lf 1004417076045676564) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 5301723147) (lf 107214597963800) (lf 81371645378580) (lf 5301723147)) (node (lf 16308953267) (lf 102258474024984) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 8855392024062220468288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 990896932522786854) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670533) (lf 138549404860456) (lf 107756703416356) (lf 117108525670533)) (node (lf 35738222026781) (lf 85767007567900) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053717661) (lf 1080987063388209228) (lf 139103053717661) (lf 139103053717661)) (node (lf 3162371) (lf 105015709433912) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 14631067738) (lf 990893079265738800) (lf 1564833)) (node (lf 8486466157489704943750) (lf 12214255656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 909801897895477256) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 115456506323026) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 666609714691473420) (lf 13356032135)) (node (lf 10994736881380318601250) (lf 9150404794865009737744) (lf 1044949470544724048) (lf 10994736881380318601250)) (node (lf 133605361361107) (lf 9298023804341949300790) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 6375735332) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175837705) (lf 131952334995480) (lf 990873288056471572) (lf 26939175837705)) (node (lf 65424633258007) (lf 12214255640) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626206978123) (lf 16912449612) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025498824769596) (lf 1044940128319766570) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 3825410069) (lf 878307492667850806) (lf 801731996492890150) (lf 3825410069)) (node (lf 1564847) (lf 8855274910680699322396) (lf 1564847) (lf 1564847)) (node (lf 6510321745) (lf 8855446074954330406990) (lf 6510321745) (lf 6510321745)) (node (lf 3375377) (lf 1004417079266902084) (lf 3375377) (lf 3375377))) (node (node (lf 6509830173) (lf 123156241842252) (lf 107759924707376) (lf 6509830173)) (node (lf 51132727140427) (lf 1008911876090232872) (lf 51132727140427) (lf 51132727140427)) (node (lf 13282196222757368004648) (lf 76972189581324) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293509) (lf 8117197971152999383048) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 909801896485879816) (lf 1204357)) (node (lf 1466531) (lf 1135023667417153620) (lf 891813885987225656) (lf 1466531)) (node (lf 131405666967751) (lf 981897974504865832) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250187) (lf 945860934504169484) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 734172510832263184) (lf 76973598965772) (lf 9597722763)) (node (lf 131403384971431) (lf 7896134284241535614992) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433477) (lf 136351925076026) (lf 7852433477) (lf 7852433477)) (node (lf 16712130775) (lf 115461539381284) (lf 16712130775) (lf 16712130775))) (node (node (lf 936836693155233932) (lf 981891931620196380) (lf 91263491948580) (lf 936836693155233932)) (node (lf 66524279136297) (lf 16107044888) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057755) (lf 131956025983066) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 115455096930352) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 107214866579514) (lf 8560172046994641551398) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 981870486714155036) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9150666047623862812768) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 1044943978019749958) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 882780298319101960) (lf 2483101701)) (node (lf 127005875298439) (lf 1117015863829921888) (lf 990899676335603772) (lf 127005875298439)) (node (lf 62128917192781) (lf 105564793733166) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 105013292957716) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797112474236461060) (lf 963877532305375248) (lf 882782500563746828) (lf 9887797112474236461060)) (node (lf 62126769446929) (lf 9150666003643397701648) (lf 62126769446929) (lf 62126769446929)) (node (lf 120960574849172) (lf 123158187999296) (lf 120960574849172) (lf 120960574849172)) (node (lf 136905775456441) (lf 1004403883113906214) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 1597480) (lf 120952453464100) (lf 14161240211)) (node (lf 32439015923739) (lf 981902372551442456) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556701) (lf 963886874261880908) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657838145) (lf 1004417078058942514) (lf 8657838145) (lf 8657838145))) (node (node (lf 990878240020267148) (lf 1008911880586788928) (lf 7674728333653995716650) (lf 990878240020267148)) (node (lf 12027736550504854511682) (lf 9150593952646429409308) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047258149) (lf 1004393985495842824) (lf 7047258149) (lf 7047258149)) (node (lf 3326257) (lf 1004418179583852624) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 7748515291257270468616) (lf 2617319431)) (node (lf 31339370061861) (lf 85771570872336) (lf 7748542345840383574084) (lf 31339370061861)) (node (lf 1080987069898670224) (lf 1080959575597350958) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13577380161131920359472) (lf 990873288258060308) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 9731956871) (lf 107215269134360) (lf 882786895388868628) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 116553870016536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967255) (lf 9150593972437638709312) (lf 8120967255) (lf 8120967255)) (node (lf 16980598971) (lf 91267250511910) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 13087653934) (lf 7785119780) (lf 1237015)) (node (lf 1423172670715281436) (lf 1080949679992406044) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1135028616763703452) (lf 1135039055815114828) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3285391) (lf 114355585286204) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 16107462768) (lf 108856349261872) (lf 1564827)) (node (lf 99739700883462732043010058) (lf 1116992771199516712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257831) (lf 1004418174752014344) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 120959097798748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79790579942186610048679940) (lf 3342709) (lf 666609718449569804) (lf 79790579942186610048679940)) (node (lf 11745452171) (lf 7822284257551779889168) (lf 11745452171) (lf 11745452171)) (node (lf 8929188018558074372242) (lf 123157516910646) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 105015708942372) (lf 16309182643) (lf 16309182643))) (node (node (lf 82208726765350394861289480) (lf 138549404860440) (lf 7748515297854340235284) (lf 82208726765350394861289480)) (node (lf 93696104730988573316399126) (lf 864793387331960856) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 123159127523406) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 122607492284464) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 927841589735833654) (lf 891803990382477350) (lf 3959660571)) (node (lf 96718788228421268288241712) (lf 864776895462899740) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141302345474257) (lf 8043744303011894837332) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522833) (lf 990899682979577924) (lf 3522833) (lf 3522833))) (node (node (lf 4362346513) (lf 136352529055820) (lf 936859778536783920) (lf 4362346513)) (node (lf 51132458688525) (lf 622632) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905372803301) (lf 1004393985764278284) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227975) (lf 6567707497755597504520) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 747672308155727880) (lf 1204359)) (node (lf 10773348921001831055364) (lf 1080981571400237142) (lf 7674728341350577111096) (lf 10773348921001831055364)) (node (lf 8781650092566125297862) (lf 1135023662652096552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2072811) (lf 1004423672578670604) (lf 2072811) (lf 2072811))) (node (node (lf 11476787339) (lf 819744752043212816) (lf 8117396131735627300876) (lf 11476787339)) (node (lf 1071961176664260750) (lf 9150512881256066826256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 8855392020763685584954) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 120952655151140) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 1080971123422527516) (lf 1044926379994693668) (lf 3422724115)) (node (lf 66524816023577) (lf 116553870311448) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398294557) (lf 136354475212896) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 122610311200816) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736230924) (lf 1008908582051905594) (lf 945847188998209574) (lf 85837127663781805736230924)) (node (lf 11953868503918561476612) (lf 1134992876326453276) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990887) (lf 108864469721158) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 122608835002438) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 1044909887320358920) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1117024659922944112) (lf 936857579513495612) (lf 1035927981061849222)) (node (lf 12396716473473078771788) (lf 8265006131814288850990) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16040943791) (lf 882810540257738772) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 1080953530431176720) (lf 7748542315054057996300) (lf 86321394720901)) (node (lf 11216124835161333628944) (lf 864776894657298456) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 5839052823) (lf 981890277923455040) (lf 5839052823) (lf 5839052823)) (node (lf 140754200477880) (lf 1004410480183771174) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10182981046451145187346) (lf 116561319460904) (lf 936846584397053988) (lf 10182981046451145187346)) (node (lf 102816351084699) (lf 1117012562409111576) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 1135023662652096588) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050817) (lf 97864320278578) (lf 17249050817) (lf 17249050817))) (node (node (lf 778273) (lf 1116999922857476160) (lf 936846584397054000) (lf 778273)) (node (lf 98531217821735768159698950) (lf 837765192095219752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908965) (lf 860285394489851912) (lf 1908965) (lf 1908965)) (node (lf 3277107) (lf 1044957723055947856) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 8560199052099731406856) (lf 9597689991)) (node (lf 57728185999397) (lf 79169937801232) (lf 8560226106682844512324) (lf 57728185999397)) (node (lf 50033618214931) (lf 8265105211006091182126) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175145169) (lf 105013293514772) (lf 16175145169) (lf 16175145169))) (node (node (lf 13892706443) (lf 13086851096) (lf 990873288056373268) (lf 13892706443)) (node (lf 12349489300) (lf 138546786926616) (lf 12349489300) (lf 12349489300)) (node (lf 6510256153) (lf 9298276011418640646208) (lf 6510256153) (lf 6510256153)) (node (lf 16846250171) (lf 1004400584847409194) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 981891932828155950) (lf 936859778536783908) (lf 12282159251)) (node (lf 1564735) (lf 7084333436405832597532) (lf 1564735) (lf 1564735)) (node (lf 778331) (lf 9150539936938691559502) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 891820491177246788) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 16913031292) (lf 127550328635440) (lf 1826967)) (node (lf 129207314800843) (lf 927843783054671912) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 1044909887320743944) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 127551134302303) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740061028098951421956) (lf 3219847) (lf 909804095509135372) (lf 9740061028098951421956)) (node (lf 8633913991695749628042) (lf 113259361976336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241820755) (lf 105565599039546) (lf 6241820755) (lf 6241820755)) (node (lf 112434676557187077582389332) (lf 107764957872164) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82209907429036952849072136) (lf 819744752848519196) (lf 891794097865015316) (lf 82209907429036952849072136)) (node (lf 101717107859607) (lf 12885426200) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 117661971955796) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 107764957872176) (lf 1007711) (lf 1007711))) (node (node (lf 10537361547) (lf 1008906383028650038) (lf 1044926379994775590) (lf 10537361547)) (node (lf 106115624272032) (lf 9150449837458353291292) (lf 106115624272032) (lf 106115624272032)) (node (lf 1153045214564941984) (lf 8265123246295321624660) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326229) (lf 1044942872669577284) (lf 3326229) (lf 3326229))) (node (node (lf 12953329821) (lf 1008919577168183374) (lf 945870276460675120) (lf 12953329821)) (node (lf 51132458639373) (lf 14630469672) (lf 51132458639373) (lf 51132458639373)) (node (lf 136355080093924) (lf 860285394758287372) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162443) (lf 7453151213295266594824) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 747672307484622856) (lf 286725)) (node (lf 1008911880453062800) (lf 1135020366734786638) (lf 115456506216496) (lf 1008911880453062800)) (node (lf 43435743043599) (lf 116553870311464) (lf 43435743043599) (lf 43435743043599)) (node (lf 7181262891) (lf 882782499154460684) (lf 7181262891) (lf 7181262891))) (node (node (lf 9664798854) (lf 3539325) (lf 76969840869388) (lf 9664798854)) (node (lf 26941189349391) (lf 131951059927056) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327672045651) (lf 9150449853951027707962) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250566740) (lf 122608834625572) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88520417976457) (lf 13087506460) (lf 8117513229723985657876) (lf 88520417976457)) (node (lf 9076653869361651826838) (lf 1135012667535654936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 138552693194836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 122608834625584) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 1135007172595253302) (lf 7674674288259443916838) (lf 14698373275)) (node (lf 1597507) (lf 117658213859356) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 9150566962934502342742) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 909835989198389318) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3342675) (lf 7674593206973476683784) (lf 1597579)) (node (lf 56628540203047) (lf 1080983768276009050) (lf 909828287583830072) (lf 56628540203047)) (node (lf 1712209) (lf 1135030259721961512) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 76973599350796) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 13087408144) (lf 945832893065166860) (lf 1155085)) (node (lf 62125695688745) (lf 8265105194513416765456) (lf 62125695688745) (lf 62125695688745)) (node (lf 117112149942421) (lf 9298239979323086733370) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147497) (lf 7785406500) (lf 8121147497) (lf 8121147497))) (node (node (lf 10134659219) (lf 107214061027368) (lf 97859890708516) (lf 10134659219)) (node (lf 136902151184567) (lf 138546787221528) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057749) (lf 954876376337989708) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 14966226992) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682645) (lf 1135009371618508858) (lf 990885382684278826) (lf 121506840682645)) (node (lf 116561454579844) (lf 8265096193911231774748) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925283) (lf 860268901815189512) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 1004423676739420234) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 8560117987306438590472) (lf 10000343173)) (node (lf 57727112241189) (lf 702640708586242064) (lf 111058459639868) (lf 57727112241189)) (node (lf 123709085573265) (lf 117659421818926) (lf 123709085573265) (lf 123709085573265)) (node (lf 1974385) (lf 909808494965243924) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 107212852920344) (lf 945832895347048460) (lf 1171471)) (node (lf 11289920815357025861650) (lf 1134992876326060056) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 999917328870719638) (lf 7822347334334842257472) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615723) (lf 936853736994242598) (lf 8389615723) (lf 8389615723))) (node (node (lf 117108525670547) (lf 131952334995496) (lf 936849882931986468) (lf 117108525670547)) (node (lf 1126004372998078618) (lf 837755296490520604) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218709) (lf 1008926169741606988) (lf 139103322218709) (lf 139103322218709)) (node (lf 17248952513) (lf 936849883938816056) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319067) (lf 14228676692) (lf 909828284765110320) (lf 1319067)) (node (lf 963883583311200390) (lf 1116988373152940072) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 891817738707189768) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 1044950569250971730) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 1044909888126124040) (lf 13355835527)) (node (lf 57728185999369) (lf 95667175669776) (lf 990899677946413124) (lf 57728185999369)) (node (lf 120410953392339) (lf 7822284278442500816950) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 105014769303588) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 119859854393368) (lf 882786895388966932) (lf 1187857)) (node (lf 65424767508519) (lf 1116988373152940056) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549304248956272664) (lf 15033172044) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 114852675792889672658288700) (lf 936842187357421610) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 963870385950048390) (lf 837769597188259894) (lf 115456506216484) (lf 963870385950048390)) (node (lf 1581247) (lf 102265050841116) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 8855419053356566134862) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 1004413780731969604) (lf 3244301) (lf 3244301))) (node (node (lf 2214830105) (lf 117660831105100) (lf 945863679390810160) (lf 2214830105)) (node (lf 1053962173196812426) (lf 12885426216) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13282196226605860044900) (lf 666609717040283660) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195205) (lf 6789032397843495747592) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 74770817515528) (lf 77978150488493595035746308)) (node (lf 417827) (lf 1080980469741125716) (lf 882803388063383602) (lf 417827)) (node (lf 114912858300615) (lf 131948912148520) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925291) (lf 1004413776973873164) (lf 1925291) (lf 1925291))) (node (node (lf 5033271307) (lf 3506559) (lf 936825693676109836) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 1008885487811264528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6241820741) (lf 119859250413626) (lf 6241820741) (lf 6241820741)) (node (lf 7986667575) (lf 114362027737124) (lf 7986667575) (lf 7986667575))) (node (node (lf 720655664502898824) (lf 954870333855924252) (lf 1044916485195890708) (lf 720655664502898824)) (node (lf 35737953558553) (lf 14362001432) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 136353804124246) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 114362027737136) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 12483584058) (lf 909818389160493094) (lf 51129237020685)) (node (lf 680003) (lf 136349911810076) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 9298239994716249522262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 1004418178912763974) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3293529) (lf 801715503818473480) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 1135026965952036954) (lf 909834881834975292) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 7084387489496965791790) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449960495) (lf 860278798225293332) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887797105876965343236) (lf 927848735286345744) (lf 7674728317161321299980) (lf 9887797105876965343236)) (node (lf 35737416572945) (lf 8265123208911926280208) (lf 35737416572945) (lf 35737416572945)) (node (lf 120960574963860) (lf 116561118134336) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121131065) (lf 860285396503117862) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013723795) (lf 107214866432040) (lf 108856349163556) (lf 12013723795)) (node (lf 33539064487979) (lf 1080977167783411736) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 1080977167783411788) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034753) (lf 1004411580500721714) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117288054694580748428) (lf 927847087293972544) (lf 936842186350624810) (lf 8117288054694580748428)) (node (lf 1630279) (lf 8265123215508996046876) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 74773166325768) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 111058459811914) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 990866690986704904) (lf 13221666949)) (node (lf 31338833174537) (lf 79169937670160) (lf 120954064437308) (lf 31338833174537)) (node (lf 123159329751184) (lf 136351119769646) (lf 123159329751184) (lf 123159329751184)) (node (lf 13577312605488242360368) (lf 945860935041040404) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5301723143) (lf 102265520603160) (lf 747678909788897300) (lf 5301723143)) (node (lf 12550824083) (lf 105557411561496) (lf 12550824083) (lf 12550824083)) (node (lf 6510272597) (lf 9150539929242110165056) (lf 6510272597) (lf 6510272597)) (node (lf 16980599027) (lf 1004423674323501094) (lf 16980599027) (lf 16980599027))) (node (node (lf 14295474325) (lf 864786796906020910) (lf 111055640952868) (lf 14295474325)) (node (lf 68723839311931) (lf 927827290380107804) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520916) (lf 1117015860944044108) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3187075) (lf 107764957872188) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 14631329882) (lf 1044936275599491120) (lf 1826977)) (node (lf 1663051) (lf 954863182198259752) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 1004413776705437704) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 122609640308818) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3195253) (lf 7231790286609372577804) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 102264245534736) (lf 990907374527807570) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 12214435894) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 14965669924) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 131954482479128) (lf 1044916484390223892) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 1008906378532012056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398212635) (lf 116562057658446) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599005) (lf 1044928579018416170) (lf 16980599005) (lf 16980599005))) (node (node (lf 3825410057) (lf 13087719478) (lf 828753594659766310) (lf 3825410057)) (node (lf 1581121) (lf 9150422815860589019164) (lf 1581121) (lf 1581121)) (node (lf 8657838173) (lf 9150593980134220103758) (lf 8657838173) (lf 8657838173)) (node (lf 3408145) (lf 945863686705791044) (lf 3408145) (lf 3408145))) (node (node (lf 2214797329) (lf 123158389325900) (lf 909835981346619440) (lf 2214797329)) (node (lf 44535388921869) (lf 1080969471201902632) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196226605860044840) (lf 122604942032908) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3342661) (lf 666607514057605128) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 936823494652755976) (lf 1335429)) (node (lf 1315073083908046852) (lf 981902379597906006) (lf 1044936275599523896) (lf 1315073083908046852)) (node (lf 114912858267791) (lf 1135020364117164072) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 945832893937762316) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 878287698908119056) (lf 7231952416195958210572) (lf 10403029131)) (node (lf 131403384938639) (lf 8043708236831480463376) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704818709) (lf 138550948364346) (lf 5704818709) (lf 5704818709)) (node (lf 16712130743) (lf 115455096930340) (lf 16712130743) (lf 16712130743))) (node (node (lf 936836693155233928) (lf 1008895937198424092) (lf 882796790993436708) (lf 936836693155233928)) (node (lf 66524279136281) (lf 16643981336) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555816989) (lf 136354072559706) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 122609640030256) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 927843788759089210) (lf 8117477210822571278374) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 1008892084881031196) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 9298276029010826690656) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 1044943972181205062) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 909801896485978120) (lf 4630585349)) (node (lf 819750800901554310) (lf 1117015865977405536) (lf 1044942872669356092) (lf 819750800901554310)) (node (lf 53331750395921) (lf 864786791067549742) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194319) (lf 81370236190740) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 981891930814890000) (lf 7453376395475658784780) (lf 86321394720907)) (node (lf 11215908654132681310224) (lf 85764591550488) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1761367) (lf 131954281152576) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 105014501015590) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161436819) (lf 10939367464) (lf 127550328537124) (lf 14161436819)) (node (lf 67623924949035) (lf 1008923970718318616) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718491165) (lf 981901273039798348) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050873) (lf 1004418177570586674) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489035404) (lf 1080969474624847936) (lf 8117504234619358806058) (lf 990879889489035404)) (node (lf 12027664488512300269574) (lf 9298167905236374257692) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852564549) (lf 860280996443275272) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 990906273606893648) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 8560172030501967134728) (lf 4764803079)) (node (lf 26940786647049) (lf 819734300642836496) (lf 8117477227315245695044) (lf 26940786647049)) (node (lf 131956429430928) (lf 1116988373153185838) (lf 131956429430928) (lf 131956429430928)) (node (lf 16175194345) (lf 1004423673115541524) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 1335320) (lf 909808493555744788) (lf 11745239183)) (node (lf 12416606357) (lf 123151745089560) (lf 12416606357) (lf 12416606357)) (node (lf 6510272537) (lf 9298167925027583557696) (lf 6510272537) (lf 6510272537)) (node (lf 16846315739) (lf 122606687518758) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 107214061273134) (lf 909834881834975268) (lf 3691192343)) (node (lf 1423205656265465914) (lf 1116978477548240924) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1135030266232471708) (lf 1135043453861691468) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3293443) (lf 122610311200828) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 16644333688) (lf 111055640952880) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 1135007169977434152) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 990866691188293640) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 120954064461916) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 747674506507878412) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 7896071233846752313360) (lf 15772016811) (lf 15772016811)) (node (lf 8929206032956583854226) (lf 131953610063926) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1126035163082014898) (lf 101161445556260) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 82209907356971112272592904) (lf 138551552344088) (lf 8117450179329202356244) (lf 82209907356971112272592904)) (node (lf 101717107957927) (lf 12482723864) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 131955220676686) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 105015708942384) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 927848737836482614) (lf 909818389160394790) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 7822284264148849655836) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890896033) (lf 8265105231896812109908) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178773) (lf 990899676537126980) (lf 3178773) (lf 3178773))) (node (node (lf 6509830161) (lf 138549404860492) (lf 990902974870536240) (lf 6509830161)) (node (lf 51132727140421) (lf 13825065000) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117024664621465828) (lf 765688908842614796) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260743) (lf 666607515668217864) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 6789149491433807593480) (lf 1335431)) (node (lf 1315106069256880132) (lf 1117010366271782998) (lf 8117450199120411656248) (lf 1315106069256880132)) (node (lf 8191291231262545068174) (lf 1008926169741606952) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974501) (lf 1044940126306500620) (lf 1974501) (lf 1974501))) (node (node (lf 13624270987) (lf 878301992559493136) (lf 882782497342455820) (lf 13624270987)) (node (lf 1071961176664227982) (lf 9298086833846011674640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045589) (lf 9298113878533520130106) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 122610311200804) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 1116999920441557020) (lf 91267250044964) (lf 5570207763)) (node (lf 66524279021593) (lf 117653516156952) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605901) (lf 138553498501216) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445859000902036996286) (lf 127556167467056) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 1008913531397734458) (lf 1044926380800540710) (lf 86322065875085)) (node (lf 11953940561512599404548) (lf 7822347314543632957468) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892547) (lf 127556167467103) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 936859785985917002) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3293533) (lf 828737102253850632) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1117024662070427760) (lf 936859778536783932) (lf 8486322024707295297670)) (node (lf 12396644407632502292496) (lf 9150449847353957941294) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040911055) (lf 882786897200971796) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940485) (lf 1080971122617221136) (lf 8117477196528920117260) (lf 9731940485)) (node (lf 1466419) (lf 10469212184) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 1008911876090331200) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905708339384) (lf 891817740720455718) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10182981044251920580612) (lf 117660831105064) (lf 101159096746020) (lf 10182981044251920580612)) (node (lf 138001260109995) (lf 1080987063388209176) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890977949) (lf 981902372551442508) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018097) (lf 122607492825138) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 1135012670153392192) (lf 1044932977064558640) (lf 221199)) (node (lf 127008023109831) (lf 864786790262095912) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 860288693024784392) (lf 15638241477) (lf 15638241477)) (node (lf 3309875) (lf 114356994695248) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 909801899304763400) (lf 10134560903)) (node (lf 57727112224777) (lf 954842291477217296) (lf 8117513256112264724548) (lf 57727112224777)) (node (lf 102158438020456222141603906) (lf 8265123225404600696878) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248952529) (lf 81371645861908) (lf 17248952529) (lf 17248952529))) (node (node (lf 11745222791) (lf 113262784528408) (lf 1044916484390125588) (lf 11745222791)) (node (lf 1458324) (lf 864786790262095896) (lf 1458324) (lf 1458324)) (node (lf 8120868889) (lf 13825065036) (lf 8120868889) (lf 8120868889)) (node (lf 16846119099) (lf 882810541734133802) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 1008913530592428078) (lf 1044946171204288548) (lf 14429642899)) (node (lf 532543) (lf 7822203199355556839452) (lf 532543) (lf 532543)) (node (lf 778327) (lf 8265105228598277226574) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 891820484734795844) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 113260637044812) (lf 7785119792) (lf 1564815)) (node (lf 120410416439435) (lf 954865381221548072) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 1044957718224109576) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 127558315049064) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79174032212100) (lf 3375485) (lf 1044912086343516172) (lf 79174032212100)) (node (lf 1400973) (lf 116557896908816) (lf 1400973) (lf 1400973)) (node (lf 5704933445) (lf 864793388137316410) (lf 5704933445) (lf 5704933445)) (node (lf 13724936103172250681444) (lf 107758515421220) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 82209907429036952849055752) (lf 878301993364799516) (lf 7748542319452104507412) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 954868679756480536) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 119860995244116) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 107758515421232) (lf 974959) (lf 974959))) (node (node (lf 12550643867) (lf 1008913531129298998) (lf 91267250126886) (lf 12550643867)) (node (lf 140750441922744) (lf 9298023790048298139676) (lf 140750441922744) (lf 140750441922744)) (node (lf 9445746397716005126304) (lf 9150566961834990714964) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424537) (lf 1044957722250641476) (lf 3424537) (lf 3424537))) (node (node (lf 15100813469) (lf 1008919579315667022) (lf 990906273405468720) (lf 15100813469)) (node (lf 12249052440094493458444) (lf 15033172008) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136355549880550) (lf 860288693293219852) (lf 136355549880550) (lf 136355549880550)) (node (lf 3195211) (lf 7748299118475156291592) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p31251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdf61b3837c8afb158c2be450d8aca1432284c5650a11141e2b285068a1715942855287872a4a1a2bdc5630af515e62b185788aff158c2bf43cd87260f329a6c39726994e1e0fe931ea567159c95952bf86d64afa9c2c04d252d4e0e31c8660a703045c032823a90f321b4341477f90f21dfa14ec237047a176414e537f8532037c06b807e8f171e2c0e2537d80820e82994d32907411f0e43c87c2a6f74dcc341537984e60d0a9bbc07320614dd634183a126e71fb44395371823a2f529b7c1fd07054db63bd8872879b01b42ef83cca6d7085436a86cf05a94da606f80db00590e861c483a0a6cf151c2be4a8d886a2a329b2d0dd23b6063484853638902126424a90f4a6874d8c9a18ad1061e2f329a1c3192685151636985450de54d8e57e8c6306262f9a23ac39708e94d861b680d725514d7e0f5834d02ea065a930c4a1091a4982827c5bd0bf91e1e3f18786a0031b541a243ab80920eaa7f6c5d50bf92cde26f84db09a22cda575c6350c6616b2565caeb1fda2b3c1888aca9fdb0c7418b8bca95d70c7c18a831b15d53f868278fed0322064c7f04feda00206347f6535d8baa17e2827cff71fd2063c827535ba1f6120c9314bd58712010409f9329074111d633a847495e32f545785359872e0e44258417d82fa02ec0d65357a3da4384245920688eb04dc23a4c6b962e01cc544434786d20d1a5eacc6b06320c3c5ea4c6b97e20c4c6354af195e22b6c1868b04a6ab04b423b53538032008403f5351a6964d3e030823ca69b15942b38470a69717742ec871ea69309cc1a242c5841e0b129a3c6d5068d4b7e39c92de87031cf41c05345872e11d29a1caed061a2bf23b0c8430ec14a1638c871725094bbe10885d504714a7606483630c5a1cc421d92ef0ca61ebe94e87aea6830324148434986d20d2299fc3690daa0d2299ec1fb0182045214fc36d053d4cee1b381fd06f94ce62d985eca66f0a6c31ec6410c7a16b21cec38907394cd626c84d71a394cce2d983a0a4af0fec1fc83ef24ad4cc6998903101de4212998c0f101e63f9a997c70d0e061b02401c38d0c0e200c996c20d012609c23f6c8430fd94cae08f803f091a4ad4957813e8ef7210c3bd53298fde1df63ea877ca64f166c2ce86e0a44b177c91253258b7a175497e44218ac6111c06c8420a6470d9c3a4820507014c863a4820507050a3e3168365055a0324147531f8e7a0e0a98ec72906ed4c6e2ad8731087615ca98cc201070549de06080bb24ee019401653178f4e1e4a98ad2fd0e6e1c7a989c3930ad2159c1e652fb84064bea2c0c7490b014c4635a86b70e3d1ede049826e823321ec3db41138232072c08945818ac608142c0530f81b20442986c13708f10bc61b182f0a6171d7c3f352e386be4b8a984c037073d4c1e17b9224a60b026c1f14a8d887610bc54652e586be1cc497292ef0fae4c0e44587aea603211c3c1c8830f054bfe94e8808a5fb1b4436785aca5f7035c08b52f9a26645e412290388477084411d52f781360f92912c21124490e161b38384a5eb06fc07d52f382ee13d2978c62d054e194a977c62d04460a42952c56901c64a92976c09b07cd4bae36b846d0a114ba62ad81f925c615cc973c7df109b213c42652e586c60c34971c1f906f54b861b182230c5a0a440e182f2a5bf18cc38f52dd8ac615242be52db8aca0da436f871e8753013c1d441b781ae080408741b5836a071c0db52d9894204740a0421d8b6a087296bc5cd00b60eea96ac24525a7086c968c079259f1e543afc87d0ebd4b360848082a597042406246c388b212aa35fc6c30e0a1afa964c25f04354b1e3a787e4a58b096410d52c38b2e16441e4421f841200ec10f52c18412087a95fc6a102ca0c123fec7fd10f61f9295ec02700260ea295dc5b7008212841d152b98cb6195c38f52b7891a047c0a052b58b72087a959c6a102ca1322958c141255f1e643bcc8610ef14ab60e2883511061e2a955c04d07514aa631c829e81131b4c284408781120044043529f8ac616023acc3950c3202941f247518b621d7c3b087510eb221bc42e86830b1617b2003c007000a4a7a094c129024e078a953c3910b820ea2952c64308414a8e1b6829ca54315a43218424a4ef067c0d280bb03c6049c10880c5005a067c0d29276a53f199c16247a58ad210823aec75d0f491fe642187f8a53b222c43147f190f61ff23a7c74f0fe14a6600380052531208e3f8887b10b11e9e43d87a68fff1fcc3ff47558eaa208a94dc5c50771216e3a8885aa5330cbc33382c68f7b1d543de47f38ea21fca3dcc6ab0bd91e863d0887d0f71200e1eb88030f594a5e1c885bf07510a661b68298a52b0e441d448038eb2200a3cfc87b0f3d4a4e3dd87a990ee1ea2948c84b0ee3219c3b8528f82be058c016528d82c20574016438386ce0e0a945c5bd0cc14896036823c86f30d7c1bc521f89ba136c2678b38a08b42740769044a437486c90f83f32449486e1fa83fd24354a265928d4f09ae350a943c17d03020f9a942c1a1034e078a941c1cb03a606ca10dc209043549fe93f927b2503339c21d8a7aa4ff33a493ecd1b086e2a1a93dc435085633d293cc06524ef01a40f15107809a0eb2834c47f091e441a7f1c389092e0e72019c0331fc600c401a90689fc700cc7f7803b1fc100ce0198039007e3f8a93ac1f906ed) (ReplayFast.packedGroup 6 0x4cfa9ffc17506a24ffa98fc201263d50b60c081b2901720d4405542b90c61942a14c5d30b594f6e394834f27b54246848908907e24232a13c6990e3d50961e894238c62102a337c66f0e3d50860fe941f8e8e0e0aa0ec5ed2837216c3ca54198e0e0a7aa02c17f2809505ea0b83fd07ea478aa0bd1e907e647daa0ac7932581504e064862d2681504613993d703a64cfaa07c175069a0662a06c3530e520de29c6c1e928120d449c6540b81920aa407d54098a5e1c9c2b9540784e61c0c383834903a64f5aa02c27328074f5c3878348a80305d49ffc6cb06754ff63a2857ea7f71ca49fb53f98e8e19829fbc37927eb1ba49f9c8710fb1195606381bf0ca94fc602683a6a7df06fc9ed53ed8f3a1fba9f5c53d0af94fa636683d109e94f9e9468306a7cb187c2d653e3817e02e401653e18a1a142c2338556a71b1b2c297872727194f7e15480c927b54f7602580c4a7b70de49db80faa7ab18b415593d4a7b3035c9ebc27325454f569dd93a90ca11e2e392853702ee1b241e886e9277a13d23c1c7830f15221e37487878f0e221a9e9c0d726794f46030823aa79f4e342b952f5a5ea06629e6c5d504754f2e2e083a4a79307fc2a5857ea78f07fc94f53c58302142a9e1c5df07954f060e98110a77f1b2427a53bd8faa221237bc7150995195619d82692545193e32a86f70c9d4eee0f593b98e660de29dbc7730fbd4ed606b92a2a767152c9d153b18e6a0de29cdc0d727354ebe39a837925cf4b9c2b953ad90ca194a9d5d1e907f242429d4c7e110d54e9e101857ca74b080c94f53a383fe15f29d0c573273f2134434539d81ae09cc9cdc63925454e6632192a2a72f18c41485357a6c64d5a9cac5bf07494e4e07e87750ca54e463aa87eaa71f1b24279538d8dd221c4423538ba52203f29bcc253226d4d9e0fe8384a6b7017402f81e2a6a316f42fc5349838a21529a0c0fb0ca21dd63ba886aa66f18dc21153338b6e4dd2995c6c911054c9606580fca63b44b42db9138a61318e414d52f38fa22142974c0a7022549de0259276853b084414e52e586da4cda970c21126a14b7e15392e0a5ab00d496a52d9a6c64d6a94ec2b325394b3615892e4a58b0d7c97452b586d24de294dc56326cd49d601b93328da31b4496f48038126200a7f1c36526812bc61b6934891232b2c578488f84224c92446c35f2639222e104932a91130e2498447b78c0e1eda441c55d25e522061c5929a90fb00fc95a487b8b724b0210ec209043921de02092d890cf0114966484f8e6e1bca421c5b52589085e104821686f70d7c1bd426d841a09b2138c20d04e109be106826e87b70e341ed45738ab615ca1dac38b07690eee1c583ba85e70d8c179422f841608ba115c20b045508b6105822c8453082c114429186ca0a421ebc38d07ad0bd61b182f485df0d8c177428d86ca0a3210cc209043109ae106826a858f083c16342c3841e0b0a41dc35f24e90dde1af837686eb0d7c1ba439f87120e7a3f1c0411fc50e6e1c4839a87470e241d14463871e118a1dbc38b076d0ee61c583b8877b0e2c1de445f871e117a230c38f08c113c62ae84f089eb157427a440b8ac2102a3c6c7e30f191f863f187e08fa31f8c3e847c78fc61f1a3bac7e30ee9071642781c48f0b213c3c2480f909e203a3eac84f10751dce4278772801f1f5400747b58faa1ed23cec7d50f391dae3ea876a8ec71f543b1475790861d5a41fc843107d20be421882e8ed3210c3b4482590862092432c86710c92036433880c8f63219c3d848719106220241ac8831069201e44188068f9b220c3e648539116214a3adc88b0eb520ce44588329013222c40447cb91161f2a3e0c88b0f8121864308870905b218441647d390c21f4a3e4c8610f91205e43b8816900321dc40047b390ee1eca3b3c8770ecd20ae43e882a902b21f440a479190f61e423a6c87b0e99207643d881c8e0322443804857911a1c0242ac88f0e01214e44487008b1f21542c7479190a6163a3c7c8570b1d07163c781c48f1b1e440e247898f1a07123adc7890389003e3ad800e8eaf1d5c00747538ea6003a3a6c74d001d4e2602784a907590ce61b0833886770d8419d44f38aba13ca204c561081110362b0840c87ab0e341ea43d9871a0f62232c38f08c941a624b9068a0030da480043ab87220eaa044c56501110e061b38380a69f08449a751078722441a9a3c369268d4d561cb9354a60f177c983531b83ee4c6a971c73525c54cb6303932ca60b0e54982530d8cea4c32976c39525d94aee1c492baa5bb07fc96e52c380c64b0a97bc39525ed4b5e1c592d687530e441d452ab87224aaa975c56525d54aa61b692a885370db414d42a186da0a82212c569084914162b28504874f0e441d343ad87220eb21d2c39107490fa61ca83e887c70e541f143e1872a0f8220fc569083d10762b4841c884715a4211430386d60c0a183c36b060d0c261b5830888e30e5c238434b86d20d2a1a2c36906890d0e1b48342847b084411e4239842208e211fc211047d11e61cb847888e70e5c2394237842208da1e5c393079513362b384cc8997159c26544c98ace1322180c36b06010c161b5830485ab085416a427d842609f21e4c39307910f161c983c4878f0e4c1e343e5872a0f921f3c39507cd11de1cb8476898b159c26244c78ace131a1bfc36706fd)) (q (ReplayFast.packedGroup 6 0x1aac34143579c5e0d5c769942905ae3abc75b8e6304e23b442da836906da0d9c759950904322f643cd8799065e1da44308eab0cfe1a0c307827f06a211ec13e8df10026022c052803b074e02cc76183f31d7154261388ed12a12398a759c6ab1da531961b5836d06ce30b418b8ade86af398c1388ed11d660974385871906ce3b4c35d86ad17e109c673183571da650a47318271007e4b043cc88610f361deca90849918c950a633394291d5d3196138953b06d60d9ca9a8c64aa77047c08e8ec92a623abaa9ac6831cc600fc09f953b062e3acaa90ce6304e200fc960879910c25484a9a8eaf0cce1264a9dc36b06ce1a0ca9cc6a3065554de0b58db2aa6b398c138803f25821e644308793103a50a4a988ec9091a222c08f95338d0654b626c8462aa43398c138803f25821e6443081391d660b74a1495311d921234445868502d21b8c6d9952d2a4237c2a98c36906d654be09b867505a954b62de950d1d720fe41f98ec71d861974a95c60d0c4954a62df950caa43398c138803f2a424b04759879910c204e416e94292a4d548623d84a11d7216fc883542986d20dac331866505aa04dc76442719c5e398c1b4836b04e23abc16b812b1d663b4c16a85b90cc650a4a9092c10f322184a93c6af0d055486731802f00864a5c75c542986d20dac09582d50cea3b242408ed284e3549c1b4836d04e2183c13e801b008e02124c6ce6325820d5e2dc8ed284e33adc2de9527008e398c1b481df06ce3aac197898b131a0a04a9092971d7216ec02192c10f261e643d381190fa64cb4138835506ae3b0c006808b03161b8c30692f7058e0314312866328524cdaa90c32f0b7a398c1b483670b0a163430186071d86026c63f83e72a524b040219520aa531e4c3cc81190fa60b1c1aa8357024a14dc76484f71d99549e7568e631b66077c0e6836704ae549c6f8810f01da2962a93ce631b6600d412b82170f321f4c3c987a71d6e077c0e6804b04fe3aac19785bd06aa4cb41ab818b1d861b8c04d860d25ee189406295258892045aa91d36d027d548694a8eb88ecf1d9c3cb551f8b8a015c1dd551d807e04fc957821aaa37171499c55198ba60f2aa8bc66b024a118aa8ac70b0e321af2a89d2c12a231a0ca87c8610f3154360249294aa17199c341550984b23ab2a83c2571d5954162df83aaaa070dac1b6950180c208daa40c62d290150e62229438a66f112499b54ff86c21b2c42954fd80860e6c9f6821a8ce7084c108829a8cdf19cc33754fb8d961ba2a30c02d26d25182a7cc03f042d53de05581e9033153d6383929ea9e7080c2259438a9e3072c3d254ef8c1e1892a76c1d10a19508e0689422a9d721343ea8573037213d2a74c07b259f4b3c10d54e78e6e1af2a72c7410d79034e06980d50059538e2a494e18e824e8aa6fd3b706f553760ba86cb0671536e39385150ae5536628983d1085249aaa62c451253d50fe0fb8431287d06de10080d7036e531495154d78a5e0662a6ac53728c906de13f81b6a9a708041be54d184b644daa67c52f28c953362dd83a0a9970ca43a18384a8cb0d44a3254c9a992532c8a48257239d532e132825f22515326818904704b24032a63d28d005a0b2c18254c58e0e0e0aa61d28f099553062178b8ca92b07b4a4a54bf862e055c34682f29aef136426f8d76a97b2c4ca5dd3351a1552aea558b16a973059426654b786a24f3aa5ad4a71a1e138458754a789aa135c58b41b7836e4c643a380d70e0e0a7c10094a7263e09dc1be8323269e1644312413589c24a22098c1350262078a5d9c52b0a5a144c5d954b380920212593c46709892b06593852b0a5e2b02593cb270a5a2b1aa58c425089952be0a781aca95b137468254ab89b62c325d5c52b0a5a14945d554a98026006c04254a7a5460a643838641070a0c8c9a754a582fe06b2a51c1ff0a9215eaa50c36902fe078aa4fca891a4210cc67c549d8e061b6436e928b0b594dce32180e308451f369b9867c86770cec3e687d8a76307e49d8549b885210dc53e5499a92e365493d8d4ea92f525c6a984291ae1525e21a8cea851f07d4147873326061f5c1bd549582ea1b3428b833b28ce0662a15c1e90e4a02aca09460190a650aa2ffc5ff0b22180297ac1e90ee61e1497a5493a52203eaa48c273069150ee39881f72875523e06f8231053d523623384c8a917015411754718c8651c2a44c299290f076418454858e9215f2a41c6c90dd152061568650a8ff51fc5da85371a9d51fe297852b173551f60238080a8f72034425547982ca132aa3bc2f10f8e1c029e7c727279d51d69b4829ea8e70e5c1ca8506a8e3038c14f546f82fe06c2a36c15910231e34408546b8e061c1c28581d30f4951a63c38198a8cf1e143e7546582ea1b2c4438198a8c70acc039938aa8c309d4951545f86c21f2c3ad833902aa0afc182545d88ce4acaa2dc2732733038c9cc5459815e515e3b587eea8ab18e413f92a2a7fb07fc9fe5453808e4d6c016545183a6045aa27c049074d51360c0853f03654ebe0fc93aea897080c39d929ea893418c80b8247204d511e2b992912815511641a8846a8870de40cc94418f0a1f7aa1fc0cb01f550f69f683a0a87718ac0659340a7931cec9e454398e8a4a7aa1bd40704e60e0ca1ac1c70396500aa19c70f27ad50c63a39318a7671cec9d9542f84e6) (ReplayFast.packedGroup 6 0x393c23f804301d2091c3ffd43d04391f1e3c4804301d2091c10e879b0fda125c1d0478981d2091c10c8e050f261e5c3d3879f0f661f1c6e080450f123b7c3ff8efd01d2171c1238285045a0aec02980e701011ffe3c48edf01d2171c123820b0c8e3bf432482851ed208b43db810900b63d8c7ae840f08a11f1e3c9879f1c0a03a42e3824700aa08b43c48edf050a3bf23c4c36906da183c6e543d989d60f62380c6490bd51aa633081150c9203c454d46a58ffe0f5a33cc36906da0b0a138d565043503a6138836b06da4bbc074460584fe399a2e5c5a304f9172608e811f1ce254c474a4373835603121aec03707424c2c03c4331808655aa161c2810c1e09f2136c65d0bed03a676180e9024304842da85b31cf904867bd85bb1d4103a676182711d563adc10481211ef63e5402182c32a06376c02b860504361e4c3cd876100f601e478f81ef0e9e1e9c1388eab1f2a540c6ed80570616367c1b4835d06d60d9c07480ed1c3e09fc7768f5904da2f2c5ec81570cf109b60f78d9f06ba0aa41b987b71f52183497b840107720edc2c485c90b960564136833306624d2233cc32f06620bbc314c7c30f1118166ed82571e3d0b0e7a482c304b6540c6ed42c38086086c3cd87ed074212547ed412184e23b0c75b82c302410eee2cd8624858709c476183bb0d460dac1b695030472170c7cc82c304be3782161c04305850eee351836b06da540c11c85c30776370412f885e8777010c44082c384361e5442d9338824309c47618eb704120eec6df83890086220410d87930f361e543a781190ec21fb442d8db7111249d423d84a1093612246e38e0b267217ac35286a90cf21e44314812100ae558a090c30b04e23aac1ae8d9d1f0e390c77182d70c0a3cb47a98701065e1f1c16382c302420bca705ceab06d60db42e185c5047e390c7c8801100a60074781815300f203b40d58e0a9b8f3aac6de85c51f1a54c416d4dbd9c5e4ce26dbceb71102540c7558dc70d5655b2440c043071208241b4836b06da097c11b82392a06552cab4801b0b3636f413e86671b6e4b043c9874f0f22181c4404dbf9d8609c46df82190f2a216c1388eab1d863d742e287b8aa77010ca9d4dbf84be540c6e043bb84e23b0c75b83bb06d60d9c12e825f2a060cac6df43bb87763e62abbc5a30c493e667618f80877709c47558f9904e23b0c75b85c50086086c3cd87ed07421d843c9874f0776540c6f0557586d20dacab8c12b05a90eee02b956f09a60eea3d7c2ad29021ebc7f14eb79cfa3adcab84c7b861a31eaab9c60d25ed55c61b5836711220cac73a4eb79d563a0c750836b06da1a8ca818dad046e08e4aa580370022006c00e859b0b3a39c475b847b07423a943f5866710c21a0a75bc36906da09f4733820f00ae17141c495710fca1d3c1dc83bb080212dc1f293451d123a543038eb6aae30e2493a88891d4a126c24484a11d363a54714847702a613dc0d58e8907e637aa9b8c4a126e155b6021956d043555be02b807a9f0f09fcab08e0b07e63e1aab6c79510b6546aab5d43d0435552e1b4836b06da08dc11c801d2a95372e04c827c91033aac1b5836d046e08e4a8180530036166c6e38dcb07ca100444055699d560dac1b685c30b8a08fc0308dc6aacf4b04ab2c79b0fda0e7aab1c3bb09b201eaab0c36906da557e30c80a504f93b0e2e08ec2aabb1e4c10c555ba83617aa42fc5ed10be1e747694135aaa2350409a8b1eaab313846a055578c0e0f5aaaac2b5055a30daaa9c015075929a65398a6905562a42aa8c4b72512135426c8b20aa9f166c1f2554d80224a52aa5c59d05a93b0e1388ec3252955262708d849d7f16c475f55478776162c23155218776118ca4dc7550fed50762da8f4da83a0872769c03504393b3626b8d909d8f1c2c1b5871906ce3b1a764c56101a20712763c6b906553b0e1b5836d002208da75fc6671d653ae63c9874f11013ade33587909d5f1d5c3cd4eada93633d42168a849d570dac1b68e638bbe01b411f4e2f9c5e1acc3578fda9c5f3d243558f4c9be3183497643598b7e0ea2138c2711c5e0d6475c8db38b820ea24c6c01b01890d667648ecd04e238bc731871306d207541b680432a420ff41f88df11d861834025809b25da09f42848eab2a623abc4c687990fa636cc062818b1d6e0cbc1ac86e51da536ce7318ec91d9a54841f88ec307fa37c430683f71d8e3ab4021898d0f361d8497b840f1d7e039c0848db300ae095c03c55219d923b34a90849b1da554867318ed1808616ec1d187ef0f3a4b02764ce6304e238bc7648ed12a823ae402185bb2a4155160b7807aaa8706ac0a955418b7e4e22a9ec08f0f361da40595535881e1d62764d5351d9209c47178e632a7a3ae4a9fc04f09520e9aa9ec5b5008611fca9dd43d25815486960879b0fda5482a9bc5c5076954d61388e2f094a398c2da83571d72010c960879b0fda398c02185b52a430e8424a8ed286af013c1d3427186ae09c2a83c4f725d950a603183ca84e354eca83879910c2398c01f879b0ef60504a908ed304e250a434283531d6d5486731803f2a76541c3cd877b027e16bc2dd8eb92a1a54daa83ce63007e4b042d785bb1d7254346d98e632a0e53e2a84c16d027d0d5e24c8ed284e3398c1388ed10b6a0d5c01f92c10f32218476994291d671aac24c86828cff))) (q (q (ReplayFast.packedGroup 6 0x1994445887c8d8f1dec41287ac8c5f016c1164603824613a42dc8665279611ec024804f005e004496087930f32207443084630d0612dc25c86ab1ff65464801412389d216e4017812328290ece2fd85fd0c6e4c42091c3b309d24f2c0278049023e04947fa8dab1b4e048c00585b90412199423d85c1005e005c1c8838f25821e6443086850d061b8c31286ab2006195c32d866f0b5a170c3c885b908f61e6443086850d061abc39186c70b861e7c6d28da90d56400c2ea8ff11fe60904116822f0c5e1a34a3b43b389d219949e5847b0b820124027802f0b360ecc08f8fef0b7221ec3cc88610d061a8c35585fd20050ece9e584e90c1a199423d8049009e00bc00887891fde3ff410485b9011e50542cd8603071e20743c8874d08c612dc1d98e828f1313a49e580491d2a3a946f08ea50b72199423d882710ea1e22752c0490b3619940178c9f104e1df474dce67201d0f6604783f507b1327e23d80490022327c2314e95841208343079008993f12dc25c83cb202513a60248c9f20be406c0279005023e4f2c23d802f002618341f384e91d2a207423285871d353a569e58049009e401408f802f0eee11ec74a4c9f8092013c802811f20364f2c23d802f00223a948338c9f0eee3a560a0818d20a1327e0478209023e0e3c40e874d1d2a3aac2c38c9e9d57047c74d4ea5823e16d474dce4f20a109b632e86250b36182c304931104d9327e23184b70972327a74ac5d50ba640ac02d905a9d1f174c1e44e898282119440e87769d070f2c7fd4e79a936117a738c6ab09c5399e0c692b68a0b1b4c2824e4f831a4ac49604e438c1a0f92714cb1d09c234e270ac61907cd382ea0d821a9bff153c0c085569bd7097c7694de18f3a21f26edc79910c23aca6e5c5c51b8f015c1dc4dbf85ee08f26dbc5c72915327e1e5905a98cb1a84a5c4bcb8b26164420783c900360f925b8c03b006a3faa5b4c279030a0d0a15cc125058e0ae496048818482086a3dfc04329991eee23d87128f4316e4333821b058a0ae608c879284570ae43c9821b0b0e160c16287a104550ae63cf811905711e3e0f59442844f16ec02192c0811703a4105836906da089c112878f0e9a180c045827c8f6b09bc16f47a9801a0b1a389c5bb2a7518161378e7d1bd639c43bc8e290c0a3a9424a86670b6e012c73c871306d21c2c19787a9000a046c0928e950f6a1a1443987ed07461eec0d5814f0de6327a3ddce79065e1c4c1b4870b039a054c2528e9b0de615f45b8852d19491ed61b483670dca3a6c0d584a516d20d4c64047a9865e199c16387bf0f76046441287a910da1a143728e9b265a3a246f884e909ee119474a477982720b7a3aec7e106f50246397837a80b3082c0488059001d17260fa93da8b1f1d743f742b98456162c162426f85723a9415c8deb0c0a0ae4a988e950cca36dc6f58e7d091209bcaba8e2906d20dac16a811b003a172434286830e460104074871303aa0db41b3858f1be213a428484650a1e209c3be8141027e079ca328e791cd60d4c1428c2e8b1f3a5424486650b921a0c351838901d2082c74486070ef21fac2c792bb0b86171c1f58ea104da3a3a3bcc0410ef21d543d6d52d027d17262448665071203a4105886d10c21e9c40e846308ca12dc27485c925da3a246df87b68b9303a410586030b36163c1e585cd1d0509bea988e95091219942d188811cce17243d6868510da207423284e925da3a24049860704dd1eb6a988e950912168c4408e6705a616a4074836906da39ac1428e790dca3a6c3d680931d1237c43da834f06a630cc2a18b5a8f6b0da41b68367185e30e41a8854316b91eb6074828507120854105836906da0d9c3d68c2f06a22d740d580bb018638a401680410282014c3a687768f5b03a41428371069e0d4c73a826b05ae1eb4714877b008205022e4d531001a172471482d71cea39e42d188811cce3a5424486650f6a1a0c5e58e6a8f6b21d43da886d0096220473380e90e26075413786071d12026c6f88509035603140738e6b04923192137c7a71102399c074826f1b7f0a147354dbd8f3e08b26dbc2b91b6e16dc73e4db79d4a0ae615c85bb0b723e026cec4832a111f1e00a802301890ae63e382b91b3a36dca9884b1092e2fe26dbd5311c9e397424484b117f109b62de826c9b3b03a41208e3501d2090479180e90482010ca9892c11b3a3c4a3e3c2b90f8e38f26cec665091a047c445c7930f361e6440e877b10c2118c09f84d90d051f1e0748efd048200fca988f6f04361e644308793103a047c7c0848d0cca1e26a99888a85731e2407495750b46165416b87c71c0a3d04025824304321e4c3cb87a70f66220476f8f4f01d20ae40738efd18cb0a141b882b685733bf44408edf1e9e03a4105870b050a0dc43db82b91ec6191c6f8809b0c4a151406247c785ae03a402187c710ea1e7410d824104863bda3e3c2d72aea198ca9887c71c2a38946ff84892a4d2f2e0748371050a319215cc285057122061b4836d1b951f1e02582d72aea1654331859d025654c43e3888108f62f2c244849b2a863f0a5e5c88108f6012c7e584852a863f52440c70b0e321a0c7ed86bd0bf91f1e35182d72aea16542ce85fd06d60d9c5658f488f1303a4123878900861f1c16b821d0f2a216c07485c70bc636f242fc6ad0d051f1e3c495310f8e) (ReplayFast.packedGroup 6 0x12ec1d883f510ed13b62b18567251112f62b28d48876300041d884bb07ea3f2c33486ab0ac615947e784eb1a8e159c2b284d51a7d12ee3348fb1097a1aac25d44bd8e121c5c35c44bb8ac6159c68e94a71a1d102e2b385690b8e171476283cd1f11101e408840a87b316cc12f85ec87a7159c2b485c70b8a3af41e68f608763000433487090e2e1ae41d88f671f0a1aac1e98ebd07b2158c2b385651b0e364426b8b3c87b3171c10586ab092216c41c684eb1ee6117442c866307b10f4e7c286ab1b36159c2b483cd07a63d821ecc79110f10f4e2b185670ab215942b48cf91a3a345c6878407080a15c42b784ef09da12f425d934887631c5c38486b9000219a41e986ab16620ec21e9c66907a6171c2e286c287a719a401e85b3091e3e343f287f11f620f643f787630e9e0e2438b87090d72159c2b283b1167611742ce8d75072e4c3479f820f0f220f4c76b8ea91da636046f2825f2add36060238d7f80c202121e9c5630aca4b5c33e84d507a6344a6bac5670ad20f147ce4b3b8ac6159c2b284ab1f9e13ac6be84d51ae92cc601e85b30ac615942c585c70b8a1b0c598849b09563e346bf8d810fd6145459d4b31807a3aac23d937b1f191b0e2b385691dae0f347ce43b187fa00f42d983890ace15941d88fb1091e3e343f287f107b21b0c1cb930d1e7e083c3c88d4910b3158c2b3856907a635bc6b184d716611b0e2b284ab1f9e13ac6bf445d8ace159475b43d98ace15942c6866307b23adc7e743b1807a16cc2b1856509363e343f58861076212ac6bf8d810a2a1a1a1d8c49b0b66159c2b2812d08f2198c34140018cd2159c2b28fa71fb2023c2d883b108f6000422e8f790d863f141cb930d1e72199c35593748d873e9c04783b10cd23f6400086c308bb19a47ec85b10e121c5c7e58fc50d721aac6bd838d0ac6159c2b285691bbe12e47c983cd1fe23b3c6ec820b00aa094c2f6885910ba1d343b0845d1d9a01ea6efc5670aca15a46c38d6307a2350a000c47b1af60004002803d00623de46ec8fcb1fe23f147c98665097254821d8c3b100763a7a1d8cfd91d563f1433286690b623e9c0478ddf06ae3de424483f30ace15942b48d351a6e349c1d1845d07a60ec43f24ddf84123a7a6bdc5670ad2171c2e28d779d9e0f347c943b18fe20e341eb874d0f22014c1d88d76843f16d410f4d778b864c4c7c94d418aca15a49824b299652158c2b38d7b09ae3602594c5630ace13846bb467d80b617341dc46698ac6159c2b28fdf0cd23ff47bf8e950b6e3eb41f883f31fa6388c33e8f870aa2153c0c581ab0dc6396c0208b291f920e5c986934d1e76198c7ea4b298cca3c0c95b467d96523ef46ef90091ffa3dfc7de8ddf006e11ec3348e951f5a0fcc71183f11fa63f7c2db8b290ac6159425281ab1f92154c33286e307421fac430867d09b213846a04fbd9ffa3dfc3348e951f5a0fac7de85690ac60fcc71190138212113a7fec5690cd215948158e23260a3eb42e093f12a1a377c7fe90131fa540ae5948e951f5a0fd47e9953f0b82396ca86816b1bbd3d767ae844ea037164ca8647538eaa1d4a7fecb291ffa05ac2758e5b1f963f22809cb29095240260b58e5aa007043c2274f9583163e52334c8771652158c2b3866890ef1c242b185670e2e1ae4944466989b2556202cc6670efa16dc1c48877023a1a1434181e702ee19a416382c50a4613cc1a88157106e20f43e187d10f1a52fc02c94009ffb2ca438485630ace1c5c2b286b91ff63b346c34ffb8ac6159c2b284d92a913fd603193129f0f12842448f871cb53fc62b385691bc13fbe2e092aa9fab158c2b293f11faa153c2a88f7f0dc6062c2db868526da21da7f5c3f307453f6e0538563039e075c2b281ad0aa13f562b3856508f612842468f7f1f920e9c00a84729f97129c7554fc3895215427ccc5650ad2029430c83e89f2b1b8c2a94f879d563f227bdc5630aca2cc41e88f869663158c2b48b30965f10a42178b2296372c6c21a8b2e9677218433e4b299d2a3eb459487090ac61c5c2b48f950d722cec1e88b31965a13545984b3b8ac6159459d8b290e121c5c35c8f7a9f2b2ca438485630e2e1ae4aa84f918ace15947524f8d87fa0e8a7c3cb3b1ef7135459e4f03a6da1a126c2c1cf03ae159459e85170a222b145998d5f829e06c26a0c5670aca158c6c285691abe35049828f028ca7194c2b94f6990561f9a7aec1e1039e1704a8692ab021d2cd659a837a9ea71cc421d931b0ca74e7c3294f2d8e660dd259ad3ad0fb92ca62b485671652159459a8e95163e3c0e1e88fac80fb4b3c03e4ee38022164494a4ed38d46158c2b384e129753b0e23d847f1d56386275bc12d08f13aae2b38565025a11ca752c39726193a6e17182c49beb38341e68df49d2b15942b48e838c1a0f826f0c063078d36a629b8439015607a43928353056a4fbca214da78dbe061c1a44da586a60d4457a40078b6e21b443981190fda001c1d04c9f8e521b249fb488ba82e4242412d06b21ae0fcc86a46698cd21b2c16347ad80da4f0a3c4d4c117051dde39f86c08c0716cc35982510bd913a60e393c08247048c27493cb0c0621cc024804f1fde047c332847b005e403c7338777103a118c64f84b92026174c80c85b11d65180e024804f1fde00bc3bd8e9a824700bc09184e90b724f2c23d86030412)) (q (ReplayFast.packedGroup 6 0x159c2b2910707d2554c23943e987d237542468de487d304e401983e909063a621f4c5b504be05acab7875f0f2a4b221e6c7f90f3507760ee85670ad213ba0eec1dd10f200d42da92c90d86077443c825f0b6a0f4c3ca885b0f7104fe957813e871f158c2b4844e83bb07742cf86c3079a3fc41c743cd8ace1594332866716624c341e6438f9d0e082436185b103ba16742cd83d30bc61194275800107621c0422e83e916623e241c787910c0e09fc77244eb9d0e1b0c01f85b11e0e09646ed821a88cb16c44368eb308c907767fa8e8703ba0f34275881104ba16d41048f9116620e3c7fa83d30ade3b9427687011a823e2430386c30cca1e44aae44ed83ba0f34275881104ba16d47c88b310bc6000401d84ec8adf07741e684eb102209742da8f9116623fd476080610422178c2b7800107621c04023812b013200b41c88f610086086c3cd87ed10ea11fc1d148759f323e241f583f11f163e4c0d5804501324b2a2b7c1dd079a3e4459884eb102200fc12e85b509db086c3cd877b023e3672205c48d0d0507767fa8ec100c21c6c0f081dd0e2e0afc2058305047e4a8c276813905b113b62f1800104fe1c02205cff51d824d3c74384651d8201842b385650b6a00fc783825904361e4c08c840b0cc619ac5988479002a0212232cec10bc636041d843cd8ace15a41e6440b85c60bdc797811d05890f4e2e285c710ea1b0c20583d3167615ba205c40b0b8a171c36186ab0e2e178c38486b910ea11941d88b33095213b2232c40b0b8a171c36186ab0e2e178c38486b910ea119427684a3166513b62b18b411b0a35ea232c40b0b8a171c36186ab10ea160c2c5868310e61dec598856f023e04fa205c4650b8a171c2e1840b02d62ce443c84eb9fe23b040308dbe8817171c2e28b3d16621c5c2f187090d7221d459486c30d561c442b2800107621c042b7814f16760f4c2548d411af61bcc20584eb09da2ec429b8d9296771aac2c1858b16752cf62e285c70d861aac43a85830b16159c2b285e3072e4c3459c83b10ade3f2c59d83d2967317142e386c30d5621d42c1858b0d0621b408c85c302d621e47f88ec11e5e4d3c08e8e9a827f00fc09f4ab18356154243ac5c50b8e1b0c2e285c70bc612042488499166235ec2b883b088cb17142e38b3d1662119424086c288cb171c2e28b3d166220442f18b390ade09741d880010e02160c2c585630aca1ffc1e98d4108161b0c558886d10ea20743ce821b000a11942758d7b03563f0a3ffc0430ffd2cf62f18b390ade0ec42e385c510221acc2c1858b1f963aac36183d308f62cee02193749673171c2e288110d661c5c2f187090d82159c2b2856902da23cc59c811f023a2cc498683cd9e5e0f347584b398b8a171c408816d0e2e178c38486c10d66158c5a085671672133c2b285830b1615a4aa88f7b08164c1438086c30072548c7594b318ace15a476583cd1f1d2ac62c1858b10bd21e62b385691b920f346da48118ace15a47a283cd1d691c062b385691be91aa6123825f1b6915be2b385690add12ee02a94e8876300046f486690d52390471680431cc20ec42b285b50ace12ec1d084891ca60e5c98682de897715946f88e49071a16d410484bb0fca1e44303827f1c651aa60008fef1bd112f62da82590e010fa62b2856901360fa21d8c5670aca19943338e531d4a38ea10fc05525a9000674a80010762204401d86690b6a54fc3548f01097a1fbc3ce821e8d5321e401d86690b6a2aa43cd87ed15621aa425ec571097a3e947d8848907412ac643c85630aca18842a748798cd211ec43c45e98d5617a243cd53f007616d443c83a10fde1e745548f270ae23c5c2da86ab0cca4dd2554c03b108521e601d85b51e020f4c7c282590d563d3243bc44d1ed9204600083b1102200f455446a98ae254fc7b986690ac615a42268f01014e07840e78f6d022a192407885670aca1aa2408c001076254fc43b88791d02158c2b4881107f20fcc42cc44d1f45204673786690b6215c474c8e8d0912023c40883a310b23a4a33ec4030cf921e600083b110f22aa41f98e8c955354fc740487980020ec4a9f8e811d1a000433488770b62023c43c48778762000433488772a7e3ec47c2808f0b660fcc43cc6210ac615942a7855308f6062c1d19457016521de793800107623ec443c83f310ed21e6a9f8f8490ef023c33485b310223f041cf885981e25162408c6690b66023c2b185691022114c23d80e728b20e8a408c6690b6612f43f7876b102108b62e3805504a608b2408c5630aca15a42a884530316039c05a46a9954a2ac422d8aa88ae31294755456f8b8e1714277ce65079a3a1a25ec3f3073d0ec60008e49076212f472684031c9a029c334871b03c21c240e785690d5238e225ec4bd1c8219a41f9808f09de1aac73044ef9c8200f433485b3073e1f9c42d87ef0ed612ec2b185690bce191c22980e7015d12f625e85630ad23d7225ece4d07de100c2b185670ad234a469684b91ca6133c2518d26876339141d88e410b82159c2b4954d078d0ec60008fdb0cd2391472483f3007a16cc2b48567079a38c425d847b07461f9c42d83b10f7239821d8c2471c59000605381cf03ae000472b8e49035e0ec225dc5670ad2171c2e28e31079a39121d8c3f51cc219a438485630e2e1ae435584bd1736145c6a740018002) (ReplayFast.packedGroup 6 0x320e1c9957896f32de4641835119ad56060968152aaff1c3c38385410de50bbe0ab82eeaafb0d3c5b3552daa5a32aaabdc79f1b6d55e61ca94612adf036420f4cd38e5a1cbc669556d81aa01ba309c70f068e184aab5c0572ad300d496952d1806a4b4410b5565996e348418e8b14aac707e40f681f31579557626594b4aab3137c26c8cfcaaa72c3458784d1162d184e309827caaa32394226554d9b7252d2aa5c1fb0182043aaa4d3a70899548e2eb83c49ffb07247fe4cdb8b22548a642ccdb16f60d4464254bda98652d6a5a94bcaa8705640ab8c72a987506ca61547b839251eaa99cb0103ce2de2a7accb529ea346aa96cce90556310aa93c5bd28b1548e2c98644aa4314dc2918d46a8c3167ca3055198c220f92a84c0d9089953d61558c4aa9bb025c04a81e280cf019c1e45451838e5142a6bc2c9268e53460e88304a99b50542584eb19d623472a05ccb5281632aaa60c02302a552eea0a82dea973074c1a55479839251e27eac155061125b61688fd491ab235418b896ca95b227c18b8892a913084c1088215291152ae1949322a04f409c12b911aa94f173c2fd549d803e0f22a4dc46f0ced522e2ce85a30c8920d62b08e9b0d9a20d2a42c1c90991520e182830302c208eaa3dc1d9022d51e60ec8114a8ef11a42645469838e0e0a044c1d1011151862d2864490ff0b241a348578422085418146e7a9fe1b2c1a8887f0dcd20d641a8856a8b3173c2fb5457806a4b446f547b98c7e1ee2a26c2d1068d510e38e871b0252054aa1ec04b02a550ee1668302a85711a4a12c4c9098a058c1e4541b872e0e4c262541782ca0c249599415842a0e5c33a85aca8270b3418244f3808a02120bcc6cd02f213caa07c21304223f2a6facdf504c253229b6c4cb26da1312405cc2709c230aa3c3ce9b10163aaa0cbc787032d503658484291615502e2148caca8131384608540189c2315a9fbc259048240a29e8d3f722ca09048cd5381a7a24e029fbc259049a446a9f7c2650496095c88e53e989c230fa9efc13b03354f6e54784e1149d4f560b283088f47171caad82268c5f1e8c31753c385920b7a9e0c1c70a114eb626f8d02a73f0fc4857537d83f623929bdc54d0de54dd62a384b4a6db057c23b534d85924d1a986d30d04ca096480b533983a20c2299bc1571b694c4e2708acea61b459412b9062a5cf1cd4973883aa61732e465a84e115f94b8622393a480fb00d403e52df8266078a96ac187030611da106c20d04354b3e01a8deb00ae4b42965c165060d4a46021821a9b7b36f43c94271808609c2106c20d0f2503de94880f68c5f173431752c983924a7a446c1eb06a622320dcc17728d2520a0cec20329e9066e0cd81b903394b161e480df05314aee86b806d0c8635d2958cb0919560c74675529b84c6092488e528980d208f25f7cbef208e093480f4bef84ca092c8c44bd395b22fbc1878bd2a4ef09841249006a4eb14ec3af5009a0122c5290fcd0d1a36135c58a510789ae343286bc06d04754246803824d203140ae034902aa0cf2c5482fcd212013138468d4ab381b6402254dca9b156610a4548505b9d6252aa828c7070e2a1b023fcc06100be0c223d1c7a30ff24b5a815c2fd047902060098080a013026414c420d8f4e08327fec1d9021d3fd61008384816b04c423c40b18e0e1c5435c4003816a000c0584feb85ae06b27efc0631d1d3f6e19485fe9fab05fc1a34fd3882a113222ac54908a93f2e06b82989f930be40f14fc3909621943254081803602027dec1c703a6043a7d6c1fb03593e3620892f69f13018c1e44141882a4b0a006c141001a02ca7c3c1fb021d36fe2ca859105ee36fc00e82d49eff084493b42b98cd60ae27bdc67328c13d36387949c9e930ab4a09485f8b62217a3ffc5b30ffd393e01d8e4e8f5f18b43d74f45886650ea79dc1ed29ad3c0e21c942a9dcb1ccc9ea4ed383ea4f7a766d50325c13b2624a8dde9af7173c6bd4ec58076086a760c03f04353ade01e8fea9d6b16cc9be46038b8e180a733c0391ccd3ace1b28ec89d631384a56428f856a0a3a755c0d128493a6e0bc93e89d2707d4a054e318b7638c26dbc2531b6d2dc60218b709cdf0d44a6e4e5b83d65032722c1ff289938ee0f694088f6f1cec94d420d841a1eda43ec20910f938e618a868d25bd20ee39a883a9c67036499b4e3180860e7a711c1c703a604524d3ce231c62269c1a689209c630d3c1a989009c47262c4df8351120537d6a64825504c640626efc5b70741376e27b83e69b731a84a3c4d938b9e174438f45438a86364a6dac68d05e1367629f93fc9b37026404a92a2881b15cca3d840c9b27119c0c085089b2307fc2bd4d898b3e165c2fb4d8780d60f1a6c2c1d1039206ba6bdc6090b7a16b26bac5d70791352603381e29a7f10dc21d8ce89a4f098413394d09763293426e8a7e967b33bc26e8b0a9677347c59ccd0709ba2c62598c32504712ca6074824704863d2203ad2cf00e9287e0748245048236e2472c56901b2078a471c8e311ca16b243aca1f09ae28d2408d21f1682487c2698d888f7318ec2d647918e6a4b123afc20529091c0605184ff07cd1b0e39b86b88adf1b54164834703a20c02277c1ed032d13b60f5940e89d7199c1624465856603f222ed3051ecd0eae1d583e9892e12647c243ab8b8211ec1d5847b03ba)))) (q (q (q (ReplayFast.packedGroup 6 0x576a634cc6906262c02848c731274219424a8d09112a155fe5f38c03063a2b42aa8c1131f7a3ff4aa84ac995b22b3c1558ac890d755fcaed475dabaa1ccc0f8875d10d5573e20f812f0e2a044c7fe8fd30d86573a7e1c7311f8615caae8d031239e094c8b746458bae105432255cda75219329dcd57f27715636ac68ce8aaff4ea4aea55578126555a15cc32f0571453e8a683f3229d4fde24d9332a7df08041c05091a7de4fdc8484bc397862fac1558c18a9774b649b1847f22cd5126118832aa033406419553ed8b6e45a29bcc4d71ac14c7612b92d0929f0a9c158894ea03b096c80e4bd5823e122c5ea511d844e4fb4718506585c2573416d504785c2406617b82dea00f44748239019200e09448065047a08e09741219028a08f4194823511da63a099c127825b22394c7698e911304a6452298ec25f048a4622921c5d904754196123901ea0b7091ca0e5023806e4cca7ffd31d0b7216ec8f64ff9a0463fe47ff84892009408e81184a109164192811d059091a4152342c6670d0940468f6849921a9320e02584a52b0125464dc903d12a2402a4dcc9b926f244424dcc25f048a45f24b0d03d04ba402a4a8c25f048e40724a4c6650d0924ce6dc9552825f1884097841f8b9e06762de85fa825f04bc0ce844d082a02fc05c841e924f0a9c56f47898f12249c4dc82a712a1249e15882a312c11e264a48927055624ca20fc7150d860b4e38a9024833b04bc304931f014e039c38e870f0e361c1ca28841f26f655fc3798df10a1e188c13f933f25560b4c82d8c830c8a4d2c808819d2bd6578caf987352bce1e22641c60904fe416c05c80bf281e1c54361871529790b4e05c80bf083e55fca3d812f263e1c54321944919061b0c31f92bb0e2a408c10a82d3078252d2811c2db06120caa20fd47b28a204bc304870f0e0e188c13f80bf01720304aff81cb083e390c82d90230de6182438e870f0e361c1cafe94bb2ba200b49a5806ea0b7175c95d9242883f04bc05f80b901825144aff81cb28f61c3c38386431906580420f86f30c7e190c31186092a0e57443dc82d320b60b3411c806eaba300a410a95d0ac0318fc31186090e1e1c1c20c86f329771544afe850d02a652eaaffd47b28a21c743878707022e239406a80d71c86320cabc802d2bfa1bca808d4f522ea4044a9655fd8aa21434096813705bd57eea3d9451022e2394033412f8e2a1b0c097517597822f9c1558c008a972fd4600842b17ed067681c9133240241748ba9456825f1c3c38386f30a9614f4ad88203263e067408180bf017204baafcc12927c5490e7e58644825f1c7438d944305be0b84097832b05920be492155f79a1657d62698b12abcf0d34af355f3992649ec64455e3abc6339a329c7310ca556166018bff09aa2feaab7ccab06322c22a24c63b25da55ba82ed05d28914096a5e89d72b0a235a808d011204a417467bc42919ed466e6018bff09c22b4282bc5470afd4096808843520b9408e46c89d309ba271a80acc0317f2136c5ff5011a892415c8118247202a0fac8085023a04a0fac811505da0ba094c12f911aa0bb4594122919aa0af415c1f5905cabe31c1c38a86bcabdf11fc24a9064ab4b0854ad255ed9aea579400e8476ab4301042509332a2eb015c02a9174aa6719d4ad053ada75a34825dbcbb72a6557ae65b8cab086a32d2af4c5171a6d579e0ba878e991f05dc0ba8c8eaa67558ca995559826211caaa9d5532ab234142698d0eabcb1c542eb94252a45578e93d8d1aabc307e4aefc1f111d126f60f881eb157d235646a89bca0b71c3c38a86769d63416c7588b12abbb25fc4ff891913de267c512868d0a4220d2aedc73306f557661f995d78b7609c2ac6c42f19bd2356ac6831d11a94eb69d68b14abab1ccc32855d393b213844e955d182a60b7a9bdc70f0e0e4deaae7c6f7296957360958152a0bf417c59f464d8e661932921c18903c548be0e481d90221329665283f707da48ba652d24307d648d25dbd56303e207ac5614b6b976e0d3c1a98b6a976f32941a68bb6ab9704dc25853bd8a3e4ef2ae4c27305a24002ae3c0a70501065e0cb86e8ab8b04249d255c385aa0b7a169c70f0e2a00b4ad482d305be57060968676a5e738ec97993fe995352342a949bd937a23ca5b7cca9069e0d4c5b74ca997760d3465455bf88da155a913c61108220f827f5cfeb244d56f629f93a2a77b1ca41a78e9b277a53ea455c8af085222aa84dd09b01da410aaddc213050156e6218938ca8bf517c42255b7829e06d2adac1c90af956ce29f93c49adb10b46b655b18e1e1c1cad7c5470de548ae91486ab245556b63048624ab57138444955a98c12569e31185acab4b04bc01640f781ee15caad1c4e11499568609b8476ab3f3ab453d559d8e1e1c54a68c2c929a20d1a206c7270819566e45e82ab1149315662a82a9198156661548afcab2f29c4acc8a86aa4f195ca935591ab2e5642accc2ab14cd3ac682d8eb109be3402acbc2b5055a30d2acac12d0955564e00b802501892636008898cab2331341548cb6ab1f05140d6540da81a2c4aac6c8d5062223324dec9bd061e2612618c34d1861562e1648b68ab1309a41404feb82fe3fac1a352df859a0b6a097c71d0e3604bc96f5587840603642238114ab0b13844e85583899252d2abcc5a10b4e191266bc72f06ed) (ReplayFast.packedGroup 6 0x139e2af855b0d4605ac2735673ace617ec2e98f9aacf759d4a458f82aa6f15842af9536acf320b4272567784ba3b02b3ac2b91cbe15842af855b092e1f8c3f587e7105a2054272843f02d6039c0438de2ace715842af83b50b8617eab38c08f07a959a62ae855f023e1182b31c5610ab610f43248f24825b04b40164f3d8e8a15e26d0c057076d0ae615c8db31f050ae62b0855f1d4e16ec6d08de305723e6c02b83b70e9e1f9444483f907ee0fac7138fd71f5e3c9402581ab0136095cb3142b99d4e36846f182b92cd6592a15ccea71b42378cb348ed500da0e4c10880430b760fe41fb83eb1c4e3f5c7d7804b013637c401684f704fe04ac7e68f5b1de20ae479e564b8ac2156cb254da19d4e15842ad8f251b42389c1fc80f12c9738c43f4843e9b433c9475385bb0ac2156c6d08e312c961f9c40a843f056609c26d0c0471d4e36842ac83f707d63f5c7d781ab0c1a026c97b80c501b2041c09487bb02a559be220966d902e1e5ab25c5610ab6592ab35c0f31e4959a679285bb01e6087ab33c66b0589599639e837e910316ec4405663806a031407392d2acc31fec3ce8deaab3f1cc42b952e783f24b9a756d59f1d5a339c2188cdeacbf0dac34b871eacbb1a2438a82f304420a7a9f2c61b27c938560528e14acb301b4b2c54f1a9e215eab2dc5f50be616b293cd279047d59662ef83c8acaf1a742655655847a0bfc38f546782ea4ffca3394f6aa2716e4a89565381be08f2b28c23d255119b6338866d0e3d593e34c871f0ce21332b26c4a32795592e71887e90879019e74785d300ce01b495456498baa08f2b23c1e703d2293ab22cb0914f601cc5fa444388861fa640b87e8ac8705140a59368a72f03449cb56418d261a442d655a78c3a569ab1fc74306524d9ab1ec62b08661942b1ac1f52c6958ee2a38578ac731a5435c563783ea01cc1579635a9be03f2b19c2b52bb558c622286370e8a1982b17c7431fe958b601283e6ac57029c3da562980d60f2ab13c69509955826905848f23d945f6b04917d04ba094488855978bb61c7aac8d5912b2d58963d6829f0c86548ab11c7410af95886339802d26d2018414f4c2997e2299415a8c28a313090412a9188ac3f0844150561d802e007c041561b83ea4ee2b0cc1f506f103eea6f80faac2f1c541835271a4e249a2a4ec5a1293958562ce8066893b12748f4920b0942437202ec08300ba018c2115609a39e582489456138396074c0608fad2b1e052c06956118c2a0f82b07c7030e1a1ae2ad8c5f50be64bf20a1c741253d04f639f8660800b050c002813ca97b174c2fd54778b7a166c30593110bf13abe104824500aa3abc10b4b5583964aa25a2cb4516aa0aac5a44b47869e2d1a6ffcdff1f5a155aa21c18f0326434a5eccbdb16960d345f34aef86320c345774bb996922fcc1a88bd896f30d3c5dc4b6b96d62de2921c2952485504e2508712a3f3347c65a83531715424e8f5909307e647e2781c2ad1e05320e0d58c82a0af1cec82b53378d3251da669c72b19a54b2e34d9412a1af0c5c99b4ec9806e3b224b6c6d912d93f4e35092ca9f1b177c86b46c78c223e32203c561080d0ece08f86c684db16f413641338ad20eca097c12f0266583c082810d1fa64eccad8944305c13f4e3108fd32bda52a420f90510e2a57f4a5e560f825e04cc20f90510e0e4e94af694a90e2a57f40428063297957f602382e0966f0114042806300be5572408d5fd166e20428bed17d048644da95dc5d92575583620a8d74883f195c20f560b9a36345428b8b8cac13091c8b7560786320c6c5995605ac06354a2bfc2030afd580e6a684e11645483635786b3241923c600a801d010904ce310813290eb580c43a88f0ac07580c47484d91431580e27084d511c558061fb83ed23c52cde59b95fcabff173c2df85faabfb340468284d519f9518627d8188a023404424a849721c13f2630883e0826704bc099864324861c1c970863f0c464c7c38a841f0d8618247e4537b98022ffc21a8bf49f930caca0b94b482671c5420f86c302664dec9d98eb0826704bc98f8715083e1b0c3838fc9040656c49d293a7020a042429e81329f931c5420f86c3025e573c98f8fc8a7a34f44a304fc9aa9a0caa099c71d0e360caca2182df1f920a0416f80a1067a04cc0c455c9ab9218f2af6c017003e0212ae7c0631ae956a6899871323c94d8e13a8280a5b34b649b1849708fe442aabcc3eb23a523b626e88eca2eb45d4abc8c4d054632daabcc2a7056230d2a21c0472885522e2e0950c9f13175c20c8f88a4870184921450983a21422a36c3f1217535f6290852d1af930ce05185030311123624690b096bf30cc61c834d16bd49c6938848b221d453e8a7907a937b26f48ee449f87f60ff48f2449d893a438424d90d4893b127c24e91ec98b70a8c1588c5aa8c344cc900824722f126f6895824722e104be09789bd0cb2044a5a0c31b16812f3e1888bce99b707ac43549bdab9e04bcafe8707040657cca458cdb294e26f4a3095790e3a1c3c38d95a926962542645cc8b191210ac6494b8397062e342158b80937b04bcae782032be657f4a4595b1263e1c1c38a93a5274e4ecc213853d2bda4db45fa8be717822b445fb8b4b17fa2fec1af89bd01a21584755817728d957f61018447261d57ce06b810eab9b176411c53a1ab9a)) (q (ReplayFast.packedGroup 6 0x131c1c9869d0d3204043068b1099e715842ae81c1037a1be46648ba3152e34ac5958d691ad60c741a994f7189351041bb4b11ac5a16b24e6c42708d2138c39d929f03921d44264869516211d462ae855f1a11138e39d963a88d31d446cc8d5b072e04042b0855d0abe109c62487070e8a370c6848cf3139a11a42108423077e138a624c7511b32356c21385810aba15e49d293c72c76143c6e185610aba070437c8cf3196634646728b89150618dc1a980ab0f4a1e3c70a82a9273231223a8cd99057215742138d9f278e1d442aa85788ea3157421382b91b32356c3a88dc31b3e4a7c0e683970ac215642af8d0919e6273458886951c6218dcad8871e9623157467f8d1709be2c426e1cd151b8633923a8c559274a080c383870b0e821cec2bd81310ea2155423984770842108c2d184c1250e078a6cfc7410e76207a6adc42703964a7c3a28d9e8ea315842ae87511ab5367e2b0855d1b3e33cc67280d91b8710e45414d9f8aba34526ccc55d0ab6344a6c8d50d022535e624a8f7c888311ec22048318ac2157c4184d339f560fac7be4aa1954210e46bc4d319a86351433d8d348ea315842ae87508db733e433d8cfa8daf1b5c36d85ac955b16e424386e51291222606c842290df013c1d648319ab2358c33d8d64902716dc409482f8abe156c685482b955a19ec55540a381460f9a40fccff1a3219ec68b48198026530240ac5d10d3216b23f4cd330cf634c23a8cd690cf635aa220cfc7074a12247be435789223dda093c2b90b62040409384410fd20eb49f88357005e01246f68de71b46097c355849902d61d4403d800b2a391fa63f482b908f63644418879d02024aac6d18deb1bd91fce3a085788883049c22087e982025432220c12702020ea409382b908821fa423d87f31b2211ec4148831103a1e7422f8815094637ac74e48159bd63a5a3f9c47b1bae364425188290fe6374a3f4d3cb024d139e24c8e548883143c1fd93cb088212ba271c60d0b5911062ae855f1111049e09382b90fd20fe41fb84e30b622064273809b0882125440a953b1d39205630695072a763a5a220c5b10ac2156c244881308be00bc0218041103e3a747368e2b102a06ac32484410189138e40c84e71c36138c70b848908be207c4158d9089c716c427b849509c6367c02084a51bcd20662d88818905b00f41ea87fd073d139e2d884e71d151fa615c85b10fd111862b0855d0126181c1ed41279cfe11846e18deb0f2a216c73f825f057216c435581270be1118673f82b908c238fc416879b105e364424884811eee3dc46418d98905b0ae473f84611c7e1aac2d88d811d76171c12385ed10ba20bc6c8849109023ddc7b88c83105911862d88499007e3644414883110561d3c3ce886f2a6e59dc10d8ebf1ebe3d0c12384608883039c2204e598e7615e2080c5c1020138c639f96389bbb1d04b1c4daf803a054a6c8c55f0ab639c2444cce308ce339221ec53f1b21040615c8101111210f26ccce071dfe15842ad8649155203c4b3748899cfe16f47be85af1b323bfc2b0855b0c92096444484409b3339fc2de8f7d0b5e10e477f825904321e5442d86ab0be110f60808e7f0b7a16bc7be85610ab63bfc3248259087a2226b368218905b381c5548efe887f1abca8941278c923bfa080c2b90202049c21f47f3903a117a21fc5af087e0fdc74e84e78086138e2af855b092a1aac27183a0887f16bc3f4412782020ae42d7812707f21fa2093c43f02020ae42d78ded105a1224409845f005e00dc020881f0eaa1fcc3f5953707360fac2cc85970b2615646cc8daf1c563a1474580630356026c97b802d024e139a416c2b9020210fc6f685930b5e3a5ca838e8b10330fac3f4c55f0ab61254355839b09c73da4271443f857216bc24a953a87ab15842ae967082030ae408085bd0b5e37741ea8fd107ee126c3f480f31e410f562d7803710263f1c2ca855f0ab60f5421f8e5909420e843f5882d10310f562b0855d09ee3eac1f588890fca1fc41ea808f0126388413f8eee8203040415c4d9f8aba33fa21fc4a526a9040608085af087e010c4098d9f0b7a10fc71887e50e9e1fbc3ce85610abe21f472c947d00a6018c1db8f969b3f0fdc6cf48138912397a21fc5bd1d4504062b0855f01ce04040298063087e0fdc6cf848908be207c3f983b70b7a3e5a21fc5610abe156cb25843f10261d3c1db8e84820312540804d9f87f20fac6cf410181ce16bc3f483f907ee0fac0808d9f1cbf0e849c8845e9b3f164c2de8e211fa23eaca838fc688bf15742af866508bd04062de81008fd315842ad843f0fd20e6a080c041007a16642cb85591b3e388472c8107020257e2273c04525da106c04d84ff03c6041c06244619e564c1c75d42b989ce0ae472f855d0abe598c7c1804107f20fdc1f58e271fae3ebc30695071f9a047c24584610eaa1fac1d085bb1d4d598e15c8e5f2916378cb358fcd0b824aacb318e26acd7157c2ad816b09061394b34881d1051598e27383ef07f63ebc7eb881b8c1a128c6ed80130759205e04a809b0f49139e40b84e6903305ac27244e789ce598c7ee481789ce3f74b3d8de310361e746f58ea689cf59ec6f185610ab6139c3fa88172cd610fa273d6751f0616fcb3d8de30572397c2b0855f0ab659cc323843d103220b42738fed0bfa3b542e992d71f35) (ReplayFast.packedGroup 6 0x8ae01d80e904820da40e6836d06ce38f40be818d042e2d745ad834f0ea22d8c15a862116c108a6702803b1dfa03a412082d71e520b0410b822b0f26002c3cf82288583381477e80e904821ce407482410076085c1608eaf1b821d4407380808ea31e5c3d9879b0ed20adc1a680ac8e730da41b68bbc84d73bf40748e7d048209a414080a704de3ca41978f810b72199c10c87930f4e04643d4826a8db716f4a5e46d181d20a1476f4473861a088c8b7438fa88641ac0c8908687132e4c69e852f1a71046e08d8e9e84e3159c2b4841a8237046c1388fef1ef109c608d85bb0712376423986d104e20e3c32e8fb88da311cc32383891bb216ec33486db07a6556c6f544738712376439c85bb0086046c2b1856908e60e3c7dc845301ce3c7412b92d288e70e246ec85bb04e31d54138438f8aca15a41f5838e8757158c2b4810908a50e2608d85630ad2404c2b4811b0aca0e241c7d3051f4d0e267dc85bb00860facab3411b82361b6c1c783ab033a046c1c486da875707840e7865d02290e3e1c785630ad23ab47dc43898baa3c741208ece8237046c6ec85650ad20e247bc83ab1f4e406c1f043ab823637641c48f79075616d4a94866887573874047811b1bb20e247bc8ff11f260e2c01d820904361e6c3a886d10eae016c239847b075654143344751aa520002239c6d11c9e3d5a1c4ce1d007616ec10d879b0fda0e2475b8e951f4d0e2624a8fd88237387401d82090ace159439c8fd90b721d447d38f991dd602343aa821b0f261e6c3f687e91ef20e241d0874d08f6122408d84731f891fa62b2856907c20f8c2c992bc8ea33f642dc8e1d0ea21d5612b8f1c8ea3023c1c687390076082410d95d90f263de43a686d11cae0d6400047398ace15a402a80571aed1bf62b1856920251b4608f811d0da11b6e33482591e391b4679c8f911f8918ee21a959e8ab31704a9545439b7a086a285c18103fe14fc0d844e78d2a1312261c36d0c821c7a234caeb0cc11106b09933c8837174c1e243df840615ea1eec5952aed0f0636b85ad07ba142a15cc4df163d07060c386df068d049e2e994288203109c15c810108d20f040938579253e14f40e584c30382110427341c189860f042138127253e07340e581c908d215e429d93a5083604042ac8543038227944f183de8a8722cc45883df87be150c38a87b908de13222a1c6d70e3e1e9434c83dd0b5907061e08427024e11a42bc853b0a7a143c9e38581170a32bc68386fd03821be41a9888729ed130e1e08469084e049c2bc853b0ac233bc26182b908d20f0421381270af214f42b086db0782109c093929f039a11a42bc841b0ab21a5440f8e3109f24ae2261c3c1084e049c94f81cd08d215e429e93a50836040415c85610ab2130c34a881f09f256b438f44c389861fa421c8d730cf635c2261ca9f0cf62a72093c42708d20f0420d87050986049c39d87410572158436d8cee898714eca4681c90af5108623384ae87bf16742d083bf07bd049e08083c10e8a1ceca95842705720404093846908361c1c1e087410e8a1084a78841d0a760efc1d285f71a663382210c47b088210741df83a50bee35e220dc3c1020215842af84c308361c1c3a087450e76358c6c68d4308722aaca958420883715842af8cf1078211a421385790a76157c67e83c1084e4a7c0e584690af214ec29e810105720e9420d84e78f4a18ec31b862489870f042348101057215842af842709ce150c33d84c30af24a7c29e81cb1aca11043d244c38572150c33d84e7078211a408085610abe1d1439d8d651a8a130c21084418882106a2a1c427078211a42b0855f0a86356429d85790af61d141018d61152a10e46944543878211a408084270a8614ec271857928d61d14a9545438abe33f2273c6a3078211a415c855f084e1c1c2bc93a50a7a14ec69888310c6e2a84261c6a30cf620ac21c8d8e888311ec1d6804f0922139c27b84990902394220dc495092212047bb84f71ee10f062b0855b19ea11a408082b90ab2156c21383c1072e20bc233846f13a234043dc83df097e0efc36b85ad07ba1e940ef80d90e3e2a1420d8d1b0872339a20dc5590ab61b4439f8d1f0cf634721efc7b9083a108c1ee81d92cae16b21e0c55f0ab6342c23484270ea20f0438a870f083253b426443c1884e1d441df839308d204042ad83c113a21b5a1e0c469084e106c0ec87a507be057c3a883c10726049c08082b909863f1c220845f0eaa1fac2a181270572156c7be89d10b6e0e84017802c8987109c3a8841b098615640ed871f08d207643d283df02be0f041df839302020ae42ad89cd005a150c39c85f7262a54aa39cc73f0e72347468f867b1a02054425845438ab6339c58983a507524aaca868543245e2e2c54280ab1bce05ac6d149cd8ab6274220dc4270ea20efc1c984690202156c264870d0d32106c3d283dd13a216b220dc1d3083614323a8c4c7098a076438a842288d336642348750903f050c34a948488d32734213858108d20ae437e85610aba06f437c8cf3099207242bd81430a1e207c2a48cff19922e8c5958d691ad60c741a98377a7ea0dda67fccf3084e11a426481c9253e1d1438381d9139a0404a9587a4903f157440f4cf3939a109c2c087050e2a1a542bc93a5278e4a7c28781cb19fe1e946794cff88d2109c382929f0392))) (q (q (ReplayFast.packedGroup 6 0x4892607cefd181d3e4e1f992449aeb51c46ba829e8a031c7c2808e1c9f031bc4377871e995332a42ab4e79849a021a738d32108ad395e2078e429c3b19b423b4c2397ce0aa45e04a639f0219823b2ca631845112e60082ad178109367c6806301ce38747c9808509e600bc024844b1f7208047fa840101b204542078fd91cae39e4738808f07e602bc3b2876b049a1fc43f78eb70b0a0f5a7facfb9263e018c1e485910b3650c43124fd98ad6466a7dcc44b0ad638747dc919a9f8f0b241844fc58bb61a84a14444b80c657b42798f931c3a0e4c7e28fb91f8e0f242c8859d233645d4225874508d13f1eac3919a9f8b3874990919b1c3a4c847e282a72862417a7e2cfc52642312a7e2cbc11f73018ca5484f31f2638747c68aff1f723784ac394b49f730cac6bb8fab85920b0a7d3c42f17ed3e7e1a794fa9f33144c296852517493e5e06c844902293e4e70e8f818ba6413a7bcd3e10aa53dd629781ed279d3d7e7af907d007a455a7afc03b008642b27abc5db0d2a50a270ecf5f1eae0434a65917495ff2bfc94d8e1c9edf018ca594f6989f21b827b1ce791ce20fcc72bcf630482395a7b1d08304b241da7afcf5708921cfc7ef96391bc112ce28084b29eaf3d5c44391749eaf018c1c9873f1ebe19842e98fdf285203647ab4f5f8c6e573a7abcdad0c1a1cfc27995ed28f20454b2d8d9f039a19c45ad4f4f8406050a7a0c06309e53ce64a38925055624c216cc2d505b1298e53182ad17893cae304860b0e3d3ca649888990552249278ec1c903b250641c143bb8b220eea77ec64714e60ad452e4eef8d42505a235c46b05660ac45254a61949213645304eeb84e60a0253ac2b114e92b6631e85ad0c1e4a8a528ca5115b138fe13187fe99b31bbc25a4ca78de212d2642c7370d812de6304860f27692a6621a843908562a625b6cc8516f22db41a98ca696f30d345bc4acfa8e254645674ccd85620abc5484a7394e638fc5f44c2983961c1c9514acf8eb20a6a528ca51055e2c0a235ca49159e0ad456c415f88d6057c6cf4c198406045255acc29156a0acc1588a78956b2ad41578cd8954b2a946668c189dbf3b7c873849521e13b7e24b849924713b3ea388758999b0abc6664ebb85660ad45f54eaf96a62d5c2708ab69d3f50245694c5598aa2a421cfc3f9007a0e7a126ce79092a093474f8259223d3a7e8cf824d849a09048b44c5b98b630e41538ccc9d13155c2a984f7096139f604780ae9cf339e488b824d22b539e612c8241232939c6738825904824662738d15f049a446272fc5b726e135ce2d18d729caf093483f4e4f936e0acc4524e3f8566330271ec1cb053d38c612c87fe9c3b2bfc889824d229138162708ad295ff09648c44819817620624e6c9cd15fd376638287150cc10ece24183b29b870954198c5bb06613706901849523c936f606b829e9b5b036431b84490f49367e34a84c89b3307b428b85729b1f10d429690909b1b10e4a404d79a65200126bbc6a127a935ce13b92e49ad301546b44d7190da217a6b5ce792a3d35a612795449ac712dc23c4d618b8a556a6adc61509fa0f9a6acc40f2cb135162fa96409a8738549cc83e28fef59e43fb4d358b3a16542fb4d3389fa5842698cbcb081e4a5400880132a9e0f22695c6652a2534a62008dca99ff07acb1987dd10ca0ad4399963c99e74edc07c462982ae18a486b4bbf83d202ac7a44bbd861e0aac4354ba382ea0d440cc41b98a4606e25b2c25f259d2d8e2de865d0c4908b6142822c96b7159ca134b3f814e3cea599c66f05a92cbe2ca8624965b0ad421993b89657188cae44b2586a253ea0ddc4b51bb612c2096c11f1c9e161c74440ff808e04b207cc0f9037603fa590c36302ae1e3258fcb1b167e2c842158b2c96372cbc58d4b1d81d236b41258e6a955707441a34aa18e5205dc291878e953b144c1e88a9c953f1a6c1668308953b15cca2284f486770d349dd817506752a5619488dc939b273459989e38e860ca41bf49cd8d464c8475848dd8e8e0dfa46dc4311c7522c636c944c910f0804a6548318e8e3fd2415c32306f90d762d9835c903f573497786608fd34bfc75547a9848609148184767a03a45ba3abc6970d811d568f6909507f2480a3a8c8dd11b600b23a6c1252ccd1ce62da82188da318341f34473854611ca268c3f907e63e7a21fc5b327d90e3623f8495218d02b601d92c10ece02b215cc38d0572350c2698b248573134415c438d963a34d426c8d3a858316842cc85f884d7169c2cc8624845716942cb86248453084cb0f42258d2e0c120bec44527f9022e2078fde81033d3c77e836906da08a4368860f04fe09f4702822b1cfa00ec36880e90482085c3c9879b0f3a1dec3b4826b1e5205f4040818b03263dd408c836d06d2557c7b1838d103212947c08f6f0b72199c092808b2ccd020673e803b06da0da4368955f1ec6023c05680e701da02046e0420b8b8e17aa0bec36d06d21b44aaf8f63011e0e34074820b039a0dac1b38e3d02fa063408e80ad0e9a0aa41128b6484d70da41b5952f05ae3dbc7c08e671c7908ae77e82290da209fc70282e11cfa00ec7a0822b1e520afc16d422b86d20daca9795751ede3e043318481087d08a677e80e91cfa09047a7836906da0d9c1358edf2abe183c13f8f6304fa38141c6808f045608a47a08371177d) (ReplayFast.packedGroup 6 0x1d444f589e103ce05dc3178eb312ad1f3e2a387ce8c53506c3828393072e131c0e4929f084e1a24632907f05ea05541c282f10f821f5c3e2880f0faa07641ca8715084a0744386850d0a1e18a447388f70812237a314c393072a10941cb850d03ce18bc314882b111a4c844d5482b94123aac517462f82b2223466b834d27ae26a2314c96512b22574204c3d126550e161c9839718ca25ba17ac30b0709034617a8393072e131c0ec839528361c5421281d10e1a143463284e1123225fc4f78a2513fe079c0bb836321ae157431487c5019603443ea88bb12be3a6c9ec899e85eb0e4c1cb84c703b20e54a0d8715084a0744386850d02aa1a2483f8c65096e00ac01080270032239c46688f311be231c4758751085207b40bb872d07a215cc54e8849108a1bec3e188091b6a0bd47558409062a18ba3e7c9c70f0323643b8d07f09be27623b6c245048240ba3a1c1d70e3d1c8e2dd92908e431a5c18142c7824a0cbc163929326590e161c288d486e7009c00c83728d9b04bc9da468b8e860dfa282c2c906060c043868aaa88cb1c3438186bc86c32bfc8be432787260e5431b8445083905660ac81b7135505664d5850502b20d841939421120d0c9e171868b064e143c84186cd03de11944868923123a1c9447d80730f9e1db4194891e88cb0c9c287963f03de0b8c84180210b3e0e4c1cb932126de44643828707047a3c7414f84cd018e274c48a857310961dc423284e1147d1196232893f09aa252a232c1ef00e61192366c3270a1e420c463963f11be23bc479862b264223ac46482b30d991a2e39093870d16231a390c73d0042167c1c181cb2ca11a2e193850f21061cf43c0838286c305644d58505064e143c34587210e7a0d8484183231fb21e041c2472187260e5c3918c6506463f64390891d143a58fc26c8a3e8e43420c390890d13f658fc26c8a048e431c843e7933b11f51f3e21980cb03de01cc15980fd0f9e1f463b8884b0ae51c86390872526ce248a3e7c76d120e58fc9918a368f0307bc0fe8205121a23ec48c891d019601cc48a87310f0215ca391c1ef210623fc4bb898903fa58fc4c28723125601cc3b6941f13051db606584330c560acc2f293928d171a2c46646cd8bca3d4a345c159118e20ac4d5440585fe08f21b0d38711fd05664d58505064e101434586cd07260e5c9908159131228ec63284d71445056684187cf06a205644bb8fd926a624ec5018073056640ca0acc7cf02ea0d8499081e90ac2032cadc897f02b23f643ad894514661db4039843308c91f3e990943703d2420c4cc8969133e032c7ec8431125e268ca318e3a8f030acc9c546cd8d1650dc19381e90a1e420c010859f072a0e5c171836302ae4c8436687811332267c2b080cb086238ec422875b02e605dc4cd850d0e061c3c1c1823d1c791e062879083138a05d40ab836303d21584065875b038a1e043e78ba327fe029cac446cd83d228244d48a3b0ac2032c0ba8b2110a24c6c2708a43152a2912345c32721061a2c06588de8d17420c3469437064e07a4287868b11ee233446886cb06a205d49908fd906460dfc47588ef0e0a517c98d468ba1061a34a1b868b02ea2342346c56111bd1a2e841868b10a2237c47b932111b623aa345c36305c650dc0f485a90042165c2d2859f07260e5c3e8878d02aa056c11e88f711a2238c9ff84cd04d21c5414d44058c42062c0138019018a26ac202850482b30e4c1cb815702b225fc6328a1a880b1cf41c181c7286e4c84193850f21060e441c98395072e114c3458fe1015642e485790bb2182423c37790c50a1a1994244840514060acc49d4405815607a406583d1080a28a451288e70e6203dc7e184d71ad51a2e0f4802b0042009c00c8393072e27cc4f089ef132a1d442b080cb263605d426b885113ce2c846328972864f0c9c99088ba864f143c4598897064e22fca1b88a30d9a1a2c0f68621296e2312345d08311550c9e459889703da420c457850f0c561cc42178573109a1a2c4608743210622bc2b08393072e50dc45183610d9a215434483270706227c0e4868f099a22d2345c7310a1e22cc44b81ed210622bc2178573109a18ac2b08393072e50dc45183610d9a2154346868b113e319445a46cd872a0e5c36286cb0d9a231445b873d28d21432459d63f2b562302415c1fd105514164d585050ebe22ec44984dd127222ca282c9ab222e141288cd119146e1cc451f51198e561cb451944ad87220e5c0a784ac870307f41c05117a70e508411545059356009c00c80c50a0924e61c8839709552456218843b140514168418391072a24e488b85050c424c842298fe1122a02ac85d939f218514161ca83970a09445e11587470c7250dc1b685a9004216942cf941f11ba071c0e581cf28e64aa437096549fc310dc21689fe9273242c49c802b0042009c1c88019072e4d4c3a880731fc212ac0a94915872a2434485891929b22452878c2c905b541de29f9076a107190c1c9839501c6109283fc695283541f631b841ca0ef0604a39505f89c2135c82f8a130d2a282a809c393072e055c0ac9012a0bf135ca0d8a0aa09f038c950501d8592089280dc3f313c9404e4bc8c6514150c9e193837e836305ec0a281b09feb10d48484fd9864623727dcd22528e13bf63a2919a9cf339e404380d700c635d40428047208e)) (q (ReplayFast.packedGroup 6 0xac1c88019072e282c0a9813b20d243dc23e90f48043003c49c82f0801f00844e5880f13a6003c06894f3064e00844e5802700320dcc062818b20ee273c4e1868f024a2712068c02101a2272a092c395072e116c1e88125092e43fa010c02103161f3c11542c787d6471a010c22b001e506c38280270032031498c89ab07260e5c26381c918ca41fc17a81d902aa1c541c280a7253e53cc084878100424f5cb2e87c50f0a143c34784ed132100861c9839718ca00842cf823f20fe36241958789239e40c48b78253126908ae83f95d311b1083e33582c683cf137426d415981b21092067c7292c69003e00780cf13a5003e407800e819f033c007412587220e4c1ca83971155033e06882f1138614ec23d94f3064e273c34789c5114e0f4405580ce81a30bc42a3822a819f0e4c1ca8397216e12e485e400f801e270a066d05f1419003e1c989cb28361c541ca8397098e076421281d10e1a14341c2836302aa41fc63280d10a1e0e1c1c880cd019e446409286290d1a062c0f3855302b228dc5158a05147e10d46cc83d1108a3d7c419800e82b3062c1ca83970a1a0afc27089ff146618ac9a395dc824b41fc31840cf819a272c067822b2766151c4638771121d033e4e580cd01a20afc0678771080e272c06882bf019a033c3b8941b0e0a0e4c1cb84c703924a7c0ec81550e2a0e1483f850f024a083c0f3842706c60e1c1c8839507a23d7c0078839107a20343f0942302b20c5c317895482b329144b18a3f0f160d4c0ac40cf8726506c38a8395072e131c0ec842503a21c34286838506c61a2483f850f11e6239c46f88ef0e5618ac41a834711a103361c989cb28361c541ca8397098e076421281d10e1a14341c2836303920554382907f18ca0344287882b019a4a7ca7984270f0213c447088e711be224c2a381e9019d13c64e58393072e131c0e480cd0f02506c382929f084e53cc068882b070a0d8c0ec81550e2a41fc632850f03ce049410780cf080f151c4e3420f87260e5c26381d1072a506c386850d139d033e1c8839507a23d7c06741258726506c38a8395072e131c0ec84251389033e0bb855d070e003c41c883d101a1f843c694230196226c46094ad0c5d033606889cb1056062c1c9941b0e2a0e541cb84c703b210940e8870d0a1a0e141b1815520fe143c1c383910aa211ec34681e7019a28dc5158a0508520f447af800f107220cc4068845284615cc4b1873502b103360aa8391072a138451289ff07a23d7c0668427085a51e445d40cd82ee15740f38363070e003c41b8839107a1f0c406878d297e508c065822112be4d8445d400f82ee083c44184f10df60494a8b8407104e0334067800e8d1b083c1c38391072a23ac47988e711be1a3439681ed02ee10a41e88d991ebe2114419875b09e2033406781250ea6545a415d07f0f9e18a4318c77111d6136e26d88f28c530e4ca0d8715072a0e5c26381d9084a0744386850d070a0d8c0aa868920fe143c31488eb118e238447988e711be1a34396854d08520f4447b86c929d61f1442a863111960564188965c8c530e4c1cb84c7057e18a42708919141a07240e894ae8c530e4ca0d8715072a0e5c26381d9084a0744386850d20fe143c51b891f14562814314884510663a6c1a389a48f9f1e04347c82b138d065e1f9924681a303444e581970d1e22bc0cb868f0f9e214426b88e1032e1a3c42687ce90a32834426c14f26b11f3e48c84d7118d1a3e41582f191b2134c4e34197832e0bc426c88d885e303444e5419781a20e54428819714421d041788a0b0a8e14ec4f38a23142e1a3c3e789fb07a21e2c8518a1d015653cc45a47cfa1064b84193895b116a3c0c50e468f86a622fa178c47b031600ac1c88019072e054c96c419790a2062c0cb87cf109a26ac0f5835305e2062c015801902a60b821c6c38d2162120485a42f1805600640a989ab07220e5c17892d914250bc6185832511462854470893d12f21884809868f05e228443e082b10fae576a451c391072e4b62426d3230652284c26988f28f9f065c42885470f9e05644d593230e920814426832913ea258ca0f9319147e3c0c460484d865229123e7c35313b9065e42887cf109a228c1f988b713ea14ec2a38391072e12c409c8197117f52ac4d5419793d605dc4fc86c90a1e07ac3948196916f228c45b901b0f9d22de1cb847f092a4932459d05f11c122be26784d311d522ae92a84b924a1228e1c88393072e48cc25c922c90a321444e9489f88722efa44bc62d05563fd2428c0d1109121361c98397214212e485348499396203e26b88d88f9f0e4c1ca8397247612e492040d181a241fc4ec462989ba07cc82f854d13ea291421494da81a30e4c1cb84c70392074431487cf09c2136c47080d1295e231a068c50f031603423e7c62907260e5c26381c903a2143c47584df141a52bc0684629a8361a241c9839718ca41fc38284c703920bd40aa838505e21f143ea81d9072a1c5421281d10e1a143428787cf0c52203c41585551092238447388f711be3a6c33d83d11fd62342424c4df138d20ae2a48906901f20ac4078549121520ae0158021004e00643a8480f89be2792314d41b0e0a0e4c1cb84c703921a24632907f05ea05541c282f10f821f5c3e281d1072a1c3428681d90e2a18a41c98395084a00ac01080270032) (ReplayFast.packedGroup 6 0x56ec06088f889eb0de49d895de880f1ca41a58173080e1ba2217c4351211101e01082130d9624b44ce890105464ebc14083758182264c21b88a0869705cc06380210316269c4ed8375069606fc0ba898b125a267421782a30a5e1f5c98184070df60a4411184ef8452259a203c72100410d2e06381730316269c4ed837506961f7c4428407085f008439481eb1cb60a8cadd892d1286029ca674407931626d43658727080d0d2e3c280c702e6062c4d389db06ea084c1a589b52b8e3cea1a5c785042a0d2c4ce852f0ef213ba1a5c7850696008415195bb167e250a1a5c34b0a5e14dc4f6437584d6062ca7983968697396c3ec887103731ca47cf4173818e008410a821306960d141a1842f0d8a05cc0e3817f037226fc4a68987145a2484151830d03d6088c1ba85f909ea14844fb45f9804220e441e87b10fc24e5c97195db140e28e4a1c8a4086eb06e44a6842f130e0cb40108223018e26fc15182150422084c3d3917083730854109834302fe10bc19680c7004208440dc83750bf2088c3f48903054656ec41587a7a22245ac8b6932d0f561e9c3de8793101a45fa415c02105460d2c1118211101f37c48bb480da53221ea3f4c021018e0854109834302fe06e41ba842f0bf2088c1a583531366148c140834b136600841088df10fd2465c8bd82a5054e22944db8dad135a0f444d747e98b32169c312855329e6564a2d5c00f0b5616642d385a1162117e64b5835311f90dd6498835311f106e606380210bf20dd411181b88bf30854109834302fe0d14362842f069600844b5897b125223f415181eb0a464fea1bac0c706ea06e610a8213068605fc1a58931128223e439481eb03710dd6063834b042a084c1a286c5068605fc0e38703004217e4481891305461ca418683750fb221c4374850f0a2a15f448b45f9801e08441098215068605fc0e983450e1e1b141a580c7004216ac2cc85a70b4217e48c98721136626b431285531622463c1e889af088a1e923b8d32d262e089a390c2a303d64fea2fcc34b0a6e148c4f440c78d1e031a217c2150422084c1a283430e1a4ce2063c7212c3a10bc2cc85a1018e0bac2fc41fd83fa50b2390c42f26421c840108899128e253415681f70c5a10ec84887678a5624da390c8b9128623a4039842f05d628d44a1801f002e28c403f88e90582084401082150bca13648148a19044635dc4be442f8e8e4dbc1cb402192a608441098fcb00410bae10a832905b508a62d582150b32169c10885a11aee08a41928874845308541088d770b5616642d385a10e4221d2063c21112a1008601089530ee21d9c40684528043254c4078021281e10bc4158431101a22f2010c7e912a60084a078898804300843f489530422084c33982990e0e072c1c189308043203c0fb855b12a61dc41088213045220d441b80210ce60a6438a8627018e52241758974906f254c1148835056a085410991bd065e469241ac80d13a908a64a9880f0452085410882130ce64c2414c870f29722682415c7710422084c9848a0084530ad43b88229132e56ec0538f44901f1d9c3f4894285d70d8c10a821104260ad439981f5237a46948bc833505d30cdc17482eb26912036108821326111fa64a9821104264c244a98771281e20343f4842f117a10c450047e992a6084c108829903964f4416094cb101a254c33987152912084c1088299018e503c3f488bd136e26041578735061a4be403896348fd3254ca0787e90562393a3f4c21112a6084c00b87e8901b254ca0787670422084c00b8a3111720acc21787e9a6fe4be23e7c9b511a6135c4d8442f8ece254c3b887cf085e22e23e7c76712a61dc421d843313f91f1648b834d133910be21788ac8f1b14bc9d7464d8c9a4ea47964229842a084c1a1834503a61c3c114478b83ea00823c4c34f2c311e0618c96368ee3038c32182288ecf254ca078673042251c410993090532072c38394c48373084c14080a703711d6e36986f28deb10d429693ae8ddb0304add46eb84261a3cac982808dbb08448b8468fa63e50c4135468d83de01cc0b8434b830e0d2a335c21504264002318c931124a251c49688f9069a3b92317c735055e58d2314c6ed0dea1baa2d4c00f165516967678fca8883003c220459f8baa4d3a003c667000e1a0a2cbc0d92a4914960d5850d81364f72283cd1f2a422e2a278c5c70b6a091c2f644ed8b7616cc89b40498092020a26dc4db2c0247dc1f591e889b747d48ff83f123c912b600786d90dba596a24bc4950902497a235c491091e11f4931438f871e4d9222dd0a52492063c875434b842a084c36f834a880f14bc3744397ab2656ea1cac50d0a0e1b4c2ab412d831a04b21c9caa51d7629d452f439194e6333460743878e662cd21c2c46b14a10dce2de8624868f07dc193c43b1e910c5e292879085eb18b43f495d485e356749ec422b8f521d9a0f3c70f0de504ee2f186be824b1a5c18340d1a4364272066c70d0de500ae1859322803307ec06095f2801f0e441cb800f0056006425588b2803300ac00c907f03cd00ae1c983970032131c0e4800f28361c142be907f072223ac51b84df09560332013c2b10f2100863158b2c8033003c2d485970b4a167c424802111c6286c00c94e1095a288426f8a0a8033003c1c883970956008448885a50b3e165c2d488e3001e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd400f8155004a0d94174824d136e260476982ed084e4f24518424d82aa009401083272682109c21c93c913d908a610a8213004a40040aa89930332228400f80210c4226849c3862d055a10e4b0d898a803f007c0ccc6ed02a905f621b8316803f00943108155004a4e1c00f407f8e620d1a014d3b31369007e01082832b220664014824d003e084400b817d126201fc4a8417d82aa00949d98215042640040be8229058105f610a8213004a4004010817d133a228449680c9259905f6399802102fa088c4a1889903f256ec053832685830084108897d12ce2274494817d019210ec12889b90c5d06660aa8025276608541099001004226844a3817d044608a44c04029804a093410a82132002008401489a1136e22f41548215042646fc19791a88053055401293b3049a00840cc82ab005106664da88d309c21f3c4dd86950d8500a60aa8025276600a410a8213200246fc8d4832f0452262c4b388cf061e0662126c155042a009401082830bc60b0416f82db029e0c2c1929591276600a41268199136a2294498929d12d5093651888ed141d0666010862d274105564828397049a06641a5868f004a055439d82150426400401082832b76029c4968f391262251c31881750e66109c3c7850f0afd09360cc868f004a08541099001125a0d344984199ab7605541a580250e7608440b995c512a105ce2cc85a10bf50556375834b02aa0dd44da4155842a084c012900103321f140aa834d02e5055610a8213004a40040cc87c50e6a101c2ad834b02aa093401083650422240448d842f065e0ccc31682ab22da1804173886a82ab00940aa862107590556175897d136a0c8c0aa43ad85d61bac1bac37512610bae175822911f90bae10a8213004a40040cc834d09dd0666012822907ca066447e86eb0c4225ac010898105561bd44b8419987ca085410980252002066448082eb0dd6262a175c2150426009480080210696268415586f51325066610a821105d64604126833507ca13d420380250c420e5cadd80e70d1e029c2d58903075a26dc0cc93010c7516ae4d6868f115113d617586dd00420aac151834b128d0bae12683e5080e031c01082890516156c0128365066a0ba431082ea880f07e40fb81ed12061a3c44a42eb8e6a1cb439889b705d628f21f2c229049a08541098025200200841b28211133a245c4be8175018e0e5c347834b136a28c477281eb0e6618b4155810122e20a2417443ad920614b44d643758042240c4db89ad03da18b41538d8e8697188401242ed8ab600841b2821504221cd49d887df0fae07141ba8852849b0094126931f072d09360128021050618841268903126226d44db89ad03da253c3168d8e849b009410986212b76029c126802104220d2c17681f9069a246c48485f911f218b421a912122d6090c435434b849a00841418213122e53d41a691a285db009401085990426005c8d182ab123627c4a4a852d144e46c42a091b3141e0eb424a91ac849b08541098025200224044ce821504260094800898b02e707b410a8213004a4004010862113262684296889682ab085416d40c7804208541088213235646e41429180810704047aa4025818e008400f8213002e05cc01280831262262cadd8155134e030445282a502fa09341979121048a01fc816424d842a007c00b912700fe1db20bec2150422084c8b5832f22d90556add80c712620f3c0108283003e08440aa82a7054a26dc4528dad135e05f488a825720420934433918d080646420bec02104260a14120912282ab56ec06389310b4e08444de89ad16c64e14abc91d8810700941e78173018e00842d3821102aa0a8c04195bb018209ac4d38dad22e244ac4de824516c640cc8ec93851fbe474c8ea83eb0806277a041c15502e60084151808313b60d3c4c74083803e084400b917122560914041903282ab05cc063802106ca0a0c10a82110426253449686e90e5205f4794889922e23bec8d191b9019207d43c4828b066a1f7c3eb81c529fe05541768689061224a20bed5bb014e1ca4060893711f207aca6a4029abc226d40f988d2804b05cc063834b0052009448180c71262008437688a5054a08440be4025818e08442fc8025134e1ba4376817dab7609acb0e89510cba36742d5880f2262091481b4025818e17e401285a702fa080c8eb83e5287209aa0bec0c70bf256ec8eb95731be2564c135853f02f90dd63448fd480530d2c0b980c7005213d42fc837514720d3c4ce437589ea1ba41ba8735018e269c01086ed080e14ac46180c9086e1e0447a440793ee0d3c4c9437589ea031c4d382130dda0a0439a81f90042029c203834f06ea511c45044078042230c4fb80c9080d1ba64a6834f125913d606389a7042624c44df89b50e4e1c841408021018213d415288a480530d2c0638021005224c44df8903136a1c8437482a52b76030445247218a5626b2374c0c7137e1c9c109828109eb008405380c1135a229406481f7080f10dca49857280530d2c0148921147256ec0538735004203044fb88c3086e3b4a014c0c7069617e401082110e5213d43ef87d90ee621c420386e92b76029c39080c1005222e406481f501ea45c4122912a80530084014801f004a005c0fc852b1152032407a80730ea11c8648b852b12111ba63b389428bf3008414182a31e52) (ReplayFast.packedGroup 6 0x16602c8ffa84e336c42dc847b00f2046c25484a31b56375401f8665023e21b423184b91b9221e4138866907a61aac2f5941c90db11ec03c811b0ac61594413881d0efa21b495b8f951291226e03c811b0ae20b5c79b489780f2046c74c85711c591c4603c811b07d21c447c28e6108fe15c47e7471187d201e408d8495090239042b88f7282231c2438b845d02221ae444a445d8ac6159c0e7d5f7099e13745874111912e07840e788950222029c22e810f0ac61c445428b1300e62ffa388c0790ace1c44076879111330ca4447ccb109ae2bf2388c5671135117605381e10ac6159c0e784271139044645388a100ae07842b181cf0ad21c444478427080611740888eac911f223c2b1856911324e147b6844f1e02039c98e48999c122264709445d8aca15a49c2845c914f158c2b385691079223e6f793851d011c4644a86a3006e1c44754885d26651c4601b8399112a1a8c19882570ace1594793888f0cce199438848a58ac6159c451cd0119fa135c58648a184e23a1c4508f61114609c424a8f9c91470cc412b8f06914309c42df889925563e2c0f085630ace073c706889d822203bc542889b9502135c526489983c2158c0e78569270a400a25dc035048a12ea44bc7090ac6159c38b86bd296922562b185672969224e6e293331bc9223e78093331e4d22167c88edc910700f41d048819d4a3e3a43fc03b2a251a162dc868490bb1994333885d1d3121de2b385651e623a947d2485d9f2239ca388c7111de9215642a8b9090b3135c68846a9863631ea2f5c2210d52094c6d845a79e623cd42018f2e8a4f00fc82d41d78ac6159c408407980f2143c0e781d70a4e357c2d340798bd601e2388cea51e2d146e9c286b88a23304c28a8c0a80f301e42b185650a22351c6a8851b1a7117ae28785278e221c2437945118bd6149c2888d4a8bd734f428a8d368b4f01e42b185650a5235446a38523172d14a62948b9d0a2a2e52294c5170a5e352a116c22d0a5257a2116cb950a222e4a03cce9500f2158c2b4822d07da0fc443b8e95045a01e42b18569089a0fd41f6887e845b01e42b18569045a3d9c1fb8858845b01e42b18569089a3e8c7f783fb1c1d01e6440871b0e12198411685690aca169c1f0856300f23d747b34079845a15a42b285a707c23c34440866907a6191c2b183fd0b66383c22780e70212373c01b82650bd621743b0807900aa015c0ee4881845a15a42b285a707c222049c28f6707ee19747d148819c1e19741fd8fa2845b0fb41fa83f1045a1974440422d87e20fd41f686690ac615a44418e091eda113c7408f0102123714073822d04fe3b82116c03510862d943c9822d03b9220e2b185691fde3d7470948819eda21fe7f78e128b4f166c2d385a30ecd139602b84e4845b1e7c11648758d261a443b3485f88ee13f636786f2896713f4259464d86361794326459996521662204c1770aba032c956840890ab55f45b948539b4a2aec1a78abc90a314ac973484d85520abc5e248499f1a36e241eccf5105333c426b8b0a89cb12e40b5811f09ca20a43a7881d2a8d20e608f848b08c520de6d382d4906b1c946c6482d8d2a1af2415c467098d01ae0358d48902b02ac97a4187830e1b7c43f446d88da12aa407c0e100590226233948d0a820222406cf8d254a596220cc60d0b82174c94a801100260f241e583e708321ec436b92b90e3e17dc39b85588b4316e412e885f2a1e0862037c5a10baa174c037802c8fd314ec2be81c9291917c62958ff48bdf17542fd45838be2160c2f745d78bae565a007c00f15b11f8600794748f9f003c6a247c5801e35ca07fc00f01fd1ef600795a68f73003c58843c1801e0f0236bc00f0dad1ec6007881488d3003c23447ab801e58823d4c00f2c251e9e00796408f13003cb214779801e4f9a3b6c00f2cb51d9e00793e48ea3003cad24743801e1ee2396c00f1af51c860078f7a81a7003c06946f5801e531a31ec00f0c791bb60078f4c8dd7003ca2946e9801e4f8a36ec00f15d51a3e00792e48d13003c7bf463b801e223a318c00f262918be00792fc8c53003c9464613801e4a3a016c00f005916b600785ac8c030d4c44693f30c5117e633884f908f116ae333951289ab275c4e884d5139116660748ea104a239d22bfc70f0cc113d60ea8742833316540cc44978922125a204c51f081113be1a98aa0887f09043d4442f87e620b2203c04311010f9604c861282ab1a440aa43ad8d3205521cbc32520390dd650f8b1c86cb00ec43d434b8b7610fa1a3c1f52c650cde0808e4a866b0404788433382023daa197c1011ba10c9e0808fba85db04047db42eb82023cca174c1011e8d0b9e0808ee685830404748428b82023842144c1011f41093e0808fb2849b04047df4229801e0a0c010936880b3157402c40f783ee03da0ccc59d299905ee12f945682ab1674a1540c78a6635f2014c17b2b1d009611591112252093c805401f869606640aa8025270e007c010802905520ab44db4029ab36008200fc21302aa0a0400f8025004208448d19171051600a445e88a51152031c9dc8427086a4f2445c40c782aa00940fc93b3117100a60aa8025018e07dc0fa8028818f084400f91710426468c0638efb014e05540128229049a1cc43998028849b055401289b70e6a4ecc518422980420a2411483370516)) (q (ReplayFast.packedGroup 6 0xf2234dc69f0d3616b244ac6150231224e30785ac911f223c65a4885839a077c08b4881822e077cafd46bb8f4e1aea43bd0a501e203b48264551803e074c0e58789035910162ee8404872b0e542a847e7994a1f9c91843b9844203a40888629077106a600e87aa834706a40d1811090db4e64229483986e22f9a404c39d05bd059e0b381108b071e5442d86ab0b051f9e652924907e248fa3f1c5f70f771e9c09446ed803e1bb23a6c47b1d611c7ead18a888ddb1bb41a4471b873a0b6a09fc12b0059045609f94f8801b063c006879a807307340ef8114801b00e43bd876900191c5e09283070ba217da388c5b91d811c2654082a919611bf630984c68dd700ec73e468985620a9c620467fa28e472412091868493092412a911a8cdf299c53882a314b519b601d85aa8cd30d0413e463186d212b408c45eb830600b22f3d08923ca0fbc8f145d79fde17046c845b39b4e54ca02ec88900b9169e6008a5b17fe22247d3427b8f62530a0c2c27b030a500a2c4c65d0db515c639d93ea8ad301a403281108acf0284088406b8c760dca000c00100d5159600085d68833000420c456380023caa280c0010a0114a60008e1c89d700047c044cf80022cca261c00109851176000955887d30004b2743d7800253721e9c0010cd90ee60009278876b0004a3b43b18002597a1d5c0011b2509b6000826c873b0004337439b80025282098c00102610b1600086ea84e300049ad41e380024d2a0f0c0011d990776000868883af00049884129800218c208ec0012571046e00081288233000438f41118002078a05ac30b1a4e37d44b0409983d60d34624935e80f3000433680b480b31e9c35e4041976614a2000c0790ad20444020805900023f7c2f581d707f200f42b28e8301323a1c44b8e8d073a12e404784030fca1d3c3f883b50b120f5a03cc5eb0b76075c02c83f9007a559a02cc0410bd6016403c8ec31bd101e602081d70bd6350403c8e4907d644740208e2c80f301e408d85650ac611ec5584099808217ac23f889680b301642f385eb013216dc75440998bd60264334804103ba0e6c3f58861112e3aa4332867e813315a40888fdf1a82011402081d70bd61c6c08e859f03f20b8c0ee8e871d1a38b444b839b08061f9408c87f10e9a555c7398e69025602643d5411d8ad204447ef8e651d0e35040eb85eb03ba3a341cd92c70cf901666f781d70bd615942b48e831c1e0fac76840419d2a17ac02c8569022209c47ef81d71f623e741f585eb023a122c020839d0fca20743f8874f03ae12e420183b91071047602c81e100b20eac2f58fcf1f223cfc08e87e50fc5047608e81d700b215a408882711fbe3e74201874f02321fc433e83b91dae0ec416243b98b1a162c1dc43b185c6167a1d5c1d70bd60fac0f0405983ae17ac1d583b107d63a5402c8876876317ac2db804109420e843f7879d0fca0ec402c82271ce50ec63f8874f0ad204441388fdf03ae159c2b28215057e3a947c78e830b7a21dc1e9867d07623b2c307859f0baa0b342d643d383ae109c2b3856510ee555c2d38403110101662f585b7008212841d087eb10c21f9408c87ef0cce397c08e84eb2b420d8c02c43b987ae00241dc43ab8bd616dc02084a107421f9440e866517aa0eac41c43b1910a3ba20f0c5650ad23a0c7d841dd83ae17ac1f585650ad23a0c74641d78222159c2b281dd03c212e40eb83b107a623c423c859d0b2a19742fd43d38dfa17ac2b18e19007a0f4c72983e9099e57d21f4c5eb0e121c5c7e788950d461af4999866711350f4e2f5839907d204e425888a4876307740f084b91f6a07842f58079023615c47c88fc11e6a39343338e5f07571364ad041d783c217ac1cc811100f2046c334845d0f7615c438883b11d6a1f9c42d81d707a618841d541d780f2046c3dd857107621c2438b86b90bd619a42d981e10ac6075a3ddc45d0bd607740f084b9073201e408d87090ac6159c38b8e990f7606ac35c84b110211eee2f580790236158c2b287bb0aa111760ee81e1097201e408d8271076200042b88e1884e317ac22e86690bce3aa435582708bcf1c4c2f541d7a66a075a1e9c5eb07320fa402085b307a6044403c811b0ac615941d585530c8e062c2f384d91af10776404866903ba224c22e886c91273fc4088486d9d0e17ac1238330901304442b48fdf1f1615a42b1865d08991bf637e811083c3158c2b38d0b0ace158ca5a87090e2e078435e41f980c24f320f0c325112621b408887090ace1c5c35c859f113201e438d81e10ace1cd40fc8573108a0a7c4049423188d224e2b3856919e121e61a992e690db21b42b38ce290db159c2b283d11a1117ae2f5948b022117ae08887090ac6159c38b85650ad237847b094b50d7a1ae404388f1064a167c75e88790bd62c3c5768ad10972088c7b9886d15c121e638487170ace158ca5a86b902221af4192859f1d7a23c404385691bc23d842b28d0b18ea2ffc25c82231ee6312c436c47926c221762ce85950bf517ae192871b03c2159c26b8bfb18e6088c14f8c4682231c5c088830b0e121af444a427190ba56820ebcbd51f6a3e447e08e5f1e6904460888de504e2075c6d584991149075e1388079023615c46ea86650902075c2f580792a7e046a2f5cdb11b8a010c44941d78d46075a138cdb108f6379413887131b89) (ReplayFast.packedGroup 6 0x5612020c6bd008220c444880410f72197445992ef003e196c30f861b0d7a02fc05c8a631c6655cc719893f2a520924121827b026a20f41f588a9230a09048e3485384fe4e6a206c31910a6103247cc92f17fe4b9c5f346bd8f72186c020801f0d79236e49f919a8d7b1cfc35e48b38f72197432d861f0c36007c02086bd28f2242243ac65b0c361af2124c24923851ee63dc88b28fcf2d2c602835317cd1ee63f387b9273a540443a48d7922632aa464cbef2ba122668e491c307f242123dcc89911651cbe3dc872e9167010405a87e7233522663f38041106222649b082d9a69e16744788d7f008e0b6244cd5010fce21d60208361233513a62748b06881b0c642068afa905322cc56e47e780821afa3dccbb906a60d345f2472f96b22d1c5a446758a6614dc6c142d185a20d12318c53703d60dde39483768b2f1cbc04c45019a3e339c5c591f9196a223429b94410335010631087b90cea165c9c285f50d6a17cc06080a70e7e53cc020865d0cae007ca1885010c621d9cab98b6b10520b5c43a8885023a1b5c2a987e690eb007c0a988750fcf1f9c67348758aa6129433bc6d70ced20a63da88088f73165c39f94f30082186c30f86750be61ad432e8657022600e42eb95ed02321db422086d707a6154c255815325b2340233ac6750b2d1ea600f88ca8ceb187c30d94f300821cfc33a88cb042225444a146758e7e187c30d95ed119518ce1a68c968083188402045f997ce30d41118c62871315ac5d583888b3f17e425a40418082165ea18832a8083007c020440d869a23e21f2d52f05bd0ebe295852f17010a1e295852d16fd05563d4954a8083055432e804082ab1cfc43a86b88083140402095ed293a51ecb1388d709ae2722020d4310b2e1404414873f0b3e11043dc81130ad6502cab180b92a3217d436e86390c661c3c31386b528a251ec44c890b02aa132465493e1075e2ce433a8b3d008210341f288db236e0a1c8ff48298e7e167c28085970f721ad42f9888503ae1d9c338942511311ee69c1881f12a250c45f345978b2e14047ef94a90b3e186c48588988ddb24dc92b88c88b3f167c089888528a21bb432b80b08ddb0304280873f061619842f986b504fe4e6c376801f0f721d9c1e994248b3f1404af684410b2e3f7c2cf93610cae20a2485c5f504f6589c05f947890531ad42f985010e7e0c2c31887670f725094b1381db07a51ee641487b910b3242c58447b9885221642b587b912052166560852b10b11ee61b792e70f2221541518c308b2f1cfc3dc45018e7e36b471986370b2e1834330928b039a17cc35a811d128a007c2804945a95257b436b83e687132b0426e83889143228408c4941a27a45848ae9125041e454249fc22b225240341259112887f18e4ae6422b845610fc12b8255203d19fe3d386c2849345041209182848719fc1248242927b15a411d493b9d1212d249cd12b1da2474a486d11d2385165e7cb8e331e82165a3dcc0b10cc118560a2814b0059140636b86150f720f9c9768671003648bc6cf83ca82a7011c478815283c703a40f144b3823214041e984b3121921264248d768c0f181c57e831b162d24de92d9257216524d68d191d323b245c48ea809323ad24c67e3832a8807100c8eb492f980a2ffc2978b4a88eb0b7c23a92d8925b485481f913f16ca485a16cc32b05b124ae16f94a505a924a68bd91ff234e47dc8f4809323e513a65f9831318d906be27481ae924b2b5c5f6830f17a10fb61fd83ed07ee42b20b3c27102cd248e4a895848a3b08b46a38d390a3a2e5a116cf9904592486290851719cd02d605a94c8923f112447f490f97ea243c621491d87d2595c2d6469d8d3a178248dcc1115a613646044919a1160fcc8f7491786560d8248ac7a70c61244e6218bf508e631ba121d13322f2090c8e44075806a01d2221c34503110e7e1cf83f908852446314832a89ff0c7c18c8b7c87c7026c27f83e28f1f0b5c18446a58e5e1e3a303c31f063232e2049c3eb0c0e024c20186a50cf9243e1118c6e921b1854370490b89ae338a35ec7cf0d792426a5a88d10bf9241e5a08b00920b1a5c19286c092072ffc56884d717f524066bb96591b7123fea5a954d2cb235da47ec2391dc608da188cbd717e60c4461548fb99ce33b45c0852f19ce4ebc65545f98bf212c247cc853158d23de89594fd23a523d619f84ce8a0f010428348f38bce0fe41f5908c81a7034c7c348ef9612339c2708cea91db32546278d170f0e33e2475ce291a7523a61ce876c91cf521c95448e38d360c22470d5bf0aa5237e5f086cb184d236e61d94d9186d236610083672aa1235604d842491a70f4c25848d18ba6595a467c71903b6132a466c1490059232e3d386b891930fac85f48c7839a077c08748c592a2466a2bfc7030afd06be0fd81ae9187042c081811091831a6c08c48bf816222f61b6829b2546019445641a9803606a245dc7452a9922e639b83b0916f0a0c010836d02320a7c34d85dd047922d631c828300420db439f87a7023122ce1878bd6915f06ec758480b90162b72456c1e3047922ae103832b05fa0442454d1472286100c8a248a7a77a2a0a452c60b0db216b20d4c011035122865ad869d0b59227625a84b10aa6119ca5a489b8dae526a245c48b0942431a098c3d302624d1244bd06f20ea122483943c98aca))) (q (q (ReplayFast.packedGroup 6 0x52a436e82df0cf20a041a085bd0d6e529c47a81d686830b7c14080ff0652000c47895ed0dba0d04139952c86830a04307832505aa16544858624858b490ca8093d9099d000e16280471afe000c07f808500be049434586ed2a521afa162c2e100071baca2786eb0bb2021c47894a92bda03fc36e80030b7a17ec35b94a71b7a19e414082c307560cfc1a082df02a607ec162476b97be2fac1a78c1c830f2fac60e835316a1000ea5480ff010e23c42ec86792bda02c46de82c3000607eca52817f0589000e07f80870bb21bac7ff80e70d46054c80888b30006061c84490d5031a2d42375d48b08f6021c07394a901fe1a8c7ff8939000647b4896908906ca00ec3cd85ab0ed246ec37582d70376478a001ced120f244e401e83a30fde1fac3b588610006542c0c6912705ae4322485c2810c1e23da2ecc0ff064a021c4788d81269e54042ce85d927b2570a484c35318f923fe47f9608920f35341588cbe920b04bcad648ff892a12448f448f78c4619fa293d12d0a4e45ca0d6c1cd0359149e2e382470a4e507401d906a8ddb4d0c37648239046546a0c3c18723d503fe07f932111dd23ce90691cf0d564742475c63d053d23a601e9078916f1b5416147f997ea33ac2f28ce88e972de49da812f0c4918a647886291afe585c3d546078c0e55fa350d48f0e4118065a282a316c10b665a282a716b90a76895911d23a5061e8b982472259024e8e491c322de47148d08093238d03fe36e85ff2916021c07f8187053a0d845fa429daa060184a8080d7053a09cc16c42b9846616b20c3c0ff25621bb415c8aff030d0ae603092b1010e03fc36e86ed1cf254b46dc8b79026a1a8447880850c4a011c2ca874a830f3f4c48d40ff8dba17fc07f414185be011c6c08911028103fe07f832b06161b7404395870d421804140804705ae183c31285950b8252a4478808512021fe415c871508f6053c3d5952d030e24e2300c6a129161802350c20306d61cec3db812f274e0ae435084ea8c031b74ac382df05020b34165860f0e9618949618db8830f11ec16188b7030e11e4255850f11d223ac2f286ab17d2304c3008b4c91d7355c6618353173523a65cc8d5506a6330245bd1eb1da244da3a5c2b9088312d4258853b08f105063d58715061103fe00f832b06d604d46dc92b30d42018c73c8f6f0282021c09784eb08820b5c07f93631091110680884b511d5050619581351b72018c35092b30dba007c1b5874b0ac61894140808702820b5c07f8275109105062ca81351b723dbc73c81650d42007c1b5904720223f1c475948d096a1b842a9811902821102459c9bd11ed22a617b8675873a19d23f0c7130fc244c242bd1ed23f60fcc84a47e18e260fcc83c47c589620b7c09b883708f11ee68e3908507e6470a326c2b10c990bd621582f4801f007c00746d983e21ee21f6c42707d901ae305806a88db150423645a98cd616a2339c6730fc11a3e2c987c48c1314dc30441998b460662168c01f0d1d061636c82d081b7036c0c2481189ee128c2c983e70046165423b41e38442078a17ac2ab05e906ee30681ba8f7318b45de412d807e04b2304c35128cd0ed630483b48deb215c37a4755a1a2470c894941323a11b7602080868a4f171c29346758c3e007c3b386dd0bc119be2ab866f093a0e2433a8ba68ddb243489445e791e6179c8fa83f3211d1aa618f8a788cdf1d5486e91e9282644d218ad2bf04665052072c0e5022108d63548c67062a333a0fcc66f054a0abc61a4189855e32aa0b0c4f311e206241384041a9e6058402081f90e7e24120b0c0410cba08d40b0947b09e651e211ac1f9008208d4112c325044907e602081f9046a09fc3764403a3aa100c8ec46eda7362124a5a46bda3fe418412b916289f733142978b7487d31af427d41f983f20fa2224d1d922a2096492541f9846a010448f844903f208d402094791bb20c247c6954c89ab0fb493590c307e6496a1f6c3ed0dd911269b08d7f008e08d416f41f983f20fa60898449008208d447f41f983f2010422487b883f30fa430f861b28f208d402093d303f20c2400f869a87d3187c30d9479046a01041f481f91aee0c2426a869a87d3196c32b8a630c3e186c31094792a5201041b5948f0ce64d8406b8233116e16b433886d707d2154c255881090a7410c12b9146907b0c745a44831803608ea3dccfdf2a990f0e60d8beb063a2b5211ac235078601041b5861b05f21cfc10a861f0d750f0e020832504690be639f82150cae23a211ac2f90082085430f861b0d360b2c16686e90ece1b7411a83c30ba655321e1c5e100c60f0c49142f980820be441886bf0f7120c630f82150c361a6c1b586570cb619741ce94790ece175418347b985f2187c02082150c361a6c16682c90ece1ee44188ffd060e177caa6483180820414a5482c304664aa23dcc21500820b343b382c905f2187c30d869b28f2044c183823329520b0a3bcc31b06322b9a35ec90706320c7c66a44fb97da309418e8ad685f30104192804105ee4d8417c861f042a186c34d84fb0cba044ca548fc7058513ee02082f726c20be430f82150c361a6c7e382c3295223121f5c5570aa613ec258427b90ae1de2124c3d30991090e60d8bcf17d5010645988530082195c3dc40418f7222cc35e8041003e196c32e861f0c3602fc05c8a6304f6) (ReplayFast.packedGroup 6 0x782162c041120611049e881e1016222220f0cb1f24f60784af141a98006021c279805f00c601146bf80410bfe466c0d4836082c305840018087021216040b0808729a6021c00184f300c6017c0d4d54d2aba1c1425c416182c206a400184f3010e01040848107058906a60438003008213cc0318045295245d416981a8858b45d494f870703510586043800301820104279805f00c6041c08480451afe52a416393f1058a4a7c2bd87050a7605847e38340858f021c001810709e609c40318109008a35fc47894a90c0e10c494f857b0e0a1c1c02e87ab07c61d748e1890d23920b1c46b475dabda000c2798063295201140438109020e35fc02f8431253e1c14a61857b01820cac7e381610a76554a218c041058b17fcaa6891723350a8e162843082cf2b240b38ae505462c0a3abc361066244a237bc7410ead059e158892681a3486c068816707e24262308c61107c11bb63ba963c8d7744ac19891d28cdf16f420f94bd111118463088894886310c4376466da15e0fd49294431951a2a442188d2e8c5309cc7e545c58b6a382a2d2d1e52266480ca0990d88a4f240c44782b1243d110642c8ce688534c7c31244118256572a1a0c32b05c10cf637b891c8007522c00142c5963e2a6454d8d6d03c310a49bc4167a436425a082c5492b6d00e631186ba8007021c00194d30dba00e48ba800311e252a4af680870dba04146de8fcb120a09cc2ca82db05c20b540238628820b35fc02382e10007000c19294a92bda021c082812f0e6e059c485867905861b540eb416791e252a4043836d0f5636f49da8047058a0b7a086c59306e5041636e8003065200e48ba86dd00060c940438b7901ae18941b98591269e02c414f4003a952021c001860d1c86561c0b34003807239e404386dd000604140868323264212e42268707084905065fd8c0309b22b42086c6dd007245d401c8e79065636e436e80872952000c08288f12bda413c22681e1053e24142ca814105ae04320f0c32b1b02411a086c4412aa5000e04386dd0bfe00e473c8003021a0c8c0db93212a023d8c8cd410d86560d048ba40798df64fea01cc6dd00f200e4af686bf0b2616f449d8372810b1c148124039810e01e4a6986dd0072109ca548003010a078472184470bfe04320f0c5ff0b89021636e85ff00f200e4a54800300c6395c04287b921262514023825d104a1acc0b68ada821b23cc3038d1d1972470c84283fd0f2101e60f08329064a00e403c94a9010e1b740868411295206ec19e44119c86104436886b50d6e16f42f792db0b4a0b0a19ed0110072109c47886dd125e0ae66818b0d188a31c436c8cae83c352a403c80870072390c223860d02cf22bc086c2d71b021804140407980f2252c001807911160cf40438039020a52a421282810cf2183c08686b509d62d8a086d4a9000601e435186dd007219e4140844d0e82215c1928087021a041447890930cde583c34a893703c2059c161852702fe0ae40a9847b0cd901e6001833d010e00e408681050dba01e42ff90930616109c313870709720c8c41484c19a422c5c3ae8cb889734c6419540798bfe424c4458425089a4c842ba832b06d636e4aa9847b0a761f8403c91e123ce12e46868d0f0bca2fea19ec063010a011c01c960d010e043408288f1295257b400185891cae222c26083251eae48946de866f12160cf2337c7410d710cf6161828105be19e419e94a5067e3de40b344c180c602140238039010e043408288f12952000c36e888b0cde0d9c19181b7263e4c8414082c305be37fc226833d0962239426081668cdf1b74043832b06d63f1448f866f2b0e15d496185630c4919be0318085008e52a436e88e9089900e6a5480870006179c721866f00722524af88888929319bc03195fd010900e6001866f1132021ca3c80392952179c7218e2311ca0804303466f810e52a400185e71c86252433788891297107c058466fa952000c2f38e431292021ca3c80391c4623940fd958700c63d5c7c48085008e179c721832512461b4416192db0e6e19ba4a4c08728f200e4a5480030bce390c71188e50402561c195954d010e51e401c94a90006179c7218e2311ca08041958063010a011c4744947919e2282460c36b1181246692490c3031a440a186c319061a2bca2e2c7b921261acc4a2825d0b6a08643ca885b0bda171448c91e0928b41e489683f3226124ee39b805892731e9c6424601959e180230cc61904fa070470a452790ae1aac80887e10a4d19b63f09089225a19b48dd493781620c943d58047125f0db405882df0502183c13984cf05aa1cdc59749239f724dca2ecc61d0d36247a16cc5d905b20ac45a2491f825e13aa337c5e7127619ba48dc72b113d23a682382df28e23eaa414c6ab10ad172e41484e885730cf42e582d484ef09dc15c46f58d2e1bd22cdc04311d1164e2cd85930bf52436a548d7f04f523d6ab78bf49167316c5e146ed951e34b42198d4c8d17113421286019c2a0704aaf45d98c022dea1a0c0d71832553207fd58d19cd000e07f83410d16000c04386dd0bb254b4af88dbc8bb357f46bf42ab85562fca1a0c0ff0652000c47894a90dba0d0402385d90b7a529c3d5952c8bb30d040438d8101fe000c36e85d88dd72fd465582b119d11766194952d016236f2155c2ab17910d0607f832511e2)) (q (ReplayFast.packedGroup 6 0x1d5243ac01f0c4618bc3794859869616e42da92688c772a2c21c8d22892f4544389923085eb2ddc5d48b93173e0bd45d2446b88d6125a02ec63b10560174247849124d118ee3aa805d24e6125493246338c6632ea28ec84f0c761b0a063c22d018e1472415c48f092248e2308c7050c210d166d395330689125e24b926708fe49ba3aad24f092a48d21a2c345068619c496a471b83e218b443546a98bca193a340c5e525e1146628e85190a662eba33ac0111b5d18463868715114116ce5ec86808acf02ac07c45258696220a221c4cb10561c34221420fa36a4844929820f24b10ed61da83728a2f1c3438a87191141028e30680a2897f16cca97448d8aca16b2245c27111f5106e18d8ac487f349c49309109091243e21e8cbff17b630149798b4a8487225c245848d216908d611a8242875b1f9c47c439f90ee03c40798fe88607421c8ec80ef2065034604e85668127024c35f861f0126186c06885170e8a007c1cf84450cb24c8c448836b0d360c0c1838674873f187c04980d10a2e1d1400f93231bb211a4a1d889081a3145c20d80930082232452d83f90cb211141cf8745003e1afc0a0866f075a0f443b3857d01a21a742ed81c9039a12fc26443d197ee4b7429d8b4b1d062ff405583d12131106e0498041200e0fe426d8a5a87f3024c8038610873f024c4648bf48127007c43a85172646181c28b865d0ad60104323809307f20e7a070c41b0796006c07086d10f490e7e26d839e8127024c2f985172646195c020801f0ece09fc98481f90e8a3bdc38d40938cba0104049852507f3136c52d83f914f5149681888992c89024e32e85170e8a195c5319323008209fc98481f9238640c48e480930eaa59141fb8524873f470c8e491d1210a16dc1cf431d8d520c723d1ca7b19560aa462144138826044233ec33f0cf91a1e04a88d48c230104323827f0c22237498481f88c23470c8b791cf225213b43d143f98c2221641fc868690b33f9c12590808a4b14948e64601814a18020d5c1ab27b920a655f8b8b09c22e3a412c09f022107b60fb81ed148d145e28b87e18d7e007c43a45178a2e236a3aec98d0475145ea5a8fd311ba22421ebcbff17ce2d2c5fe85170f21081e10383d7018907e60fc875c8f63174c2e888d126da13144a381c909f215f2124c8d10b5a1ec412443c38786581c4e6831f199d1aa63f083190d511f86525831b14a51f465308a648f5718e4350478b85b655c4170475d9846296a0eec14503b91d5e5f882a9178d098612a8261202d1bf682080ed212d1a1e821824b230d18468e190410496460a0e7c1cf1145172e399889e89d354fc2be44bf88ce12fc308430d89d20c342e5468194b62f9c5fb878b180119f630b86e08cdf2fe4336cad109be300a183d659060d19363e8943e8bd7174c21245a780823ab22c3c041089d149eb24802489e7402c3899034845744cc81c825b23910096012893f045649da26dd33121364722183cfd3078a361c2ed83068953190c25444d597ea296c21b8bfe897303bc52d44a981c60a8218eca4914ca0c7452c400180360074a3080008863520c9774077806e01da1f6c5bd29ce1a4c2fd43e3823650f21efc6870b0e1a021bdc15111990d86914904304be451a1a0d2252512589a092d2b3244a131426385dd251101763978b6d024a179402e42d3abb60dec6698d9480bb0174643835119b90b1eac585eb06850b166758b0909b2338a138cced19560d4c5c041e19972179465b41a999de34145fc8d03195e18ac3264161a6d61bca0a9ccaf1a0e0d4c5c241258e5e2db42f28b6e808b0fb426a80450cd9041e13982d4818f031c5d3408592220442031d06d07de43a202fc61d11ed01765b78b7c808b0ff4a364003810e01141b68367008245d4022836b06ce000c9a18ef680070114735800309e6018c04381091e1e03a438e836b06ce0104073832b0d460174a948f4f1e3e091c2d3405d9cd6029c040826f0f6a010c7798f230cce4ccc9fb84891e32320c789404580be011400180870212058408384f304e2067c0a984a907be532c0d440458006017c2798045010e05840838271033e054c254810907be018caf694a9094e1bf4a948d7f086202c402e804108820784481405f810e000c02f8107010a532c16940858006021c083808507064c843828b3700050216169805f82c2000c043810709e609c40cf815308f6017c0228063021201046bf88f1010a0b1c35194cb2c4e0494162885d2686470c894916f238a47248e887bf00861f94999874f0cca19f48e591c70a0611e2162d34305890b1e04281610006021c08384f304e2067c0a9847b008a01046bf85ff058a534c30342c58eae470a042c003010e04240428f4f000613cc02f8087010a018cb13810900820b142c986b508820b1c97b84db123e0432163c0410cdd0b1600184f300be0114043808500c6589c0848d7f0589021600184f3008a021c083806329521d741c1932101090586001808702c204247a7800309e6018c163952902c2017c0438109008201146bf96270162240c220805d03c307849e842c782c2000c04381091e9e0b1a169c087000601040228d7f22ea09fc7e542c782c20b1c001808709e6018c02f9627020e532c04380410a4d0b1e0b080870082000c0228d7f021213cc031805f2c4e0b142d284410cde) (ReplayFast.packedGroup 6 0x14c056801904fe044c2138ffd061608342098eb1039e589c192922481a73ef40698fac814b113406c8f8d025e109434580a505ae06ea106c053042606e602f8eb08257247c3788516815b014c13f8269061602b40dc812b12a106e65f38c0114b60a3c5e041b588021122095c2212b22183c22b812b029a179c05286191bb60b5c9ab84b1086d04ae53d8ce719d232ac4668c430e6a1eba056c12b015a11ec22b8325041a248c93f40ad88ae0c9421b892324fe02b2095c1b500a609d4139860f04fe084c22b83bb0c4a06e48158dbf052a0a4c095820785be51241bd412b88ae0db416f843702560174a24807e836b014c13a827f08ae06d40dcc951159e12842f38bf4836b06d423d84570c46014c21d8213254a248c70a846d04ed06d602981b9052a06d20dcc951202906d6029829308ae188c1098437015a49fc952842312463854b1293070bbe0bfc44d8276815b081c6e0407f80fe06d2004d4bb04863fe407683f9001202b20ccd12d23d6097c81a412b8222155a04bc1110ce901fe0a2814b0e41014e185828100fe0304029812b0aae025c6708d011a0610d40a9412b80fe04ac311812f0e96066416a8f8d111203feaf180ff086a33da0ccc07f0502188c3a5812b28a24cfc0978053018202fc18581991f1a2224ab981b9061604e415c9581072a11aa15ccce11a0232bc5c28c8d0e6a14b404c415399c2341c6808caf02a62142095c30b050201fc0298427089a4e640cc9399084e04ac0dcd047097e0ae20ccc95122ea2fe45fa8be7062e2ffa095c10b0206030411080e907c5014e140807f0332030423d805302560b54a2881b907ba0b7c20882f7096a20dc2a941b9abd60304053830b02720b5c28083430c6620ec3ef87d90f0a21c42b6819b16ce06e45c842d592a24dea029c28100fe0664a28933f025e18743118885003e014c66c8ca711a60b7c460841105a9014e33f812f08f602fc05c80e702921ba4029834506ba222403684fa86bb578ca4c84e1163d0d1647b95a9263a4c348b2835d22b10666185828100fe030421381990826040c1dd801f021611349cc80bf01720ee41a283eb09690d161dd80c1017e02e400f82d702920d14374441392a20eb21a2c01f1f1a01a459883b9088652d20ccc28100fe1134097861d0c46040c05c80a703321ed425882df0376336465394150aca10920ccc12f2732030405f80b9003e0b5c0a490010dd213ec085810304423e3403480e9084a230c2098c33095504ae0cc8496812f1d5423583450c6501fe1858281014e01fc22b80970256146482384bf086f33846808a7f086e32bc6818a7f056a56a228cc281012e04ac1dd830b014e01fc11080e90a32411c11f806900ca26340d184b48a3311ec22b9399087749fc106d5a9040f4c3425041998c6647e41388da71212154c35e88ae82570eec18580a700fe0884074804b05ae07744c693dd16d218cc106820705fa08fa04bc30b0502029c03f8097025501fe4a8843b17ce30045ff8a5b03ea01fc15a886b1782189c14d412b803e017c16f8eb119b2329c0cc8700812f188c14080a70096025c4a8812b18022ffc52d807f1781025e140801f00be07749ee8095012e088407488aa89f70b5c33f891111c60caa0eec22101d20772250ca5b17ce0ad46004453a3a6434c8ef84a10d750fe61fc8ff902f652ea116c7ad2566398a063c22d0a32031a224d12b23ba40cc8ea8deb00ae3ae2106c2832732114c93f9573089245448d7904d249648fc01a85b504190a1e14384fa9213144c2968b888ad31ccc04c40e58ad20bf4072454d85660abc65b449fa73259641689615053108a62a681b4829b05349d591fe829b127c84483f7211d051e058829a81a7051c0a680d282570a6c16882990e2a1c3c114812b2b81241698691332402097c81c48fb84524a8a47cd1352412097c81d45cba022172a436c41106112156af9886c8c6721543198909065a0d4442a45ab996e348c1a98b8c8697403c8aa913b0cce16aa003d14d22aa216489d834b000d227e389825f2095216635591548b1f454c38992368a4b227c42c9153222a45348078db70b1e149242ccb7110b223222d5d023229a483c5b885aa91ef405c389905291e33e3411b95cd00ca1092474d14f16e2453c38992390b56483a21dca5b180210ec5ff48e5968614bc562480f805224aa06ec0dd101d236e2b186450231235e655882b170123563a1869c919b4a0467448c984360cc43c99237231655ec82548afa4b60cc48b141e78e0e079a451c5470e761edc9ba84ab2b5e21d40e481490da61b3c23c9657077e225a0ccc2d70331227e83d8331213d033638280cc912f5524228469d877e1a72380c1e30f79104e38084128f9b145c26441a7abde11fc24a919d048a459a0cbc197215506866ef85b70f9904460d381a10221222e4458bf4912b18ec676488f8dde19c47b4488b94b630045a58c0312362f023c3c5d109d50bd63c38b5f05ea07ac1a6888b19391e1e6658c3919021e1c663488b90d618b43158c588b972e146578d0319c231142e58a7e841f125c4a08331041d17661b586230bb1130e311861d0dde1cdc33f87a7098617ea260cc4f1a4218b42604883960a2d0c1a98ac48b2f137c57e8597157d12fe16f84bf25b1150e2e3854290ef325426f8af690570d3464447559056)))) (q (q (q (ReplayFast.packedGroup 6 0x22dc37940778956027423c402da73200b201bd62501be038c1e3402d893e59642c892c4800f00b40868006805b00dc9d9803726421cec30e80070b7a0c2c0b985fb0bfe217420f85ef0ba2068401682031e9e36f49d392e10f6e109c8ba850f0dde13ac3d888c106d203a40408ef908e22f6448781a705e900b600385bd0bde107c01b802d04fe01da016c007006e16f42f7932101a617ec0d085d1083e217436d81a90ba21cec0cb83ab09d61b542bc802d112d06a647f81a909d6008c33c41a988f623fc23b84eb1e2611fc04041a18e7615c436981cd075501de14d87c726420684271807683434c8445187c700ef50f403b4183839615f201bc007006e043209bc39f0605031e1258241202d01be0c8819320e100de0038fdb006d01ae2de935d00d6213a01bc0070b7a00dc03780c12a96231c94186ef0de2060a037c06f026e007c13f8037000e17fc35b86b5109e079c43a851d0da60a6c2e98df122ea0684a3d89292ada031c04e86e88343040ca58406f826e09fc01b80070b7a1bbc37885ff083e17bc45c88bd03ae01bc8ba837517b2044209bc037000e16f446381370daa060c35b85fe83070eac2fd4137806e044c00385bd0db6107c2f7802d089901be33583690c3a16f413f80b9017e4cfc7e581d103a651440c186e900de55b432287e2813b565425a403783521b8c00385bd08ae01fc2ff86db10ba17bc06986a30d6e47c48bc91e52072480c6e08545006e3b240d087e50cca199c3a791fd237a4b5c09b8d62805b51c414082c3013a00b20d4c0070b7a0c2c2ff85fb0bde115c03f80d30d6e3c3c1d586d325f20f5a0cbc08106ea0cc4735409d9d9e557a016c09d0849001e0039321005902b61dd8855047100b6003802d26321c1c98f83bb110e236413f93b5064608e4462402d800e0ca403f84570e9a00b203fc8cd24fa10e421a8a8480a7127c7c6402dab524c348cd40198eb20a02004c1970d5642a47c99236800f001c02980190616002413f8951005a080c0608fcb077645d45fa80ad18021f9c213842b11021122016c0070352001c004827f00a609ac55982990536074c0ec80df0e1e0d24058832b153e0b442d7871512a202c419582e306120b5c165802d005e030c3978453156a3b7c2c788c910b1002600380190616002403f8113084e254405640098012001c0d4c30b020b25440dd402985ae0702004c05307ba001c13580190d1e18942d7828104ea51c413981a903fe3914082802908ee06e40c58951101e0b8c00493570ed61492004c009072506e616b814b0ce61c54058832b12220c220d4c9510b65066614e908723a60fcc8eb4197832e48e2003c05304d606a40aa80190352080c003917500a60c2c1dd823904764e045989047084e19d405684c108f6066438991390d5644da0d4c007003206a402982070502077482381b8840f0a041dd875c83730eec1ee823f003a0194034898d03fe07741cd95c28353001c13f8053035106d63a088ca83530c2c8ba8f8d077608e4598823b05ee36e4162801b0c32424c2f388570d56109c2604111a3a6477c24a86ba812f179c138407f840657ca02ec741064a583c45f40078032014c04b80070e820c94b0780b10fe653849d39225117a09cc31980d3036a225a003c0970032014c135832b05c60bdc118904700fe4e64140824303ba0174319858f0352001c103889f017216ca03fc27500fe081c3aa858f013334145fc85e51a05025e00c822101d2014c13580990d461d04192960f0d7202c40f188ad0d2222f4815801b003a019413f8273099e003c16f8097250a11ec29d86331c2a23a40dc8bf48133014c135832b05c60bdc118904701324e64140890103ba012c16386332aa611ec107858f113e001a04cc01900a60cac17e904702720bdc287822101d209ac185827f04e609d41498207022218ccaa989012b0e034c8e9912b01321c4a107c50f04fe4e64ab9847b05ae05440a4837b094a1ba43908b6908a2189c3198083041e163c44a949f1706322c35386b10d561b9a03fc27f04e60a5403f8632813321dc2cb8cb91a4a2e3c3948098851f479c8f6848723d1090ea0394350af90836a388dbd08a106ee6008bf5015a10e452d41538b525042069c4a10a9a2a1c1588a70815b45d45688be718021c6c5e040a5a73238548274053803e00649d9861d0c46014c056867f014a512c06940a5803202b49d9873b0656029497080d392a2222a056c73b0c3a188c1b694710cfe0cac34d80a50af24a7c27581c9153e18f2052c4510bb2225a029c01f0032017c029832b05ee02944249552814b014c00f805f0e76187431182330c5e230495d893280ef56442e540539146138a00cc0a502a6014c109827f015a0064069847b0226109c073830b22ea104c1d68f8d0332166c27683a10fca1fbc3a787630f3a4b04895912f201644dc8fc80572a3e135c03b40a582a6014c109827f015a006406981131ffa45d4311860f04fe084c33f832b10521a6c05285d90f1e0e3a0a9c0530616084c13f80ad0032034c0a98113084e104c13982750c1e0c2c3198427075a18940dccdbf08f606e42c786a3113e0d2a0dccdbf040d054e13a827f0226183c109844d28e2188c33f832b05ee081a00cc01900a609fc056811304260c2c0dc81532a123e1a0a9d175084e155c47f81528033) (ReplayFast.packedGroup 6 0x1a0d5c36706d622420d4c5b90b7648820d2c3ed0bfd067e2de87e2833314ec23387e90afa1c349e04187883a108c0ec80a282c300d4a7441498c6e1024211400980120d9c088865d0099051632e800682233b1c00440e586da0d9c0fc40098012197422b80090cba001c136929706b24e5439d80150a8e013419180e4820f188400340e582c20b7a004c003001103761df84ca81431c24623409597ea2f6c5a58a5b0c123012036cae12b32293200ecb73196632b41218cba801300240368fef000e197c32c8809003e186c30f82df04fe0254823801d089e232c050401d847e4e646f88237003a20da050d3210655025600489511fde001c32c827f00da197c404801f0c36187c2d682df012a113c46a826b17f21f1417d8344812b001c32f861f0c36232c4a88659101216b4310830b26420cac9e188c1264e1b1404a850b01421cbc76f40db86c60d7c63140bbac8a13ca050c187180e2fac5a886311839026e14986d6812b12d410a84b0810b29f45378a711516229c53d4009810a104432f801f0c3e186c46586590c4201b400490470656508499083f880130b7c00f88cb12a2466c1409321088a0cac00c82fb0012046472287e6810b104432f801f0c3e186c465865900da4a9c9e58011002a0b7c1408809010a2314823810711f9021632c865f0c424c84222832b05f622a408c945d078d01b60368fef000e197c00f861b0c3e232c32c862104fe109c050844f27320214191936f0a1a08fc46240858616021404a80bb013610947c68412810b012c00f93dd034a05140cf80dd0109028616b93210142206405d8b691b3611ec0fc863309e604440d48c6a81434f740d593a280db007c21486210cbe196430d861f0502232c1078951014201b4191941f296a48940e4833c80db0cac758954d296a1a6c46082fd1f1a01b499b80da8143254400f88cb05024c8422280e503fe02849d140e592a21114b2c82810eb24c8400f88cb07520b5c072857d03920cf41959553118205240a884ab0f5619c403b81c10c6607e40cc40e592a21114990857701430b5c00f832b12021a6c46095530292054429d87ab014224f40728b69264d10a6026800708ae54fc3af44119ce20132107d19b2642083c31084450c3e0ea43ac82d700121f9c0a7832b1202554a004cc0300122fd2204c1d92ab9100e10190568803080c06c8447022d0fe644e8eb087df010458a843516250fae2e0800687cb2e3c65c8d1709de34921f1ccb7171a34542778d2287af2c6c270949687732e3c5c384d9157d0ed6020800682330e7433e811882b7550c587815b15d905ce2ff859302e616f420f810d0f4e13aa063c0c7204d0eb63d394e487430f743c5439b8aca0f2a11ac48120a902662ff8099046a22cc8e740a1814213d430b8668872b2e345c5843517010c0618083050bba4e021b0cbff06c23472150c7ad054212a4a91437f8082109c98780fe86fb01040899509021d0d862f28d1a86bb1ba47fe434b8dd2043a1a4ca6d069229aa0ddd64703762e5a1a4c22314c90d161b581190b3e05744364343a3d20cc489a43418ac61232194c49b090a481a06dc37b291a036c37042619b8256a2115c22b04c2214a18bc1d925950bd6a3f82f51aad0c563ce884286134fc41404019a5ee006207ac1f529be03d2181d3f906550bfe195809285eb51fc5dd852d1b2d0b562a988e10ced0b46902848924150b1e4f1804c858b20640d5426795de31a212ec36104ce418c12e901684cf099c12d916480f71d84005807a807318743788038849717d412542b989061392151c04108510a7619286f485331cecad74295803e23aa149c63f0d390856305888e827f085409f42798426224a135c47b08e9092e39f8914848707a420442418cd61ef2114c01f0f7907b618a8fd283a70dfc614837c80df01bc48c41bb83e607b20a3c73b0a7a1d6a051c0a3104a1b420a1d48f04621c5413d41058e0a145a056c0ad245503163bc8c3e816302d49ae8024815b1abc359926c813b44fc389921280d71c14ada4061a2020fbc83a405f8b8201761d48228809b001c107805d021a1ad435b832503761704026806b1fde4a54009809c809b001c7f781bb05be1bbc107805d00c20a04026841f03ae07340ef81db2a62558478781430f4a367c151404d864a001c026939503a6115a02ec20f00060c9400f80070b820c2c02f83bb00ba2cc40824061800e1704107801f064a564402e861d0f4e06ec030806b8b82079c28e829b074a09042574061800e170400f820f064a5644261805d8c4a0eec1ee868f2ca6003a026c325003e001c030806b0162583c02e805f1b364fc413f804d0ab20eec06284af05be051c1a093c51d4901ae1b683b500d6107c106406186da007c0038061016201746cd93f104fe0134062939908a9018635a83b5083e13aa02ec003064a001c2e0805f0c4a0eec1ee860f0d1e003c02e81cb015901260308048848309cc1f2423fa44a413c478420f8bfe001c2e0820f0c4a08e63078fef0501083e195800303a206ec00385c11fde4a549e190470452004c4a882c328e216ca103c4c5098e1c1496441d38a8e1cec16f8281095e027413c952e80df01bc22d41d1a796001a0ddcdb3000d06e620184488353477435591de800f000c00341a781ba108a0d0c6010501037e6f88280813b)) (q (ReplayFast.packedGroup 6 0x433c12985c7082243820adc40f2ae505362de865d05c2001c2f790cf219a0154122814d01ce4b420a2c035048a015410d879b0f2a1d8442d815b21f635a4198816121ca137c2788145221d056e01a824504361e5442d879b0ec201546b4821f21ca039c0a6910f0416150c15690e0829b170472e865d04da0e9422b81378f6e0814026413588f64f2a099c60d09ee376c913802308ee14a42ca86f10cbe54aa04dc09b1141049e2de95270bee1e1c1dd4069844203a44c6806500d2068a06fce1501bd0476a2c85eb0bed040641e8b5681ef29a4aaa8c5481cb0394070c0e1014e09bc20440eb80060dd2072c70b039a13a4072804b074e076c38c84a72b05039638587190a35038638e870b00ce198402080a70012166438e870b0cc2109c02080e906d20dac38c836d06ce1ae47178be306922f1c5f8875701923bdc2e486210621036e06b811681971d149c140bb8176309c28f8c0c8177144c28840a38c46187498f801f0de2232c2ec832a8143028418c831f190d028657c831b15e9027ea198af0810b1994205406d905632aa00ec01d00ce007c30f861b036900763a2929f039a07249e385810082007c00e861f0c42186c3e68105067a59340368555266e1d9c1a085df010e1b847e382fe80db11bc27c8340803b554c29d850f0e8a019c00f861f08d2007494f81c71161007603387452aa6138c23d929f039207949e3858100824e0c0fc80870c3e007c33084690c6a18dc7e4801d153e08ec008898d252a179c05d401d8c66036c0ad83b9010a323c00e806d0f46028404f84d911d9007600e8ced19ca327c655401d8156007435283e4813f04043d180eb0f0653da033c09f0006019a04fc09f0cba160430d80e10cb6195c2de801f283e072412489e32969027e09380e10c36047431080e50cba196c32b85bd0082007c099809f04fe028c211841d102e07646f88d5b04921b7c36b85f3019647648e991db07ee04d2065c423039618cc06181b1034d028e0538ead25ee47948ec9133234a47d488e83f10146347c5458c0519f632ec39a87910196096c07b40a3814632d46568a7103ee1c9c32640a3869e1dc204fc0e501c2186c08e81270266188432e8041013e3ab409b8a7b19da32ac66f8ce717ea1c9c06587811611027e070865d0cb6195c2de801f084610740e581d9013e028c1248d5b0dae05342f98134826f179c699814c8267049c070861b023a1c34072865d0cb6195c79e93c7253e07240e584231a66000c30d86210cba195c020801f026609fca2a898d279a024c49a8633049624c2099c5e714f609c409b412781c2186c08e86210cba196c32b85bd0082007c36e813303f24dcc09393c7253e08fc0e585d528aa4f5c36b8633073e0212093c5bd0cba188436e8133008207e49b98ead02fa038430d811d0cae196c00f876d07a6139c09381cf029e20220bec04103f23fb4121919a8267038430d811d0e1a19742c0941f0392278caae41278e1a19742de801f0be612b43b682f90dae18cc16a8507249103962de865d01ca4a5400995290cae196c94f81cb1fde07242c080e10c36049c14f811d0e1a04cc161801f04963f1c195889109b504ce070861b0266047632d85bd003e04741d587cf0bf904ce30d81270cba0394020952900ce3cf4b2682070266119401287d0826719740728f3d279614ec2a385bd2712160409985f3264e4f0c19541338cba0104a9480670cae196c072929f0396108c2de8f3d279614ec2a38581003e229404241278b7a4a54008865b003e3fb4b24832500b103962de929500220104a9480672796038432e865b0cae007c30d80e51b720cf43088b272c920724262818707a63ab43b680c72335039630d85bd252a004c00880412a52019c9e583a901c2197432d8657003e240ca5a876d00b20f4c0eb84af1ab641f475680c7064a5922070c0410cba196c0e6929f03be0db41b3865701c2108c75681f91e1d0386070812700cd038631080410cba196c0e6929f03b61c6432b801f119e23442648767266e11bc1e5854f01ca3c3c78c88ff0ada3402033c5d30b7a17f432e865b0cae010400f87670c36019c7c683cb01260c2c0cb83c501c21b5c09983b102f9065e18585bd0bfa3bbc20c817d86ce073407483750bf207e494f890f14b62ffc0be819688331a442de801f03ae0f4c1ce82490dae50940ec87a51be206821e5c5d30b7a4a549e580111d1e0f2c99b81d903b610643d2406786da019c01b83d3024910de14985d5004910ae12b956880fb05bc03e40058926064400244298bfe3fb404944138b7200d412d821a8823171425e4409800e0b6a1fccf8d07db09fc01643c78b6a097c6b08dea8737010452e436389ee38521a8d2af00090d16450839a86531b2c1a88f7485fb0ad4679834682ab007c0aa425d80064ecc31082fd00fe017c02e800708ae097430e8623003e24e48cd42fda76607ec060837c80bf017c9e542fb8c3a188c0eac01f127506969a6832a80bb01743108107034906b60ea81ac80bb4e549c285bf00b9017e7f7805e85430a8482742d18b7e17ba147c28f06520b4216fc03b2a7a3b12149c0030169052e0a5805084d70104004424381a651c411f8ead018d08fe02087450b024a7c5aa81f880cf51c403340c7818e4be210ac5870899083e0018112822f000c08b41c1a916) (ReplayFast.packedGroup 6 0x2ce213803321a6175c7f7948b073e29ea042cfef20da00cc869948b1fee03b40a98a7a810300cc8698a7b19560abc031d5d7219500ce01980031fed00ce8698071010217047f790cb0066095c140806329de191c00780670b7243bc2c1821a80c7018c04290ec80c718840408fef0502054c2e083a50a82151c70a845700c5021631080811fde054c83683fb07ea43ac8748457028e037a040d0e721a6432c12b8edf066101b60688456807f16d4762400b86da0d9c0a68f231cd6020471a85b900da3bdc1b58367093200fc78f800b0e221e6404288611e2654c477995392a15002e005952906e900fe73580811c6a16e401f80e9048e08743cc808510c23c4c75f95311de502067918e6b01ca020478f8df900da3bdc16b8ef30016199c355887f092254fc78c408186b2002a036c1ab06165452005c0e900da02cc0708ef704a2002c040803d00da03a405980e11dee0944735821d0f2a216c30140e1876a01b42f1871d0e16043c00340b386da0d9c0a6406d81020da41b6806d01d6038470f83f301663ea2075c0eb01c2081c036808106d2077c38c836d05020794aaf85bd00ce134422b845129ca0472075c26f00ce1022059d55f050101b610f80b301ee3bb40708e1f06da0da4aaf8fa91eb20d9c0758ea1024201b416f40f781c2081c1b6836701ed02ce10f8ed906da0da4aaf8f09010206b40728df9007a023c116818b01661da43cd808101d6082a116cef906d20d9c46b41ad9df20da41b388d72c5606b210fc21f04d2571c3da421f84d2039414040f780ce03da105c7231cd5081e00188c6801703a42e3808104de18143da8043043a03943c98e251bfa1e7c172800a840b175421841fd87561b020fcc1eb012107de52d842d17ed018e03190ea83cb019c00341db90c6073e98187c11c7104d6316829080171e84005822e80fb01f486f80672192522c7f980351c6a003c9ca964d024e11ec86d86a31a5501f600786ab291604d48648ff31bd61e5442d807d0b161e6443085b50d050736408881a80f700fc388951d00f61e6a08ac08510f901d603a800b022902163cc88610f3600fc33283b3010906d606d9380834f038c15041a58c3e0faa04cc0410131065e97182d2830f0dbc206417b919e0cf20acc21304ed054e0208099050105360fc804122e905160338660821f044433040d18c6e0852051c6370b4d026630781450c4a0fac17080030146183c0a2862507d60dcc05a827f0406043c06a95f3118e3ff4068827d2642084c1bd86bf21e219b404c41458c1e000c051820304fe57cc4638ffd01a209f408780d5028a561c10986230e761edc36a889707920cf448f87a72aa5028e00180a3028b09fc08940a38c1e028c31283eb06e61afc058c2932335028e097862304fe183c1098003118e028c39b867f0f761e9c1d585d309d61b4c44b8e1502b1028e13f80031f7a4c7c311860f233602c400381a501464af413e40a38656084c06b8275053e523c80c837b10dd017e1f5862480bb1884311806f1956017c0a2814d00ba17bc46b80a30ade244a0a6c9c10c461874310806f1956017c49c8ce917ea0ac467587f90bfe0c6c8e7405f8c42017c003414580de32ac3108ce9028a0ac45fa414580de23d48e040a380de054c46b405f80de32ac3108ce90c463fbc1d4805f29162e04170804d17ea0ac4310838f06ea05cc051406f80de507c10289e311dd01be0778a7b19d201bc9918ce700fe07dc3988145029a029c13f8f4903a6310a0a6c50f2646339c0a68b81070207f4676851519c90536287932319ce14bc4908ced19ca1cf43ad4145a646339c39881f72b3e211c425887110ca52046219437267659946448b81164a33b2079c3a905c101be00383eb07523fbc07789c126420a0403f84570c1e189402f873d17020e0c03781c92c9a1f3422040ef8082080498c874929a6001c1f581c125560df2057cfef000d01f612f85b50bd9003e00780af00fa443c0cb800721ca1afc3598c0280fb065c007800721ca43ec86685bb21c202bc001900501de4414079807c81df000c0a69004815f43348708257030d003e057800e80ab4bac1e0400f801e000c80290cd028a065c077805505a2433a0a2c00f000640142df8197048a17bc86740ef801e000c802938520ea03bc96890cc81df065c07380ef08ae4412057c00f0b7e0e940019005032e0534271810c80c3184c883400f801e522c802400fa1c2003c7f79074801f443c01880ed001e069c880808f015e1da43cd8deb2199003e88785c101da029c0d3910100c20fd4882910d036a43f49e5964d219a11ec8858aa902f605143c9800b0bbe59643d6822d103a105c25b800f0cc6118a0dac0ed0369069e88780ed014e069c69890fd036b2d9486641a780e2065c88281130c922a1a0d1c0570855065e87081970006401413281b4832f069c83a8003200a019c8668fef21f6065c0d195d6834f43340d381b580ce443a0d3c003200a4384076839b0082178c25c81a3a20a438488782590c8e0f1c6f5814521fa1e5c3d981a31a623fbc880907507ea03b488682bb2c9a0a0c11641a3a1f6356488083f307f241d20cbc041219a4384001900501e6095c52d4187800640120bec0670339058601a8253043a1e5442d85b50b8e0cc41ec84df0975051686781610b6a05120b0c035220a))) (q (q (ReplayFast.packedGroup 6 0x15c084805b0102030401f827f014e15842ae81bd0df2111c7f780071bea30545a78da7028e2f74a6a8c1680b7015c01f827f0ac215742ad9385000e534c02d80831992359c1588c148107156c13f803f00ae016c10a81470219016e9c2800729a6042402d4057807e09fc2ad82e70582015c19380030b7a0cbc12b8035042e1e4c3f8846105121834ab982a300b74e6420094f480af0b04007808304fe0b9c05f80c1007e096439c87930f361e643f8881d107e218423082890c1a015c184800720c9015e2ae855b08f6117c127950705da1b9429c83df0d0a064435682eb066e0b5c174403f84fe003c01f865d00ae3b6c79080439fde39b477f804310f61e4c3a787f108c23c2c0ad95371e09015e13f803f00ae08549cc8fef0102197c32e86590082029c0de86f90abe156c30f861b0c42016c6d3808b154e32846c58c5d29aa0aa45d6942119a1022e00f8207020a026c36b85df029a1a1c020941f284207240e587c727ba13340f0842480b701042ae855b155e317c1528c1e80af00fc02085610aba11149908057152e33241578c1480af188401f84450102197c13f80a70ac206f437c855f1b4e56f402b8ba1193653546b2405780821f1c4c693210cbe19740cc8ddd00ae50f480c82e080af3fbc32e804110ce0444049403f866a3fbc199827f05ce003c160804310f61e4c3f88461051255cc31b939900ce4fe40a64031909a2fb41528c3c801f003c713827f1de23a9c126800f1c4e3c947f78f83007e378c2dd825704361c8c7cd879302b61fc42308fae801f092c753805b1f5e183401f8de3049a08240188ef1013254d470a8f9b00ae3e0c2e0800f01522d947ee865d16c6051c22b405780b63ebc12680311de254d47cd803f1bc616ec132403180b63ebc01f8de3049a00c42de8bcb1fba3e6cb30953680630234104805b1f5e00fc6f1800f1f0616ec136803f1bc609346ac8e57081e3b5400d8e8f02c23f72007c05b1f5e00fc6f18031049a15842af855b254e36cc9e58d310026005c007847b1f361b44721838b00ae022c08f8fcd0a0601542e1816b0fee371a08fd669023e1d4a045c24d1a623e6c6d9800f007e378c2ad81cd05723f3202dc55d01163e0c6d993cb001e11ec753824b07ea3f5cb268fcd025a3d6a01fc247049a016c2c48fdd007e3ebca458f831d4e010c13f8ef108c23c9418a8804848f389c01f8faf29163e0c045c3f3049500fe753805b049a522c7c18d590116056c76a8fdd1c4e091c01f879b0fda09bc3df405b9d4e3e6c126948b1f0615842af825b1fba16f432e85ef1daa016c2e683bd0ff61e742038f2484b73e6ca458f832a6e1fd43a788010fca1efc13b8faf04b61184713827f1de109dea458f8304df11ec126848f08fe3f340998fd684db3e6c132c21b1e49096e2dd842e84a715842af8da084970204792421b808615842af825700ae086c1e683b684932c6418c8cba848b1c3c36395b281f707d407d42438aae473211fc72529a9000606b9659005a36f46ba8273000257920fec1750671002e00581fc8267002c099409b8016026a117c00b26f9049e0058126845b002c1a2419f8016067a0b9c00b02e5046600581188257002c095421f8016236a000c00b0001082e005891e840f002c45041e1801612ca0efc00b0f75075e00585648377002c27541ad8016133a0d5c00b08b9063600583d28317002c1d54189801609b2098c00b073904a600581d6823b002c094411b801604c2085d48d08ce142207fc07315f903de0a882e081d71a2415540e583c22f9a06fc5a701fd034606c81168103020406880df0d4617fc0018df517e9034604080df0d46034400f80e501ee0e4406b8003065603ac97d85ff00de08c408540eb810203dc068839101ae037c351832b003e047411880eb0217002c0a986e90216046c82340eb81ee0204068839101d6048604c939881d7034406f86a301ee02041c8832b023a035c001954b05ee027c46b80eb01ca0f5c826825722a1047606f86a3010203942ff806e81ef039406881b72642020406f960305664f6a072c0810dd6037c99080f68103020446e80810e8e034431c804100ce043a040c0410102039406f80f79c0a3032078c52f10f10396020932101022fd206fcbf501ca29ec0c489e301bd03ae4838c0c81d31a54a4640df81d2188406f40e9982203440748d5701a22a4c15982af1aa6330c99094372842353c17a8c99173606ec39380eb01e25192075cb9b19324e346ab40e98082354c15881b7198503965fa804101a233a415881b71955038604c93b481bf354c60882b10566330c98f8a9281a3037c0688041029a4c845478c0d054a314a06fc14d13c6037c74f84e101a2010457182a5149d037e0688041152630441528c5681a3037c0a680d101c2278cb0282a72802314a070c0df029a034460689e32811037e990814c81a32c8c57182a715a502ce30f861b0e7e019c3d44085831a0d441b24081831229ea037c00312a1018e42e82952b2100ce031948b21ce00cc0408041038201bc47a90e280c700cc8698ff7016643bc132808500c6439a059c0b321d619742de803300ba53bc06890e7270a0a02068c0b321d619742de803300ba189486983990102001ca698b79029902ce059803301a2010400390e329a623d2068c0b321ce0206019806f0101) (ReplayFast.packedGroup 6 0x31eaa091fe815b02b48ff953f03c902b6001800d06b2480c8f291fd226640e476487eb10c22ab48ec40a58b721abca888412801b02b48ff91330b7a019c9018491000600342f780a523c902b6a9f8260814b031c198408388f612749aa828e80b3193c3ba8566807300049f7801f0de21874311805904161a6c44840018002044400f80390c46187404185470256554a041c0010222007c01c86230c3a04aca5a40018002044400f80390c425994041807f015a2ad48e44083acca044400f80390c42151c9e580d302290006088801f00721884377845708a2020c0a39323279600040528115a3a223cc8e184951a090296052814c82231bc4377818b02f90006311861d003e1bc43778001042a105410394b480031bbc37881d70452151c08885772766188437886ef0376087c20a800108a1044634c9552821731bc63b843518e903de1f78b0881770a5c38a821104620c140e4815d0695003e29d800e80eb000c81c406d8cba01d405d85ff0b7e4a5400b806d0e5a197400993850e6e1ad4094811d03761b5436985d3112e029416140bb8b7e03ca03ac5bf252a0e940c480f680db16fc1d2865d252a005c2ce85a31a6a0f7436781df00ea0a6403640578176302c02b8c20820b05741ae40a980ce18e4020873f021e1f8204dc3530f19023e1118fe30dfe0bca046c2671249022e15f81fc81070a6422b407b8b62097c03d407d8bca000c81e4075808257fa035c5cf0082067202bc52b183d010e255818d00ed00fe020843f06561d1c087403d8506053201dc1e30475001600281c4806b08ec03781f717e900c61c48d1f171614d4680400f83321c140074021898a01ac263400f8e06042a006c4a710dd00160078035001a008401e80050c1a34c495380131c861b4400b93cb0b82022c41784450105001601085c1001e00d4a868db3279611ec0188de71bda368c43e87930f3620743bd845f1c2e128c7018e1b02d60012018c021001e00349e5847b1b661704a8680311b9a391c01d8e8a80630084007800d27964a9c04085c12a1a0fd401881231ba6128c6eb403181da02041fa8db3279611ec01f8043094639540188e9c808739440188e96807f023c2b0855d08be209c410877d0f3a20041ed8585007e38ac12b8ec4807f399c43e8e7a807b0a2c2e093cb0752522c23d8337065e0b0401dc0ed006316e412b816b00e900860068035001e010c018802105160ccc2db80570512183401d8327010200f42de8067024e07541b9403b8042010c01a828b0666003c2db8057051200c4174800d0aba178c3568081007a00ec01f824e80af0fcc1ea87fd1d6d00fe27b86bf1a2d00ee22f8665103a35c2010c03f00fa00c4021800d004239dc7188f4a804300fc006807d008600846e18ea2804300fc010800d01020fcc1fe807d0062010c00785610ab6098c356803b1c7e3a2c74e8e850c1a103c1f086bf1aba14ec6b7403f801e003401080311e8601f47be8043006a15842ae8f5100ae3ddc73f8281007e16843c9858d0cca1fc47b883631eca023c1ed40578aba156c372819300ae210429c407d801a19742de803100fa0234a9385f70baa189410696650299023603e865d0b7a00c40ea862480fb19742c9402180fa19742c98035001a01f432e85bd004200c404685d326a257c40cf8624811b00d4006804300fa19742de8021006202341d685fe811b16f42ae855f0ab6344c6808d0b01170414593407d806a010c70380311c02388400682630ffe37b2010c213042200846fb82851be500ee41195368063010c0068035001e069400380810c3600c401e86590cba197c01d8e071c4238c46f6403b803e191c03e8f7d0b6239fc01d8259043a1e4c3ca881d10b6117c7b8818d0b5a170c2f4407d81020ff47e88e311d3900f614582ed07fa0cca018c0070c3600340408035001e01f4145833307e600f4144803109ee204c1274031808215742ad8e1507c24e6431b81450e8a1d1c0188aae8087003c24a8333008601f61358006808700340078035092a0ccc03e80811c0e157c7a18f5106e2010c0558e7f02a6095401f87970f660af432384570aea4c8c53b86af105a29e2021c00f092a39fc0078035001a12547a18e071ea20dc412a803f0f321f243e9804306aa19ec196832105c6022c7b8952f05b5022e240800e80fb003c24a835680af1e7401f8e7e80870dc41ad403f8b720954762400d806a003c2b0855d0ab637ec19a8e6d001a00fc78d83f507fa3c2c77f860d291634c42e093cb075236ec782847b1c6e21f40c787930f361d3c41f8dcb0a723c843718b62807f00fc77f80430f361fb424a87be808700fc1138efe801b16e401d800d1e3600fc77f8227066a1e4c3cd87f10fda0f541d18f0b08f612240998f14807f16e42e083a92c9a01f408a8f14801b00fc77f85c127960ea423d8e37001a21f201fc49b1da100d6007827f00ae0cd476d8e6d007e04246dd803510f61e4c3a787f108c23c2c0ad82531e0900fe02b8e6d001e0cd413f8edb007e3fbc02184571dfe3c8411385bd0f261fc42308f0b1be2020e0a3952a80af00fc13f855b00ae3fbc003808305ce0b0419982e9044e09543c987f108c20a24ab993990eca4c84ac8408388ae114499093992b21016e3a0882c80af00fc13f855b00ae016c7f78215000e4e64a6994f480b7)) (q (ReplayFast.packedGroup 6 0x456403a921d04aa42bc01c800320a603b452d403981de010403a8003041e51ec05c80bf000e487401c92fb0406059c08b804d01aa04fc06d8f4f112100e603a820f010203048ac800320a6095c094925b01de026401c92310aa6369c39740858212054a041c53700f101a6041866e80bf120c0bc404da0a605a487940498bde009201fc6ed0035002622c938e800f00fc003800900be04dc0874007807e01340048007009202140348457120a02bc0d292950022101414094ef0d86466a026c009007e115c0268009038101360048069010a417401f804d13c6466a02fc009000e08e402f4009807e002400c808580ce00fc16385fe80d300fc03f8067007e01fc2138018807f0104057815280771354020937a803710cc99240199bb200643bb8019000602d400e919a8033006c01d8639003200fc051807515a205345ff89e300a71384601403f803600ec31c80190c6e0104990803e80370c9400d805311761982029cfd9008218dc31c8019007f2fd40fb81448037007c00d803f0ece0b3454f8d772c5100fe00d806f064a15fc77e81d6807704f4181401b8c3e3e3491280530f5a203413a81591a8611bc092401980de006440f873f007d00660378f8d064a22ec00c806f0646000c7c68661022205340dc4019864a0c8c0378f8d0c3e186c310857f003e55343a2963108d200ec00c8011252a053400d818512da09fc04b401b80360104161863300d24ff2032c923046e019404241519f1a48943d681ed2565052e55e841b156d05160a680748287004400d823104f501562de805482670104833412d8a6e2052095c1e9015608fa02bc12904ba015c2988c0480af2fe4094850f0256015c0a78421120504ae60281290a3e2ff4a718c03001e2b4426c8bfa82532d2c0948537180904a65a5853317f2143c5a5852117fa04a404186d3109d04a62968b4a81072ffc0418140805357bc01441238152053208fc07f00e904560088142821f18840e841078e561a02005c6930015036e06d83008197020424540b386de065a03cc0792771022629593ce8107003c5fe40638d2a0222025d2df29ae1a7c120404788ae01d201ac42701be222403f401d803a3cf2014c23520b1005e055838c801b011c027804b0296005c0278007020e05440208029008e004403380630e8a58c4004810f001a4e0c31a803480c7155c01888ff11f20d0a017c0670bfd005e008801700260dec0178029008e013c08e80630126009442e8173021a2fe442786d30105018e08e85bd008b02cc2f7402f8022005c00986150096011c01480b5005e41e45a58bf5019602ac52d402f80c600bc02380b5009e00a40088017002618540258045223a2b445a580cb14b602ac0b78fe48197012c0a94063802600bc025804f008e00a402280b5206a05bc5684045816a40c48e19129239e0874aeb879311321ee43a78e571c8634a48e240298096054c0148011002e004c30a8047008a032c8788063022a0c1c01b802d28e205941df826925960564311819d1bea0252031c04b008e0044009801700520114065861521e20a041618269023e164434f82330c82018c2f0411f833a37d408f80d326464dec1e8411fa5be1ef2031c5ff0bde1c5c4f18062822b012c00982c28197012c0238029008a032c4f195911dd6047c08a8123208a00041d041238096013c02380290022011406589e3023e045437e801700260dec2478392822b00440238029008a032c4f19591022a047c00b80130c2a0dec027812b025a04a40919141208248640d4956a825b00dc34a805b29ce2ec45c58b3b0a6a2a8a095c011008a032c4f1959100963bac08f80170026185409c8a6f14aa29c42b48a868253452c82492230352068a091c49b14fd047e02280cb13c6047c09182af056a2f4a091c9e3070a0c3c18c8a56823f004400b801306f600a402280cb13c60e4c4f18afd09ba134c65a805b1961032e02280290022005c009837b01a64c8c7584045808e00a4027809311ba004400b801306f60114065814d04661d9c96581652aa5032e01487e0808b011c014804f0126004400b801306f60454b24823d0bba1ddc33740298022005c009861506f6013c02582d702a6001c0048107034a186c04080cb023e068402285550aae00a499082c301520caa08fd649046e15fc45a803e81970c8c192869b023e3fb40658eb0823f239c0a640cb8196053208ec5bd0851018e0ec8062822b149c6fa41118c7218d431b88312a31036634b959d05921414a6893d9040a4cba01cc041000e00e2068c0a5264502b62138041022e03642a540a5814a109c100811701b2160406f40a5815a034439280a513c64c8468e8323036e2ffc63a8c4b03b61a02068c0a5263e031e9908d1e815b029402093211a35029605289e30ad64c7c1008041064606dc0a980c1015a2c5c58a8b19157e2b445768ae11c76073c42240ad884e0344a0640a5a63e01044f181f3036e13846928d2119d6300c627862d054e17c2042cf8d2b9a108a03dc08100eb480c00685a523b201d400690d9226612640b5807b24024e14042908e80f705ac24c807a801b36cc05291e5226600341988003120902966e09203092254fc8ff400d801a47f4052847f08fa031c8f240a5801a47f489980ad2392480c33285b90d5e0294341903910e654a43f687bf23c9) (q (ReplayFast.packedGroup 6 0x5ac0af80e901ea058c54380030dd248ba027c53527bd0136013803706de1b8c1f18427001e14ec68687f3008b13646904037814e109c5c68ce90156083c543402d80060014a28401d8c0e1bdc9a14019829613fc0804015804e011a009d5650023001c3f080670026109c0088dd9002a052406f40158026109c00e40138dba009c03a865d000e02d401387e111e6300a008c0030032197c32c861b0c3e001c0a88621003e024c7f792a71b664f2c01682810022004c00a813104f208b42ed833f02320b0c0d6945d006d00660338018807b4a9c0278039800e0b82016c00705b9009e0138099004e03bc0a68005276a4e6438393a501be0032013c02d004e001c0168039008a01bc0a6930904d209cc01e80952552007c3c482e0808b019c016403d8c4200b201cc039007a011438f8039008a466c157930a807b00f45424045824600b201ecbff055e32d201cc02d029a02a401687450ad6021c00f860700ce1884b1880392cb200f42be850f008a296c5f3866f00d207d496e86c90fce0dda022c067052500f6033861f0c3607240bd80b5028100e66028cbb055e2a2a016c0d313c600b4990919a805b00b44f182b3151229342709321150900b60168cb713c634849909008805b0dbc0694027800e2372006c005004e01c4089800500ea009c03880ef001a05349c28007008900360778005001a454403a80c1004e01c4482800528a200e2006c027000a01340288027000a0104073800d007a492c5b2923d00ea03bc04c802d029900f602b817324910036002802701820034038945101de00e60a68bd9285e1f9a013c005007a00e4a458027000a00f47f78038807b000c01e4051800a01ea01ec005202e16ec0738007208608aca69904d00ea0dc410c87970f6600f415b4027800a044a006c075000b001c00682fb0009003604b80410bfe02c2002c051001a2d2c0068c05000a109c297808306a64ebc0408427000a020c078830b06a638ec425886500a2025c0298887176e009c39880890df604ec3254083801a014c4438be680d7190c9ec4053800a00340298c0301de4c4a029c00d012e202c0068051012e014c1a98eae80a70dbc006800518060144213804109c22adc078852f06162b2c9d7816700d60bc4029406b800a01440068427180613841948ab680a7014c566402780823004006c097001a048410a400d800a014404b842700820034035808301de2edc04282b10166009c3ee88650d52025c17a40858e62025c2138bb7050e15cc4258865010a022c15393e88117109c045808509c230fc31685f11985022e66e81071881020e035800d000a0144213830b29a6020c143842700a20014006806b0616534c0418097176e1cc42b9884b10ca021427f831f018a3374153832901160282042cadf020e2c12041c2b106360c6444188e5275d01ae006800500a2109c035808305620c640428ae901362ae2042c06b01060c6400682b10616014404b8887176e0014213862d16122b042f893af061a03640c3408380d6014404b8887176e00340028427010a020c316808d049217c463f832917010236041808500d6221c006800500a2092404b8bb7050e022e31685f1065a1cc421385730ca621141289303106604d49cb828d037e09a44018da7277e32f2041c06b061601444438005084e2d74620808315bd0216035830b00a2221c0068005084e010415380eb02ce0b64041c313185a03641948c2e80d701444438005001a109c041814d0f2232ec2138097176e1e440358c3481070ebc5c8852d19d901ae31685f1019500362138051000a02bc44380411a462e3458a8cb7063203c2002c0ef012e32d404b8d1f000a014404b808316a600341a9800723810016028809701062d4c006888d0fae1f2c3ed87c30fbe0d4c1af8007012e0104a7a80d715ae01445a980bb176e02145e8815701160afc04f88df17c205d4002806b0ca9022e56b82ef1cde08843148be0810b025c02094f5128601445a980bb010a1a5c0a18105072e089446f808b17c1003604b8083128602ec051808500820c2c0468697017253d40a18105044a0b2c374800d002601ac35040b9812e0c2c028808316a602ec05c8e5b0fba2194213813b0c9d020e05c8051012e2edc21382b1017e0c645618b0906a6020a05fc2b1012e109c43586270c5a038462540bb8176025c98540bb80a202e404b80bb0562466a05dc09707d22edc213804101760d841c340bb812e2edc1f495db0df6189c31680bb18c24f649da8ca304d20cec5da40bb812e466c3ee8865084e1aa205cc041012e346a057c097026501460428154801b0a74006805080d701ac82840a3800e01b404b80b100da1afa04bc153000e034422384270182025c0518293008230045f38b4b15a22fdc0f8862b2772336c5ec87e700964d0a051cfef0406021402080a2812f3fbc10180850082025c051c11d02e6588a04bc0d1012e0fb40a640978526030404c80d1010a039c04b814d125a1b343f3409781a24d0c05f80b901a2040c1018085029a02640708fcb022a1d4405d404d84ae01d2006c00d027d00e604b8067012e001c026803900ea5644b32810c812f001c90e804d007201d492e801904c6112c52d404da2b201d4003921d04aa013490e807504fe48c40e98838808b107c13f85bd023a011414d404d800e) (ReplayFast.packedGroup 6 0x2001c00180b5086e05f2000c0012642009c01d800a80032b4400081f1004e00940028013000200141a7800d004a00443998ad117b6003c5fa800908721b643d78bcd0442001c2824005800a0174006c00d0049004e5fa801100ae10e403c400d8022012402a8bf4801300149908001001a2f040138003000e00b4570400180c232d40008be701fe00ca000c019004e00240008cab002a00742f180330036004c392803f195a005ca718b730156159c781812b0a6e007a00bc009003a32ac000801b00661c9400c8027002600fc65685e3002a32bc298801716e602ac2b38f030256007e3b78c3518fa201c13983ff079e37740d3401799560004004801d003632bc29880330e4a00640138013007e32b42f18015002e0e643a081ff0006007c43488350ca230d431380e31bba046c014401f8066004c000801b0ee61f5407c801f01f900760048cab002a006400b8027000200cc00d8013003a193c5b9886929c61dcc3ea8caf01f203f4298801f87e606fc06493bf186a00ac659401d802a016200cc02f0006016c020903c802f00f400180272069005621c8032801f05fca48870f256a0b3c139940511f6030c2a8400b801e01d2000c039003a002c29e857700624ecc0038001009636cc0298045256222441e180350032005ca9992bf03560c5c238400b80a600c400e873b0c3a051c005801507ce008c42f80212aa5002e00f801d001600dc11483bf0062014caa9401f8c4600740058037003e1cec0c18424806f1cec27e40318062007400585470e76051c43a80cd03ce15f402181c901b900c6311800701e500760298007009e39640008051003900ae29f81ff0af6060429f81ff036606c428580c303ba0914339401b9632006c0158249180900ae0308d1f0056006e0048027180a011c0318037064a009c018800900ce32ec1a387df0ee607bc023801b19f630143eb93030fb61f0c3bf8c7902ae1a340268c510c86038c02f8065053d017e09c80611a3e1d040188009068e1f7c3ea842705fa33b405380ab172207fc96e95bd29c252946838d190a1e017c64b406780c2031a031cd25005e01f201bc0611a3e4c8c0308d1f00ba002465d8031172200dc67f8cfa806f2e44018800919760d1c3ef87730f0a1ccc0f7802719da02ac01b85671d2603ec0b58c51037e0654a2d863280c315ac002405d80064c84013825d197630140188b19000e00b2008c01118010106008804080b700440724037802200da005c0110015003e008800e8093004402980070c46000c2ff80491806009c4794055980a2d2c6d48be680a7001c17d401383ea004a028c011024d013e99180048003001c000401580220052026c2a5011d012e9908004809300440038049016900160088004808f2c646028073006100160138004802b103c0054005800a0052022c0050589010600280d2806f001431d4035800a0c7200fc01f0e8500ce0028a70806300145454025800a296a006c00514cd002e2288005800e534c002800d0082054caf580250062017402080050016003421a80c1072a0014006803b008204bc01a80df004e47041a68c9100d6012c6258f8d08e6042a018c00d008257ac07b831926f5009600680050082002c0a980c1006257ac07b803b0632009423d809d270a0a4a018d1f9086a09c2012c1530182009c0028031048500160128203000600140da8437006500960128033840602b4006402580060092004c011001100b618c9376802707bc57e4009962a002c00980070012340c02d84d31a19004e00493ac80172c5468d800909ba340a004c0090026009c004800b002b01fc023400b996e000c00292e9005a2c540058015009a348c5c680092c16346c39a80272bce324c04c933e802b0034001800903f603041bf401380260294b17813280270024013811f0012115a007c00508ad002600a8d230a8e0054691873b19d215e40079321196e002c68a8009171a14846908027002a348c00981f90fbe1dcc3c28177084e001454394f701560d343db8e931926071ca178c4c802b4c8465b8009171a002c68a80270a460052004c54900122a1c0028003006604e406081ae8013003c6909321196e2c540f88027002602443ef87d50ee61f6c3bf93b31a4615240058d1509b2343496e94a30e0a109c01b80cf01f206fc0e180a702e204e46748d850a3e00242644037962a05ac019d321196e4ecc691854903fe053ca378c93069e00ca007c00b1a2a009ca718b8d001e143c2a38d23002a4c8465b401583d60d4c64f400fa9c61d7c58a8cb7001e0134691400f8e821fcc00580070d7e539c416806d0d2201da005c01f002a14ec01b8d230da61cec007962309c6001c0e386bf112e002c02a400f802a2c5400780451a1900de00a800f1a1a00dca718045162900de58a8037009a32da01bd275002b00dc68d8d3f01ce005201bca87000a03bc65b80371a46100c0274037950e2c540068005006e060421e81fb162a0034001801f1a36037c1bf822f017a02dc030404f962a346c09984d700c63432026c027171a00dc0f887290dc60dbc2d583790fbe0034543812d19d100de0f88729004e1b8c1b785ab06f21f7c3c28b8d003e109c01b83e3009e340c0268d1b09c214bc79d8d2109ae066c0df8d0d02da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31251 : (runProg 6 (evenMask 217) (s31251,get4 s31251 0) p31251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h84 h86 h88 h90 h94 h100 h102 h108 h118 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,Z6744,(R u1 Z3 1)⟩,⟨(R u79 Z792 79),Z4638,(R Z7549 u88 88),(R u79 Z792 79)⟩,⟨Z1977,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1977,Z1977⟩,⟨(R (R Z2699 u84 84) u100 100),Z6055,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3874,Z6920,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z4862 u36 36) u100 100),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u44 Z2139 44),Z5656,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2988 u26 26),(R Z6196 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z380,Z4142,(R Z7151 u122 122),Z380⟩,⟨Z1388,(R Z5008 u76 76),Z1388,Z1388⟩,⟨Z2338,(R (R Z5770 u36 36) u100 100),Z2338,Z2338⟩,⟨(R u63 Z3247 63),(R Z6364 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4458,(R Z7321 u94 94),(R u79 Z648 79)⟩,⟨(R Z1655 u94 94),(R (R (R Z5148 u36 36) u100 100) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2505 u108 108),Z5848,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3451,(R Z6566 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3701,(R Z6768 u94 94),(R u65 Z27 65)⟩,⟨Z917,Z4688,(R Z7651 u122 122),Z917⟩,⟨Z2027,(R Z5306 u84 84),Z2027,Z2027⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6091,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z4002,(R Z6983 u94 94),(R u65 Z237 65)⟩,⟨Z1181,Z4883,Z1181,Z1181⟩,⟨Z2156,Z5694,Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R Z6222 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4186,(R (R Z7188 u82 82) u88 88),(R u1 Z420 1)⟩,⟨(R Z1416 u26 26),(R (R Z5025 u76 76) u102 102),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2357,(R (R Z5786 u36 36) u100 100),Z2357,Z2357⟩,⟨Z3264,(R Z6391 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z704,Z4502,(R Z7399 u88 88),Z704⟩,⟨(R Z1736 u36 36),Z5166,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2533 113),(R Z5951 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3500,Z6603,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3749,Z6819,(R u1 Z44 1)⟩,⟨Z971,Z4726,(R Z7706 u94 94),Z971⟩,⟨(R Z2055 u36 36),Z5463,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2850 127),Z6132,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4044,Z7016,(R u86 Z287 86)⟩,⟨Z1247,(R (R Z4912 u76 76) u102 102),Z1247,Z1247⟩,⟨Z2230,(R Z5722 u102 102),Z2230,Z2230⟩,⟨(R Z3122 u108 108),Z6260,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4234 u84 84),(R Z7228 u82 82),(R Z484 u26 26)⟩,⟨Z1493,(R Z5052 u76 76),Z1493,Z1493⟩,⟨Z2380,(R Z5803 u102 102),Z2380,Z2380⟩,⟨(R u127 Z3296 127),Z6454,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4554 u36 36) u100 100) u102 102),(R (R Z7501 u88 88) u94 94),(R u15 Z734 15)⟩,⟨Z1809,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1809,Z1809⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5990,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3572,(R Z6652 u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,Z6865,(R u65 Z117 65)⟩,⟨Z987,(R Z4778 u84 84),Z7756,Z987⟩,⟨Z2105,Z5504,Z2105,Z2105⟩,⟨(R Z2910 u88 88),(R Z6168 u122 122),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4096 u76 76),(R (R Z7094 u88 88) u122 122),(R u79 Z344 79)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R Z4956 u36 36) u76 76) u100 100),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u44 Z2261 44),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3175,Z6312,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),Z4360,(R Z7272 u82 82),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5099,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5825,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,Z6536,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),(R Z4592 u102 102),(R Z7522 u88 88),(R u79 Z755 79)⟩,⟨(R Z1918 u102 102),(R Z5254 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2645,(R Z6026 u122 122),Z2645,Z2645⟩,⟨Z3619,Z6713,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R Z6749 u82 82),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4648,(R Z7561 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1998,(R (R Z5279 u84 84) u102 102),Z1998,Z1998⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6064,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3880,(R Z6949 u88 88),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1141,(R (R Z4866 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2144,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2144,Z2144⟩,⟨Z3018,(R Z6202 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z392,(R Z4154 u102 102),Z7160,Z392⟩,⟨Z1393,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1393,Z1393⟩,⟨Z2344,(R (R Z5774 u36 36) u100 100),Z2344,Z2344⟩,⟨(R u127 Z3251 127),(R Z6370 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,Z4468,Z7340,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5152 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),Z5858,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3460,Z6572,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,Z6776,(R u65 Z31 65)⟩,⟨Z938,Z4700,Z7670,Z938⟩,⟨Z2032,(R Z5310 u84 84),Z2032,Z2032⟩,⟨(R u63 Z2808 63),(R Z6102 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z251,(R Z4014 u102 102),(R Z6989 u94 94),Z251⟩,⟨Z1190,Z4891,Z1190,Z1190⟩,⟨Z2180,Z5707,Z2180,Z2180⟩,⟨Z3082,(R (R Z6232 u82 82) u122 122),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),(R Z4202 u84 84),(R (R Z7203 u82 82) u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1433 90),(R Z5030 u76 76),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2361,(R Z5790 u102 102),Z2361,Z2361⟩,⟨(R u63 Z3268 63),Z6410,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z712,Z4512,(R Z7408 u88 88),Z712⟩,⟨(R (R Z1761 u100 100) u102 102),Z5175,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),Z5959,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3521,Z6618,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R Z6828 u122 122),(R u65 Z65 65)⟩,⟨Z975,(R (R Z4734 u76 76) u84 84),(R Z7714 u94 94),Z975⟩,⟨Z2066,(R (R Z5468 u36 36) u100 100),Z2066,Z2066⟩,⟨Z2878,Z6140,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4056 u76 76) u84 84),(R (R Z7039 u82 82) u88 88),(R u15 Z308 15)⟩,⟨(R u90 Z1262 90),(R (R Z4922 u76 76) u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2238 u108 108),Z5727,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3127 63),Z6270,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4244 u84 84),(R Z7235 u82 82),(R u90 Z495 90)⟩,⟨(R Z1497 u94 94),(R Z5062 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2387,(R Z5809 u102 102),Z2387,Z2387⟩,⟨(R u127 Z3300 127),Z6482,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4566 u36 36) u100 100),(R Z7505 u88 88),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),(R Z5221 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2606 49),Z5996,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3585,Z6664,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R Z6884 u82 82),(R u65 Z128 65)⟩,⟨Z1023,(R Z4804 u102 102),(R Z7767 u122 122),Z1023⟩,⟨Z2112,Z5604,Z2112,Z2112⟩,⟨(R u49 Z2930 49),(R Z6176 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z359,(R Z4106 u76 76),(R Z7120 u94 94),Z359⟩,⟨Z1355,(R Z4965 u76 76),Z1355,Z1355⟩,⟨Z2295,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2295,Z2295⟩,⟨(R Z3201 u54 54),Z6328,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z579,Z4424,(R (R Z7291 u82 82) u122 122),Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5131,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5830,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,Z6542,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z760 15),(R Z4602 u102 102),(R Z7527 u88 88),(R u15 Z760 15)⟩,⟨Z1923,(R (R Z5259 u84 84) u102 102),Z1923,Z1923⟩,⟨Z2669,Z6032,Z2669,Z2669⟩,⟨Z3635,(R Z6720 u94 94),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R Z6754 u82 82),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4664,Z7590,(R u113 (R u65 Z853 65) 113)⟩,⟨Z2006,(R (R Z5283 u84 84) u102 102),Z2006,Z2006⟩,⟨(R u113 Z2738 113),Z6075,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R Z6955 u88 88),(R u1 Z206 1)⟩,⟨Z1154,(R Z4873 u102 102),Z1154,Z1154⟩,⟨(R u44 Z2148 44),(R (R Z5668 u36 36) u100 100),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3045 127),(R Z6207 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z401,Z4168,(R (R Z7174 u82 82) u88 88),Z401⟩,⟨Z1401,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1401,Z1401⟩,⟨Z2349,(R (R Z5778 u36 36) u100 100),Z2349,Z2349⟩,⟨(R u127 Z3255 127),(R Z6375 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,(R (R Z4476 u36 36) u100 100),(R Z7346 u94 94),Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5156 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z5864,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,Z6586,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,(R Z6794 u88 88),(R u1 Z36 1)⟩,⟨Z960,Z4710,(R Z7690 u94 94),Z960⟩,⟨Z2039,(R (R Z5444 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u63 Z2826 63),Z6108,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z271 u22 22),Z4022,Z6995,(R Z271 u22 22)⟩,⟨Z1200,Z4895,Z1200,Z1200⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5711 u36 36) u100 100),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u44 Z3088 44),Z6244,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4210 u84 84),(R (R Z7207 u82 82) u88 88),(R u65 Z447 65)⟩,⟨Z1455,(R Z5034 u76 76),Z1455,Z1455⟩,⟨Z2365,(R Z5794 u102 102),Z2365,Z2365⟩,⟨(R u63 Z3272 63),Z6420,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4530,(R Z7440 u94 94),(R Z720 u94 94)⟩,⟨Z1783,Z5185,Z1783,Z1783⟩,⟨(R u49 Z2543 49),(R Z5964 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3540,(R Z6628 u122 122),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3764,(R (R Z6838 u94 94) u122 122),(R Z87 u82 82)⟩,⟨Z979,(R Z4748 u76 76),Z7733,Z979⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5472 u36 36) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2883 u54 54),Z6147,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4076 u76 76),(R Z7083 u88 88),(R u15 Z320 15)⟩,⟨(R u90 Z1268 90),(R (R (R (R Z4927 u36 36) u76 76) u84 84) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2245 44),Z5739,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3152 127),Z6282,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4328,(R (R Z7241 u82 82) u94 94),(R u90 Z505 90)⟩,⟨Z1510,(R Z5066 u84 84),Z1510,Z1510⟩,⟨(R Z2396 u102 102),(R Z5813 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3320,(R Z6495 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4574 u36 36) u100 100),(R (R Z7511 u88 88) u122 122),(R u79 Z747 79)⟩,⟨Z1873,(R Z5243 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2622 113),Z6003,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3596,Z6691,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3847,Z6894,Z141⟩,⟨(R Z1048 u22 22),(R (R Z4849 u36 36) u100 100),(R Z7841 u122 122),(R Z1048 u22 22)⟩,⟨Z2130,(R (R Z5610 u36 36) u100 100),Z2130,Z2130⟩,⟨(R u113 Z2955 113),(R Z6182 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z369,(R Z4114 u76 76),(R (R Z7127 u94 94) u122 122),Z369⟩,⟨Z1364,(R Z4989 u76 76),Z1364,Z1364⟩,⟨Z2317,(R (R Z5762 u36 36) u100 100),Z2317,Z2317⟩,⟨(R u118 Z3217 118),(R Z6347 u122 122),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z586,(R Z4434 u102 102),(R (R Z7309 u88 88) u94 94),Z586⟩,⟨Z1617,Z5137,Z1617,Z1617⟩,⟨(R u44 Z2467 44),Z5835,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3395,Z6547,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z764 15),(R Z4610 u102 102),(R Z7532 u88 88),(R u15 Z764 15)⟩,⟨Z1929,(R Z5266 u84 84),Z1929,Z1929⟩,⟨(R Z2673 u36 36),Z6038,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3642,Z6732,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R Z6761 u82 82),(R u65 Z23 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4678,Z7643,(R (R Z886 u22 22) u26 26)⟩,⟨Z2015,(R Z5295 u84 84),Z2015,Z2015⟩,⟨(R u113 Z2745 113),Z6080,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3982 u84 84),Z6974,(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),Z4879,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2152 44),(R Z5678 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3056 127),(R Z6212 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4176,(R Z7180 u82 82),(R Z405 u88 88)⟩,⟨Z1411,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1411,Z1411⟩,⟨Z2353,(R (R Z5782 u36 36) u100 100),Z2353,Z2353⟩,⟨(R u127 Z3259 127),(R Z6386 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,Z4484,Z7374,Z695⟩,⟨Z1712,(R Z5162 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2529 113),(R Z5887 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3493,(R Z6598 u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R Z6799 u88 88),(R u1 Z40 1)⟩,⟨(R Z965 u84 84),Z4718,(R (R Z7696 u94 94) u122 122),(R Z965 u84 84)⟩,⟨Z2046,Z5457,Z2046,Z2046⟩,⟨(R u127 Z2841 127),(R Z6116 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4034,Z7002,(R u86 Z276 86)⟩,⟨(R Z1204 u22 22),(R Z4906 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2191 44),(R (R Z5715 u36 36) u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6254,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z459,(R (R Z4220 u84 84) u102 102),(R (R (R Z7214 u82 82) u88 88) u122 122),Z459⟩,⟨Z1470,(R Z5045 u76 76),Z1470,Z1470⟩,⟨Z2371,(R Z5798 u102 102),Z2371,Z2371⟩,⟨(R u127 Z3292 127),Z6436,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4544,(R (R Z7490 u88 88) u94 94),(R u15 Z726 15)⟩,⟨(R Z1788 u36 36),Z5191,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2550 49),(R Z5974 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3555,Z6640,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R Z6847 u122 122),(R u1 Z100 1)⟩,⟨Z983,(R Z4773 u84 84),Z7748,Z983⟩,⟨Z2083,Z5481,Z2083,Z2083⟩,⟨(R u118 Z2888 118),Z6159,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7088 u88 88),(R u79 Z335 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z4934 u76 76) u84 84),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u44 Z2252 44),Z5750,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3163 127),(R Z6294 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4340,(R Z7250 u82 82),(R u15 Z519 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5072 u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2401,Z5817,Z2401,Z2401⟩,⟨Z3326,(R Z6522 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4584 u36 36) u100 100),(R (R Z7515 u88 88) u94 94),(R u79 Z751 79)⟩,⟨Z1896,(R Z5247 u84 84),Z1896,Z1896⟩,⟨(R u113 Z2633 113),Z6016,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,(R Z6700 u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3861,(R (R Z6903 u82 82) u88 88),(R Z164 u36 36)⟩,⟨(R u86 Z1057 86),Z4857,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2135,(R (R Z5616 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2968,(R (R Z6190 u82 82) u94 94),Z2968,Z2968⟩⟩,⟨⟨Z376,(R Z4122 u84 84),Z7134,Z376⟩,⟨Z1370,(R Z5000 u76 76),Z1370,Z1370⟩,⟨Z2327,(R (R Z5766 u36 36) u100 100),Z2327,Z2327⟩,⟨(R u63 Z3235 63),(R (R Z6358 u88 88) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4444,(R Z7313 u88 88),(R u15 Z634 15)⟩,⟨Z1630,Z5144,Z1630,Z1630⟩,⟨(R Z2501 u108 108),Z5840,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3417,Z6556,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z768 15),(R Z4620 u102 102),(R Z7543 u88 88),(R u15 Z768 15)⟩,⟨Z1937,(R (R (R Z5270 u36 36) u84 84) u100 100),Z1937,Z1937⟩,⟨(R Z2695 u84 84),(R Z6046 u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3649,Z6738,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,Z6745,(R u1 Z4 1)⟩,⟨(R u79 Z793 79),Z4640,(R (R Z7551 u88 88) u122 122),(R u79 Z793 79)⟩,⟨Z1978,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1978,Z1978⟩,⟨Z2700,(R Z6059 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3875,Z6929,(R (R Z190 u84 84) u100 100)⟩,⟨Z1129,(R (R Z4863 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u44 Z2140 44),Z5659,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2989 u26 26),(R Z6198 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z383,Z4146,Z7154,Z383⟩,⟨Z1389,(R Z5009 u76 76),Z1389,Z1389⟩,⟨Z2339,(R (R Z5771 u36 36) u100 100),Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R Z6366 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4460,Z7333,(R u79 Z656 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5149 u36 36) u100 100),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2509 49),Z5849,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3452,(R Z6567 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,Z6769,(R u65 Z28 65)⟩,⟨Z922,Z4692,(R Z7659 u122 122),Z922⟩,⟨Z2028,(R Z5307 u84 84),Z2028,Z2028⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6092,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4004,(R Z6984 u94 94),(R u65 Z238 65)⟩,⟨Z1187,Z4885,Z1187,Z1187⟩,⟨Z2167,Z5703,Z2167,Z2167⟩,⟨Z3071,(R Z6223 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z421 1),Z4188,(R (R Z7191 u82 82) u94 94),(R u1 Z421 1)⟩,⟨(R u90 Z1421 90),(R (R Z5026 u76 76) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2358,(R (R Z5787 u36 36) u100 100),Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R (R Z6398 u88 88) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z706,Z4504,(R (R Z7400 u88 88) u94 94),Z706⟩,⟨Z1737,Z5167,Z1737,Z1737⟩,⟨(R u113 Z2534 113),Z5955,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3505,Z6604,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z6822,(R u1 Z45 1)⟩,⟨Z972,Z4728,(R Z7708 u94 94),Z972⟩,⟨(R Z2056 u36 36),(R (R (R Z5464 u36 36) u100 100) u102 102),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u127 Z2852 127),Z6134,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4046,Z7018,(R u86 Z290 86)⟩,⟨(R Z1257 u26 26),(R Z4917 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2235,(R Z5723 u102 102),Z2235,Z2235⟩,⟨(R (R Z3123 u108 108) u122 122),Z6262,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4238 u84 84),(R Z7229 u82 82),(R Z485 u26 26)⟩,⟨(R Z1494 u94 94),(R Z5056 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2381,(R Z5805 u102 102),Z2381,Z2381⟩,⟨(R u127 Z3297 127),Z6455,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4556 u36 36) u100 100) u102 102),(R Z7502 u88 88),(R u15 Z735 15)⟩,⟨Z1811,(R Z5215 u84 84),Z1811,Z1811⟩,⟨Z2594,Z5991,Z2594,Z2594⟩,⟨Z3575,Z6658,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,Z6866,(R u65 Z118 65)⟩,⟨Z988,(R Z4780 u84 84),(R Z7758 u122 122),Z988⟩,⟨Z2107,(R (R Z5598 u36 36) u100 100),Z2107,Z2107⟩,⟨Z2912,(R Z6170 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),(R Z4098 u76 76),(R Z7107 u94 94),(R u79 Z346 79)⟩,⟨Z1341,(R (R Z4957 u76 76) u102 102),Z1341,Z1341⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3177,Z6314,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),Z4364,(R Z7274 u82 82),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5101,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5826,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3359,Z6538,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R Z4594 u102 102),(R Z7523 u88 88),(R u79 Z757 79)⟩,⟨(R Z1919 u102 102),(R Z5256 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2647,(R Z6027 u122 122),Z2647,Z2647⟩,⟨Z3620,(R Z6714 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R (R Z6750 u82 82) u88 88),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4652,(R (R Z7563 u88 88) u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,(R (R Z5280 u84 84) u102 102),Z2001,Z2001⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6066,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z194,Z3881,(R Z6950 u88 88),Z194⟩,⟨Z1142,(R (R Z4867 u36 36) u100 100),Z1142,Z1142⟩,⟨Z2145,(R (R Z5664 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u63 Z3024 63),(R Z6203 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z394,(R Z4156 u102 102),(R Z7162 u122 122),Z394⟩,⟨Z1394,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1394,Z1394⟩,⟨Z2345,(R (R Z5775 u36 36) u100 100),Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z6371 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,Z4470,(R Z7343 u94 94),Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5153 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),Z5859,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3462,Z6576,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R Z6778 u122 122),(R u65 Z32 65)⟩,⟨Z939,Z4704,(R Z7672 u122 122),Z939⟩,⟨Z2033,(R Z5312 u84 84),Z2033,Z2033⟩,⟨(R u63 Z2814 63),(R Z6103 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z262,(R Z4016 u102 102),(R (R Z6991 u94 94) u122 122),Z262⟩,⟨Z1191,Z4892,Z1191,Z1191⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R (R Z5708 u36 36) u100 100) u102 102),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u44 Z3085 44),Z6234,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4204 u84 84),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u65 Z440 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5031 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2362,(R Z5791 u102 102),Z2362,Z2362⟩,⟨(R u63 Z3269 63),Z6411,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,(R (R Z4516 u36 36) u100 100),(R Z7412 u94 94),Z715⟩,⟨(R Z1762 u100 100),Z5177,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2538 113),Z5960,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3522,Z6619,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R Z6829 u94 94),(R u65 Z66 65)⟩,⟨Z976,(R Z4740 u76 76),(R Z7715 u94 94),Z976⟩,⟨Z2076,(R (R Z5469 u36 36) u100 100),Z2076,Z2076⟩,⟨(R Z2880 u54 54),Z6143,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4064 u76 76),(R (R Z7042 u82 82) u94 94),(R u15 Z309 15)⟩,⟨(R u90 Z1264 90),(R (R Z4924 u76 76) u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2240 u108 108),Z5733,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3128 63),Z6272,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4248 u84 84),(R (R Z7237 u82 82) u122 122),(R u90 Z502 90)⟩,⟨Z1499,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1499,Z1499⟩,⟨Z2390,(R Z5810 u102 102),Z2390,Z2390⟩,⟨Z3316,Z6483,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4568 u36 36) u100 100),(R Z7506 u88 88),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),(R Z5236 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2608 49),Z5998,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3589,(R Z6670 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R Z6887 u88 88),(R u65 Z129 65)⟩,⟨(R Z1044 u22 22),Z4811,Z7799,(R Z1044 u22 22)⟩,⟨Z2113,Z5606,Z2113,Z2113⟩,⟨(R u49 Z2932 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z363,(R Z4108 u76 76),(R Z7121 u94 94),Z363⟩,⟨Z1356,(R Z4980 u76 76),Z1356,Z1356⟩,⟨Z2300,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2300,Z2300⟩,⟨(R Z3202 u54 54),Z6336,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u44 Z580 44),Z4426,(R Z7293 u88 88),(R u44 Z580 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5134,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2454,Z5831,Z2454,Z2454⟩,⟨Z3380,Z6543,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z761 15),(R Z4604 u102 102),(R Z7528 u88 88),(R u15 Z761 15)⟩,⟨Z1925,(R Z5261 u84 84),Z1925,Z1925⟩,⟨(R Z2670 u36 36),(R Z6034 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3637,Z6721,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R Z6755 u82 82),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4668,(R Z7633 u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2007,(R (R Z5284 u84 84) u102 102),Z2007,Z2007⟩,⟨(R u113 Z2739 113),Z6076,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3976 u76 76),(R Z6956 u88 88),(R u1 Z213 1)⟩,⟨Z1167,(R Z4874 u102 102),Z1167,Z1167⟩,⟨(R u44 Z2149 44),(R (R Z5669 u36 36) u100 100),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3049 127),(R Z6208 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4170,(R Z7176 u82 82),(R Z402 u88 88)⟩,⟨Z1402,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1402,Z1402⟩,⟨Z2350,(R (R Z5779 u36 36) u100 100),Z2350,Z2350⟩,⟨(R u127 Z3256 127),(R Z6378 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,(R Z4478 u102 102),(R Z7349 u94 94),Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5158 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z5868,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,Z6588,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R (R Z6795 u88 88) u94 94),(R u1 Z37 1)⟩,⟨Z961,Z4712,(R Z7691 u94 94),Z961⟩,⟨Z2040,Z5447,Z2040,Z2040⟩,⟨(R u127 Z2834 127),Z6112,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4024,Z6997,(R Z272 u22 22)⟩,⟨Z1201,Z4898,Z1201,Z1201⟩,⟨(R Z2187 u122 122),(R (R Z5712 u36 36) u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u44 Z3091 44),Z6246,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4212 u84 84),(R (R Z7208 u82 82) u88 88),(R u65 Z449 65)⟩,⟨Z1456,(R Z5040 u76 76),Z1456,Z1456⟩,⟨Z2366,(R Z5795 u102 102),Z2366,Z2366⟩,⟨(R u63 Z3273 63),Z6423,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4534,(R (R Z7443 u94 94) u122 122),(R Z721 u94 94)⟩,⟨Z1785,Z5186,Z1785,Z1785⟩,⟨(R u49 Z2544 49),Z5966,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3547,Z6631,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z6841,Z88⟩,⟨Z980,(R Z4749 u76 76),Z7741,Z980⟩,⟨(R Z2080 u102 102),(R Z5477 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2884,Z6148,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z328 79),(R Z4078 u76 76),(R (R Z7084 u88 88) u94 94),(R u79 Z328 79)⟩,⟨(R u90 Z1271 90),(R (R (R Z4928 u76 76) u84 84) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2246 44),Z5747,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3153 127),(R Z6290 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4330 u36 36) u100 100),(R (R Z7245 u82 82) u94 94),(R Z507 u76 76)⟩,⟨Z1516,(R Z5069 u84 84),Z1516,Z1516⟩,⟨(R Z2398 u102 102),(R Z5814 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3323,(R Z6498 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4576 u36 36) u100 100),(R (R Z7512 u88 88) u94 94),(R u79 Z748 79)⟩,⟨Z1885,(R Z5244 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2623 113),Z6007,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3602,Z6692,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z158,Z3848,Z6895,Z158⟩,⟨(R u86 Z1051 86),(R Z4850 u102 102),(R Z7850 u122 122),(R u86 Z1051 86)⟩,⟨Z2131,(R (R Z5611 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u113 Z2956 113),(R Z6184 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z372,(R Z4116 u76 76),Z7130,Z372⟩,⟨Z1366,(R Z4990 u76 76),Z1366,Z1366⟩,⟨Z2318,(R (R Z5763 u36 36) u100 100),Z2318,Z2318⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6350 u88 88),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z618,(R Z4436 u102 102),(R Z7310 u88 88),Z618⟩,⟨Z1621,(R (R Z5138 u36 36) u100 100),Z1621,Z1621⟩,⟨Z2478,Z5836,Z2478,Z2478⟩,⟨Z3397,Z6548,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z765 15),(R Z4612 u102 102),(R Z7535 u88 88),(R u15 Z765 15)⟩,⟨Z1931,(R Z5267 u84 84),Z1931,Z1931⟩,⟨Z2678,Z6039,Z2678,Z2678⟩,⟨Z3644,(R Z6734 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R (R Z6763 u82 82) u122 122),(R u65 Z24 65)⟩,⟨(R Z887 u22 22),Z4680,Z7644,(R Z887 u22 22)⟩,⟨Z2016,(R Z5296 u84 84),Z2016,Z2016⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6087,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3992,Z6975,(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),Z4880,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2153,Z5681,Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R Z6218 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4178,(R Z7181 u82 82),Z406⟩,⟨Z1412,(R (R Z5021 u76 76) u102 102),Z1412,Z1412⟩,⟨Z2354,(R (R Z5783 u36 36) u100 100),Z2354,Z2354⟩,⟨(R u127 Z3260 127),(R Z6387 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z696,Z4496,Z7380,Z696⟩,⟨(R Z1733 u36 36),(R Z5163 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2530 113),Z5914,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,(R Z6599 u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z6802 u88 88),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),Z4720,(R Z7697 u94 94),(R Z966 u84 84)⟩,⟨Z2050,Z5459,Z2050,Z2050⟩,⟨(R u127 Z2846 127),Z6120,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4036,Z7009,(R u86 Z281 86)⟩,⟨(R Z1205 u22 22),(R Z4909 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2197 44),(R (R Z5716 u36 36) u100 100),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3119 u122 122),Z6255,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z472,(R Z4224 u84 84),(R (R Z7216 u82 82) u94 94),Z472⟩,⟨Z1471,(R Z5047 u76 76),Z1471,Z1471⟩,⟨Z2375,(R Z5800 u102 102),Z2375,Z2375⟩,⟨(R u127 Z3293 127),Z6440,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4546,(R Z7491 u88 88),(R u15 Z728 15)⟩,⟨(R Z1789 u36 36),Z5192,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2551 49),(R Z5975 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3557,Z6643,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R Z6855 u122 122),(R u1 Z104 1)⟩,⟨Z984,(R (R (R Z4774 u36 36) u84 84) u100 100),Z7750,Z984⟩,⟨Z2084,Z5491,Z2084,Z2084⟩,⟨(R u118 Z2896 118),Z6160,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4086 u76 76) u102 102),(R Z7089 u88 88),(R u79 Z340 79)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z4935 u76 76) u84 84),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u44 Z2254 44),Z5751,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3164 127),(R Z6295 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4348,(R Z7254 u82 82),(R u15 Z531 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5090,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5818,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,(R (R Z6531 u94 94) u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4586 u36 36) u100 100),(R (R Z7518 u88 88) u94 94),(R u79 Z752 79)⟩,⟨Z1897,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2634 113),Z6018,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,(R Z6706 u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3866,(R (R Z6906 u82 82) u94 94),(R Z165 u36 36)⟩,⟨Z1063,(R (R (R Z4859 u36 36) u100 100) u102 102),Z1063,Z1063⟩,⟨Z2136,Z5636,Z2136,Z2136⟩,⟨Z2977,(R (R Z6191 u82 82) u94 94),Z2977,Z2977⟩⟩,⟨⟨Z377,(R Z4124 u84 84),(R Z7136 u122 122),Z377⟩,⟨Z1371,(R Z5001 u76 76),Z1371,Z1371⟩,⟨Z2328,(R (R Z5767 u36 36) u100 100),Z2328,Z2328⟩,⟨(R u63 Z3238 63),(R (R Z6359 u88 88) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4450,(R Z7316 u88 88),(R u79 Z645 79)⟩,⟨Z1631,Z5145,Z1631,Z1631⟩,⟨(R Z2502 u108 108),Z5841,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3418,Z6558,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z786 79),Z4628,(R (R Z7545 u88 88) u122 122),(R u79 Z786 79)⟩,⟨Z1939,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1939,Z1939⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6047 u88 88),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3651,Z6739,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R Z6747 u122 122),(R u1 Z5 1)⟩,⟨(R u79 Z794 79),Z4644,(R Z7553 u88 88),(R u79 Z794 79)⟩,⟨Z1989,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1989,Z1989⟩,⟨(R u49 Z2718 49),Z6062,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3878,(R Z6947 u88 88),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1130,(R (R Z4864 u36 36) u100 100),Z1130,Z1130⟩,⟨Z2141,Z5660,Z2141,Z2141⟩,⟨(R Z2990 u26 26),(R Z6199 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z386,(R (R Z4150 u36 36) u100 100),(R Z7157 u122 122),Z386⟩,⟨Z1390,(R Z5010 u76 76),Z1390,Z1390⟩,⟨Z2342,(R (R Z5772 u36 36) u100 100),Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z6367 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4464,Z7335,(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),(R (R Z5150 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2510 49),Z5853,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3456,(R Z6568 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,Z6771,(R u65 Z29 65)⟩,⟨Z934,Z4696,Z7663,Z934⟩,⟨Z2029,(R Z5308 u84 84),Z2029,Z2029⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6098 u122 122),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z4006,(R Z6985 u94 94),(R u65 Z239 65)⟩,⟨Z1188,Z4886,Z1188,Z1188⟩,⟨Z2169,Z5704,Z2169,Z2169⟩,⟨Z3073,(R (R Z6230 u82 82) u122 122),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z426 1),(R Z4194 u84 84),(R Z7195 u82 82),(R u1 Z426 1)⟩,⟨(R u90 Z1424 90),(R (R Z5027 u76 76) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2359,(R (R Z5788 u36 36) u100 100),Z2359,Z2359⟩,⟨(R u63 Z3266 63),(R (R Z6399 u88 88) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,Z4508,(R Z7404 u88 88),Z708⟩,⟨(R (R Z1759 u100 100) u102 102),Z5173,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2535 113),Z5957,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3506,Z6608,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,Z6825,(R u65 Z62 65)⟩,⟨Z973,Z4732,(R Z7709 u94 94),Z973⟩,⟨Z2064,(R (R Z5466 u36 36) u100 100),Z2064,Z2064⟩,⟨Z2855,Z6136,Z2855,Z2855⟩⟩,⟨⟨(R Z295 u102 102),Z4048,(R Z7021 u122 122),(R Z295 u102 102)⟩,⟨(R Z1259 u26 26),(R Z4919 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2236 u108 108),(R Z5724 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,Z6264,Z3124,Z3124⟩⟩,⟨⟨(R u90 Z491 90),(R Z4240 u84 84),(R Z7230 u82 82),(R u90 Z491 90)⟩,⟨(R Z1495 u94 94),(R Z5058 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2384,(R Z5806 u102 102),Z2384,Z2384⟩,⟨(R u127 Z3298 127),Z6460,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4560 u36 36) u100 100),(R Z7503 u88 88),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),(R Z5218 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),Z5992,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,Z6660,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R Z6873 u122 122),(R u65 Z126 65)⟩,⟨Z989,(R Z4782 u84 84),Z7763,Z989⟩,⟨Z2108,(R Z5599 u102 102),Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R Z6172 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,(R Z4100 u76 76),(R Z7117 u122 122),Z349⟩,⟨Z1343,(R Z4963 u76 76),Z1343,Z1343⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3196,Z6316,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),Z4368,(R Z7275 u82 82),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5116,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5827,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,Z6539,Z3372,Z3372⟩⟩,⟨⟨Z758,(R Z4596 u102 102),(R Z7524 u88 88),Z758⟩,⟨(R Z1920 u102 102),(R Z5257 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2665,(R Z6028 u122 122),Z2665,Z2665⟩,⟨Z3632,(R Z6717 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R Z6752 u82 82),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4660,(R (R Z7565 u88 88) u122 122),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,(R (R Z5281 u84 84) u102 102),Z2002,Z2002⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6068,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R Z6951 u88 88),(R u1 Z200 1)⟩,⟨Z1151,(R Z4868 u102 102),Z1151,Z1151⟩,⟨Z2146,(R (R Z5665 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u63 Z3025 63),(R Z6204 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z397,Z4160,(R Z7169 u122 122),Z397⟩,⟨Z1399,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1399,Z1399⟩,⟨Z2347,(R (R Z5776 u36 36) u100 100),Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z6372 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,Z4472,(R Z7344 u94 94),Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5154 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z5860,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,Z6578,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R Z6779 u88 88),(R u65 Z34 65)⟩,⟨Z940,Z4706,(R Z7688 u94 94),Z940⟩,⟨Z2034,Z5432,Z2034,Z2034⟩,⟨(R u63 Z2815 63),(R Z6104 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4018,Z6993,(R Z268 u22 22)⟩,⟨Z1192,Z4893,Z1192,Z1192⟩,⟨(R Z2184 u108 108),(R (R Z5709 u36 36) u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3086,(R Z6238 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),(R Z4206 u84 84),(R (R Z7205 u82 82) u88 88),(R u65 Z441 65)⟩,⟨Z1447,(R Z5032 u76 76),Z1447,Z1447⟩,⟨Z2363,(R Z5792 u102 102),Z2363,Z2363⟩,⟨(R u63 Z3270 63),Z6414,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4518 u102 102),(R Z7434 u94 94),(R Z718 u94 94)⟩,⟨(R Z1763 u102 102),Z5179,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2540 113),(R Z5962 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,Z6620,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z6832 u94 94),(R u65 Z68 65)⟩,⟨Z977,(R (R (R Z4741 u36 36) u76 76) u100 100),(R (R Z7722 u94 94) u122 122),Z977⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5470 u36 36) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2881 u54 54),Z6144,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4072 u76 76),(R (R Z7052 u82 82) u122 122),(R u15 Z315 15)⟩,⟨(R u90 Z1265 90),(R (R Z4925 u76 76) u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2241,Z5735,Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z6278,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z503,(R Z4250 u84 84),(R (R Z7238 u82 82) u94 94),Z503⟩,⟨Z1503,(R (R Z5064 u84 84) u102 102),Z1503,Z1503⟩,⟨Z2393,(R Z5811 u102 102),Z2393,Z2393⟩,⟨Z3317,(R Z6490 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4570 u36 36) u100 100),(R Z7508 u88 88),(R u79 Z745 79)⟩,⟨Z1817,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z5999,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,(R Z6671 u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R Z6890 u94 94),(R u65 Z130 65)⟩,⟨(R Z1045 u22 22),Z4836,(R Z7831 u122 122),(R Z1045 u22 22)⟩,⟨Z2115,Z5607,Z2115,Z2115⟩,⟨(R u113 Z2952 113),(R (R Z6179 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z365,(R Z4110 u76 76),(R Z7124 u94 94),Z365⟩,⟨Z1357,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1357,Z1357⟩,⟨Z2303,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2303,Z2303⟩,⟨(R Z3203 u54 54),Z6338,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u44 Z581 44),Z4428,(R Z7307 u88 88),(R u44 Z581 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5135,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u44 Z2465 44),Z5832,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3392,Z6544,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z762 15),(R Z4606 u102 102),(R (R Z7530 u88 88) u122 122),(R u15 Z762 15)⟩,⟨Z1926,(R Z5264 u84 84),Z1926,Z1926⟩,⟨(R Z2671 u36 36),(R Z6035 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3639,Z6727,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z6756 u82 82),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4672,(R Z7634 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2009,(R Z5287 u84 84),Z2009,Z2009⟩,⟨(R u113 Z2743 113),Z6078,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3978,(R (R Z6958 u88 88) u122 122),(R u65 Z221 65)⟩,⟨Z1168,Z4877,Z1168,Z1168⟩,⟨(R u44 Z2150 44),(R (R Z5670 u36 36) u100 100),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3050 127),(R Z6210 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4172,(R (R Z7177 u82 82) u94 94),(R Z403 u88 88)⟩,⟨Z1403,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1403,Z1403⟩,⟨Z2351,(R (R Z5780 u36 36) u100 100),Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R Z6379 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,(R Z4480 u102 102),Z7359,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5160 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z5869,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,Z6590,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R Z6796 u88 88),(R u1 Z38 1)⟩,⟨Z963,Z4714,(R Z7693 u94 94),Z963⟩,⟨Z2044,(R (R Z5454 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u127 Z2837 127),(R Z6114 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z273 u22 22),Z4028,(R Z7000 u122 122),(R Z273 u22 22)⟩,⟨Z1202,Z4901,Z1202,Z1202⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5713 u36 36) u100 100),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3106,Z6248,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4216 u36 36) u84 84) u100 100),(R (R Z7211 u82 82) u88 88),(R u65 Z450 65)⟩,⟨Z1464,(R Z5042 u76 76),Z1464,Z1464⟩,⟨Z2367,(R Z5796 u102 102),Z2367,Z2367⟩,⟨(R u63 Z3274 63),Z6424,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4538,Z7446,(R Z722 u94 94)⟩,⟨(R Z1786 u36 36),Z5188,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2545 49),Z5968,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3551,Z6632,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,Z6842,(R u1 Z91 1)⟩,⟨Z981,(R (R Z4758 u36 36) u100 100),Z7742,Z981⟩,⟨(R Z2081 u100 100),(R Z5478 u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2885 u54 54),Z6155,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4080 u76 76),(R Z7085 u88 88),(R u79 Z331 79)⟩,⟨Z1287,(R (R Z4930 u76 76) u84 84),Z1287,Z1287⟩,⟨(R u44 Z2248 44),Z5748,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3154 127),(R Z6291 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R (R Z4332 u36 36) u100 100),(R (R (R Z7247 u82 82) u94 94) u122 122),Z512⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5070 u84 84),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2399 u102 102),(R Z5815 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3324,(R Z6507 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4578 u36 36) u100 100),(R (R Z7513 u88 88) u94 94),(R u79 Z749 79)⟩,⟨Z1893,(R Z5245 u84 84),Z1893,Z1893⟩,⟨(R u113 Z2624 113),Z6008,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3613,(R Z6698 u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z162,Z3849,(R Z6900 u122 122),Z162⟩,⟨(R u86 Z1052 86),Z4852,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2133,(R (R Z5613 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u113 Z2958 113),(R Z6186 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z374,(R Z4118 u76 76),Z7131,Z374⟩,⟨Z1367,(R Z4991 u76 76),Z1367,Z1367⟩,⟨Z2319,(R (R Z5764 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u63 Z3232 63),(R Z6352 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4438,(R Z7311 u88 88),(R u15 Z621 15)⟩,⟨Z1628,(R Z5139 u102 102),Z1628,Z1628⟩,⟨Z2494,Z5838,Z2494,Z2494⟩,⟨Z3399,Z6554,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z766 15),(R Z4616 u102 102),(R Z7539 u88 88),(R u15 Z766 15)⟩,⟨Z1933,(R (R (R (R Z5268 u36 36) u84 84) u100 100) u102 102),Z1933,Z1933⟩,⟨Z2684,Z6040,Z2684,Z2684⟩,⟨Z3645,Z6735,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R Z6765 u88 88),(R u65 Z25 65)⟩,⟨(R Z888 u26 26),Z4684,Z7645,(R Z888 u26 26)⟩,⟨Z2024,(R Z5297 u84 84),Z2024,Z2024⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6088,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3998,Z6978,(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),Z4881,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2154,Z5690,Z2154,Z2154⟩,⟨(R u127 Z3061 127),(R Z6219 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4180,(R Z7185 u82 82),(R u1 Z414 1)⟩,⟨Z1413,(R (R Z5022 u76 76) u102 102),Z1413,Z1413⟩,⟨Z2355,(R (R Z5784 u36 36) u100 100),Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R Z6388 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z697,Z4498,(R Z7387 u122 122),Z697⟩,⟨(R Z1734 u36 36),(R Z5164 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2531 113),Z5919,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,(R Z6600 u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R Z6803 u88 88),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),Z4722,(R Z7698 u94 94),(R Z967 u84 84)⟩,⟨(R Z2051 u36 36),Z5460,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u127 Z2847 127),Z6130,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z4038,Z7010,Z284⟩,⟨(R Z1208 u22 22),(R Z4910 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 Z2198 44),(R Z5720 u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6256,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4228 u84 84),(R Z7220 u82 82),(R Z482 u26 26)⟩,⟨Z1490,(R Z5049 u76 76),Z1490,Z1490⟩,⟨Z2377,(R Z5801 u102 102),Z2377,Z2377⟩,⟨(R u127 Z3294 127),(R Z6447 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4548,(R Z7494 u88 88),(R u15 Z730 15)⟩,⟨Z1791,(R Z5210 u84 84),Z1791,Z1791⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5978,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3559,Z6644,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,Z6860,(R u65 Z115 65)⟩,⟨Z985,(R (R Z4775 u84 84) u102 102),Z7751,Z985⟩,⟨Z2096,Z5495,Z2096,Z2096⟩,⟨(R u118 Z2897 118),(R Z6166 u122 122),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4088 u76 76) u102 102),(R Z7091 u88 88),(R u79 Z341 79)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R Z4936 u76 76) u84 84),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u44 Z2255 44),Z5752,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3165 127),Z6300,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4352,(R Z7265 u82 82),(R u79 Z550 79)⟩,⟨Z1553,Z5091,Z1553,Z1553⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5821,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,Z6534,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4588 u36 36) u100 100),(R (R Z7519 u88 88) u94 94),(R u79 Z753 79)⟩,⟨Z1911,(R Z5250 u84 84),Z1911,Z1911⟩,⟨(R u113 Z2635 113),Z6019,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3617,(R Z6707 u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3868,(R Z6909 u82 82),(R Z167 u36 36)⟩,⟨Z1075,(R (R Z4860 u36 36) u100 100),Z1075,Z1075⟩,⟨(R u44 Z2137 44),(R (R Z5653 u36 36) u100 100),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2986,(R Z6194 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z378,Z4138,(R Z7144 u122 122),Z378⟩,⟨Z1375,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1375,Z1375⟩,⟨Z2329,(R (R Z5768 u36 36) u100 100),Z2329,Z2329⟩,⟨(R u63 Z3239 63),(R Z6362 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4454,(R Z7317 u88 88),(R u79 Z646 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5146,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2503 u108 108),Z5843,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3420,Z6559,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z787 79),Z4634,(R Z7546 u88 88),(R u79 Z787 79)⟩,⟨Z1942,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1942,Z1942⟩,⟨(R (R Z2697 u84 84) u100 100),Z6050,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3661,Z6740,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R Z6748 u82 82),(R u1 Z6 1)⟩,⟨(R Z810 u76 76),Z4646,(R (R Z7556 u88 88) u122 122),(R Z810 u76 76)⟩,⟨Z1990,(R (R Z5278 u84 84) u102 102),Z1990,Z1990⟩,⟨(R u49 Z2719 49),Z6063,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3879,(R (R Z6948 u88 88) u94 94),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1132,(R (R Z4865 u36 36) u100 100),Z1132,Z1132⟩,⟨Z2142,Z5661,Z2142,Z2142⟩,⟨(R Z2991 u26 26),(R Z6200 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z390,(R (R Z4152 u36 36) u100 100),Z7159,Z390⟩,⟨Z1392,(R Z5011 u76 76),Z1392,Z1392⟩,⟨Z2343,(R (R Z5773 u36 36) u100 100),Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z6368 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4466,Z7336,(R u79 Z660 79)⟩,⟨Z1659,(R (R Z5151 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2511 49),Z5855,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3458,Z6570,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,Z6772,(R u65 Z30 65)⟩,⟨Z935,Z4698,(R Z7666 u122 122),Z935⟩,⟨Z2030,(R Z5309 u84 84),Z2030,Z2030⟩,⟨Z2806,(R Z6099 u122 122),Z2806,Z2806⟩⟩,⟨⟨Z247,(R (R Z4012 u36 36) u100 100),(R Z6986 u94 94),Z247⟩,⟨Z1189,Z4890,Z1189,Z1189⟩,⟨Z2171,Z5706,Z2171,Z2171⟩,⟨(R u44 Z3079 44),(R (R Z6231 u82 82) u122 122),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4196 u84 84),(R (R Z7202 u82 82) u88 88),(R u65 Z434 65)⟩,⟨Z1427,(R (R Z5028 u76 76) u102 102),Z1427,Z1427⟩,⟨Z2360,(R Z5789 u102 102),Z2360,Z2360⟩,⟨(R u63 Z3267 63),(R (R Z6400 u88 88) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z710,Z4510,(R Z7407 u88 88),Z710⟩,⟨(R (R Z1760 u100 100) u102 102),Z5174,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2536 113),Z5958,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3517,Z6616,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z6826,(R u65 Z63 65)⟩,⟨Z974,(R Z4733 u76 76),(R (R Z7711 u94 94) u122 122),Z974⟩,⟨Z2065,(R (R Z5467 u36 36) u100 100),Z2065,Z2065⟩,⟨Z2859,Z6139,Z2859,Z2859⟩⟩,⟨⟨Z300,(R Z4052 u76 76),(R Z7026 u122 122),Z300⟩,⟨(R Z1260 u26 26),(R Z4920 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2237 u108 108),Z5725,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3126 63),Z6266,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z492,(R Z4242 u84 84),(R Z7231 u82 82),Z492⟩,⟨(R Z1496 u94 94),(R Z5061 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2386,(R Z5807 u102 102),Z2386,Z2386⟩,⟨(R u127 Z3299 127),Z6467,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4564 u36 36) u100 100),(R Z7504 u88 88),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),(R Z5220 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),Z5994,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,Z6663,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R Z6882 u122 122),(R u65 Z127 65)⟩,⟨Z990,(R (R Z4803 u36 36) u100 100),(R Z7765 u122 122),Z990⟩,⟨Z2110,Z5601,Z2110,Z2110⟩,⟨(R u49 Z2921 49),(R Z6174 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,(R Z4104 u76 76),(R Z7118 u94 94),Z353⟩,⟨Z1350,(R Z4964 u76 76),Z1350,Z1350⟩,⟨(R u44 (R Z2267 u36 36) 44),(R (R (R Z5757 u36 36) u100 100) u102 102),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3200,Z6323,Z3200,Z3200⟩⟩,⟨⟨(R Z562 u76 76),Z4422,(R (R Z7282 u82 82) u122 122),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5128 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5829,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,Z6540,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z759 15),(R Z4600 u102 102),(R Z7525 u88 88),(R u15 Z759 15)⟩,⟨(R Z1922 u102 102),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2668 u36 36),Z6031,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3633,Z6719,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R (R Z6753 u82 82) u94 94),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4662,(R Z7578 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2004,(R (R Z5282 u84 84) u102 102),Z2004,Z2004⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6072,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R Z6952 u88 88),(R u1 Z201 1)⟩,⟨Z1153,(R Z4872 u102 102),Z1153,Z1153⟩,⟨(R u44 Z2147 44),(R (R Z5667 u36 36) u100 100),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3037 63),(R Z6206 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4164,(R Z7171 u122 122),(R Z400 u88 88)⟩,⟨Z1400,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1400,Z1400⟩,⟨Z2348,(R (R Z5777 u36 36) u100 100),Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R Z6374 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,(R (R Z4474 u36 36) u100 100),(R Z7345 u94 94),Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5155 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z5861,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z6580,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3730,(R Z6793 u88 88),Z35⟩,⟨Z941,Z4708,(R Z7689 u94 94),Z941⟩,⟨Z2038,Z5443,Z2038,Z2038⟩,⟨(R u63 Z2821 63),Z6106,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z270 u22 22),Z4020,Z6994,(R Z270 u22 22)⟩,⟨Z1199,Z4894,Z1199,Z1199⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z5710 u36 36) u100 100),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u44 Z3087 44),Z6242,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4208 u84 84),(R (R Z7206 u82 82) u88 88),(R u65 Z446 65)⟩,⟨Z1452,(R Z5033 u76 76),Z1452,Z1452⟩,⟨Z2364,(R Z5793 u102 102),Z2364,Z2364⟩,⟨(R u63 Z3271 63),Z6416,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z719,Z4522,(R Z7437 u94 94),Z719⟩,⟨Z1765,Z5183,Z1765,Z1765⟩,⟨Z2541,(R Z5963 u82 82),Z2541,Z2541⟩,⟨Z3536,(R Z6627 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z6835 u94 94),(R u65 Z70 65)⟩,⟨Z978,(R (R Z4742 u76 76) u102 102),(R (R Z7729 u94 94) u122 122),Z978⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5471 u36 36) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2882 u54 54),Z6146,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4074 u76 76),(R Z7067 u122 122),(R u15 Z318 15)⟩,⟨(R u90 Z1267 90),(R (R Z4926 u76 76) u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2243 44),Z5736,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3151 127),Z6280,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4326,(R (R Z7240 u82 82) u94 94),(R u90 Z504 90)⟩,⟨Z1504,(R Z5065 u84 84),Z1504,Z1504⟩,⟨(R Z2395 u102 102),(R Z5812 u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3318,(R Z6494 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4572 u36 36) u100 100),(R Z7509 u88 88),(R u79 Z746 79)⟩,⟨Z1871,(R Z5240 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2621 113),Z6000,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3595,(R Z6672 u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3843,Z6891,Z139⟩,⟨(R Z1046 u22 22),(R (R Z4839 u36 36) u100 100),(R Z7839 u122 122),(R Z1046 u22 22)⟩,⟨Z2121,(R (R (R Z5608 u36 36) u100 100) u102 102),Z2121,Z2121⟩,⟨(R u113 Z2953 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z366,(R Z4112 u76 76),(R Z7125 u94 94),Z366⟩,⟨Z1362,(R Z4987 u76 76),Z1362,Z1362⟩,⟨Z2304,(R (R Z5761 u36 36) u100 100),Z2304,Z2304⟩,⟨(R u118 Z3211 118),Z6339,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4432 u36 36) u100 100),(R Z7308 u88 88),(R u44 Z585 44)⟩,⟨Z1606,Z5136,Z1606,Z1606⟩,⟨(R u44 Z2466 44),Z5833,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3393,Z6546,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z763 15),(R Z4608 u102 102),(R Z7531 u88 88),(R u15 Z763 15)⟩,⟨Z1928,(R Z5265 u84 84),Z1928,Z1928⟩,⟨(R Z2672 u36 36),(R Z6036 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3641,(R Z6731 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R Z6757 u82 82),(R u65 Z22 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4676,(R Z7640 u94 94),(R (R Z885 u22 22) u26 26)⟩,⟨Z2010,(R Z5291 u84 84),Z2010,Z2010⟩,⟨(R u113 Z2744 113),Z6079,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3980,Z6972,(R u65 Z225 65)⟩,⟨Z1174,Z4878,Z1174,Z1174⟩,⟨(R u44 Z2151 44),(R (R Z5671 u36 36) u100 100),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3051 127),(R Z6211 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4174,(R Z7178 u82 82),(R Z404 u88 88)⟩,⟨Z1404,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1404,Z1404⟩,⟨Z2352,(R (R Z5781 u36 36) u100 100),Z2352,Z2352⟩,⟨(R u127 Z3258 127),(R Z6380 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,Z4482,Z7373,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5161 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z5871,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3491,Z6591,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R Z6798 u88 88),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),Z4716,(R Z7694 u94 94),(R Z964 u84 84)⟩,⟨Z2045,(R Z5455 u102 102),Z2045,Z2045⟩,⟨(R u127 Z2840 127),(R Z6115 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,Z4032,Z7001,Z275⟩,⟨(R Z1203 u22 22),(R (R Z4904 u76 76) u84 84),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2189,(R (R Z5714 u36 36) u100 100),Z2189,Z2189⟩,⟨Z3115,(R Z6250 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4218 u84 84) u102 102),(R (R Z7212 u82 82) u88 88),(R u65 Z452 65)⟩,⟨Z1465,(R Z5043 u76 76),Z1465,Z1465⟩,⟨Z2368,(R Z5797 u102 102),Z2368,Z2368⟩,⟨(R u127 Z3291 127),Z6428,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4542,Z7470,(R Z723 u94 94)⟩,⟨(R Z1787 u36 36),Z5189,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2549 49),Z5970,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3553,Z6639,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,Z6845,(R u1 Z92 1)⟩,⟨Z982,(R Z4771 u84 84),Z7744,Z982⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5479 u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u118 Z2886 118),Z6156,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7087 u88 88),(R u79 Z334 79)⟩,⟨(R u90 Z1317 90),(R (R Z4933 u76 76) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2249 44),Z5749,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3162 127),(R Z6292 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4336 u102 102),(R Z7249 u82 82),(R u15 Z518 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5071 u84 84),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2400 u102 102),(R Z5816 u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3325,(R Z6520 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4582 u36 36) u100 100),(R (R Z7514 u88 88) u94 94),(R u79 Z750 79)⟩,⟨Z1894,(R Z5246 u84 84),Z1894,Z1894⟩,⟨(R u113 Z2632 113),Z6015,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,(R Z6699 u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3854,(R Z6901 u82 82),(R Z163 u36 36)⟩,⟨(R u86 Z1053 86),Z4853,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2134,(R (R Z5614 u36 36) u100 100),Z2134,Z2134⟩,⟨(R Z2961 u122 122),(R Z6187 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z375,(R Z4120 u76 76),Z7133,Z375⟩,⟨Z1369,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1369,Z1369⟩,⟨Z2326,(R (R Z5765 u36 36) u100 100),Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R Z6354 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4440,(R Z7312 u88 88),(R u15 Z622 15)⟩,⟨Z1629,Z5141,Z1629,Z1629⟩,⟨Z2495,Z5839,Z2495,Z2495⟩,⟨Z3412,Z6555,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z767 15),(R Z4618 u102 102),(R Z7542 u88 88),(R u15 Z767 15)⟩,⟨Z1935,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1935,Z1935⟩,⟨(R Z2694 u100 100),Z6043,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3647,(R Z6737 u94 94),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,Z6767,(R u65 Z26 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4686,Z7648,(R (R Z889 u22 22) u26 26)⟩,⟨Z2025,(R Z5303 u84 84),Z2025,Z2025⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6090,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4000,(R Z6982 u94 94),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),Z4882,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2155,Z5692,Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R Z6220 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4184,(R (R Z7187 u82 82) u122 122),(R u1 Z415 1)⟩,⟨Z1414,(R (R Z5023 u76 76) u102 102),Z1414,Z1414⟩,⟨Z2356,(R (R Z5785 u36 36) u100 100),Z2356,Z2356⟩,⟨(R u127 Z3263 127),(R Z6390 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,Z4500,(R Z7396 u122 122),Z702⟩,⟨(R Z1735 u36 36),Z5165,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2532 113),Z5943,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,Z6602,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3747,(R Z6818 u94 94),(R u1 Z43 1)⟩,⟨Z969,Z4724,(R Z7705 u94 94),Z969⟩,⟨(R Z2052 u36 36),Z5462,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z2849 127),Z6131,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4040,Z7012,(R u86 Z285 86)⟩,⟨Z1235,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1235,Z1235⟩,⟨Z2229,(R Z5721 u102 102),Z2229,Z2229⟩,⟨(R (R Z3121 u108 108) u122 122),Z6258,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4232 u84 84),(R (R Z7227 u82 82) u94 94),(R Z483 u26 26)⟩,⟨Z1491,(R Z5051 u76 76),Z1491,Z1491⟩,⟨Z2378,(R Z5802 u102 102),Z2378,Z2378⟩,⟨(R u127 Z3295 127),(R Z6448 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4550,(R Z7498 u88 88),(R u15 Z732 15)⟩,⟨Z1808,(R Z5211 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2570 113),Z5982,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3560,(R Z6651 u122 122),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R Z6862 u122 122),(R u65 Z116 65)⟩,⟨Z986,(R Z4777 u84 84),Z7755,Z986⟩,⟨Z2104,Z5499,Z2104,Z2104⟩,⟨(R u118 Z2899 118),(R Z6167 u122 122),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4092 u76 76),(R Z7092 u88 88),(R u79 Z343 79)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z4955 u76 76),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u44 Z2258 44),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3166 127),Z6310,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4356,(R Z7269 u82 82),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5095,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5824,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z6535,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z754 79),(R Z4590 u102 102),(R (R (R Z7521 u88 88) u94 94) u122 122),(R u79 Z754 79)⟩,⟨Z1912,(R Z5251 u84 84),Z1912,Z1912⟩,⟨(R u113 Z2636 113),Z6020,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,(R Z6708 u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3873,(R Z6914 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z4861 u36 36) u100 100),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u44 Z2138 44),(R Z5654 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2987 u26 26),(R Z6195 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z379,Z4140,Z7146,Z379⟩,⟨Z1376,(R Z5005 u76 76),Z1376,Z1376⟩,⟨Z2330,(R (R Z5769 u36 36) u100 100),Z2330,Z2330⟩,⟨(R u63 Z3241 63),(R Z6363 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4456,(R (R Z7319 u88 88) u122 122),(R u79 Z647 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5147,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2504,Z5845,Z2504,Z2504⟩,⟨Z3434,Z6560,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z788 79),Z4636,(R Z7548 u88 88),(R u79 Z788 79)⟩,⟨(R Z1948 u54 54),(R (R (R Z5273 u36 36) u84 84) u100 100),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6054,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3663,Z6742,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31251 ok31251)

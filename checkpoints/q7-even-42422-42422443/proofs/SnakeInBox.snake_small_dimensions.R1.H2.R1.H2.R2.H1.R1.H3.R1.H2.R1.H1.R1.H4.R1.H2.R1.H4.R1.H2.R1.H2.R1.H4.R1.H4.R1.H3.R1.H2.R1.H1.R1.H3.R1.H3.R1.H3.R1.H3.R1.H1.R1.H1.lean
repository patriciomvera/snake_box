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
private def s28036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277107) (lf 945870276460675120) (lf 90117)) (node (lf 12953329809) (lf 9297978751853001097240) (lf 12953329809) (lf 12953329809)) (node (lf 96718788228421268288176160) (lf 6980100104) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742795) (lf 6979878920) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3178869) (lf 114356189265980) (lf 11476787339)) (node (lf 1400875) (lf 119857237147676) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 860285396771553322) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 891789699013197836) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 878304193193394216) (lf 14161436819) (lf 14161436819)) (node (lf 7583703057) (lf 9298023799943902789678) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158293) (lf 134155384815676) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018041) (lf 828752498369429540) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698111123) (lf 83572547584016) (lf 14698111123) (lf 14698111123)) (node (lf 35737953443865) (lf 981901273039798348) (lf 35737953443865) (lf 35737953443865)) (node (lf 138553297944788) (lf 747687700647411720) (lf 138553297944788) (lf 138553297944788)) (node (lf 9445859000902036996286) (lf 8707691958588081111082) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3408193) (lf 97863514685490) (lf 1335443)) (node (lf 1368103) (lf 7822347312344609701912) (lf 1368103) (lf 1368103)) (node (lf 6778626117) (lf 122604942589964) (lf 6778626117) (lf 6778626117)) (node (lf 68726792478797) (lf 1098999263142838280) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 79174300680324) (lf 3441021) (lf 1062960569982206020) (lf 79174300680324)) (node (lf 2885984269) (lf 7822239234749645635624) (lf 2885984269) (lf 2885984269)) (node (lf 131405666967755) (lf 105015708942384) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936103172250681428) (lf 765693307493105684) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 117108525703317) (lf 878304194132918326) (lf 117108525703317) (lf 117108525703317)) (node (lf 102816619585683) (lf 7822284278442500816950) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248672278) (lf 1004423676470984774) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 936838889426518052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663780156267462668) (lf 9297915697060171284496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416524441) (lf 136353267253326) (lf 12416524441) (lf 12416524441)) (node (lf 1990885) (lf 93461709930504) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 8707773023381373927466) (lf 3195139) (lf 3195139)))) (node (node (node (lf 90169886736517) (lf 3440975) (lf 909828284765208632) (lf 90169886736517)) (node (lf 8486322021408760414342) (lf 7084306414808068325404) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4765294601) (lf 1004411578487455764) (lf 4765294601) (lf 4765294601)) (node (lf 7584210991) (lf 765688905688498188) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 13087408144) (lf 9003002008747719229510) (lf 13892722831)) (node (lf 11068532865973654683660) (lf 105564391079976) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 62127843434513) (lf 105015306387506) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549845) (lf 81370840268820) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429659287) (lf 12886237248) (lf 14429659287) (lf 14429659287)) (node (lf 134152768077972) (lf 105565599039546) (lf 134152768077972) (lf 134152768077972)) (node (lf 136353804877976) (lf 1062972122370768988) (lf 136353804877976) (lf 136353804877976)) (node (lf 139105067180253) (lf 828753597881057318) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270359) (lf 9150449830861283524624) (lf 270359) (lf 270359)) (node (lf 138001260109995) (lf 105014367084580) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 114354578391048) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 909828284765110320) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1677860873) (lf 3195235) (lf 1062950674377801784) (lf 1677860873)) (node (lf 31338833158153) (lf 8855274910680699322396) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416439435) (lf 945860936114782244) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129454063665) (lf 801717706465624076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114358941237388) (lf 837759151358033948) (lf 1099008059235991656) (lf 114358941237388)) (node (lf 8781505959233624260750) (lf 136350717116456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 1062972119954849848) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 765702101170208804) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 981902379597906006) (lf 10268893333) (lf 10268893333)) (node (lf 135802102669479) (lf 1080969471202000960) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 828739301008310280) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 828755793683021866) (lf 974959) (lf 974959))) (node (node (lf 1564823) (lf 7084306412609045069848) (lf 1564823) (lf 1564823)) (node (lf 68723839311901) (lf 122607894986760) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449927719) (lf 1062950674377408520) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 111055641018416) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1098992666072973360) (lf 1106053)) (node (lf 352291) (lf 9297996766251510611992) (lf 352291) (lf 352291)) (node (lf 1153027620231119008) (lf 134155384815624) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040960235) (lf 936857579513495560) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3252619) (lf 129749620686908) (lf 13624500363)) (node (lf 129205167055019) (lf 9150666010240467468316) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928820162573) (lf 93463052279850) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846332147) (lf 8707773006888699510796) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182728842672787832836) (lf 963877533915988008) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62126769446929) (lf 116559910174766) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327135043605) (lf 122609505796164) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 936838887815741476) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 7084252365015470014480) (lf 1286173) (lf 1286173)) (node (lf 11511308769138242289688) (lf 14362001484) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 138553297895580) (lf 90163980304392) (lf 138553297895580) (lf 138553297895580)) (node (lf 8658067521) (lf 93465468174378) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3522881) (lf 891810589734125618) (lf 872488965)) (node (lf 56628540137479) (lf 116558433779736) (lf 56628540137479) (lf 56628540137479)) (node (lf 5839118407) (lf 860277698713649172) (lf 5839118407) (lf 5839118407)) (node (lf 8389501005) (lf 666609713886167052) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 3383707) (lf 1062964968028782660) (lf 1171471)) (node (lf 7315218445) (lf 9150404808059149271080) (lf 7315218445) (lf 7315218445)) (node (lf 113813078204559) (lf 12818350128) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028083) (lf 936830091722620948) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108525670533) (lf 12215148598) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416606373) (lf 9298023804341949300790) (lf 12416606373) (lf 12416606373)) (node (lf 14430134423) (lf 1004417079669555274) (lf 14430134423) (lf 14430134423)) (node (lf 70926889558125) (lf 9003074047650059616292) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506572230797) (lf 95667175669776) (lf 121506572230797) (lf 121506572230797)) (node (lf 136902151184553) (lf 9150566961834990714964) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990887) (lf 891806189405683720) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 9003001993354556440618) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3293523) (lf 101162049634360) (lf 2617368583)) (node (lf 31338833174565) (lf 9150341751067296202780) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047094341) (lf 122605479460884) (lf 7047094341) (lf 7047094341)) (node (lf 16175194319) (lf 765688909446594572) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 878297595049787416) (lf 8707800062571324244042) (lf 13892706439)) (node (lf 26941189316623) (lf 954855485617045544) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965201) (lf 1004423675128807474) (lf 7583965201) (lf 7583965201)) (node (lf 8121147479) (lf 7748542319452104507412) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 116561319460940) (lf 14429642887) (lf 14429642887)) (node (lf 31339772796967) (lf 954865381221695546) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 129749620686943) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527069) (lf 1062940778772791334) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 188431) (lf 1080943082922934288) (lf 188431) (lf 188431)) (node (lf 1126004372998078634) (lf 105012755791880) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315693637) (lf 134148203610120) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 1062950674377408560) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138699) (lf 3342691) (lf 115454224400444) (lf 1138699)) (node (lf 57728186064937) (lf 7822284264148849655836) (lf 57728186064937) (lf 57728186064937)) (node (lf 1053955576127045770) (lf 122606553202724) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111225898279995991998988336) (lf 8707691942095406694412) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3422724115) (lf 963877533110681628) (lf 3422724115) (lf 3422724115)) (node (lf 7583703087) (lf 9298275998224501112872) (lf 7583703087) (lf 7583703087)) (node (lf 133605361361107) (lf 108858027065404) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440393785) (lf 8707628904894762926116) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12416458905) (lf 1135026965952036954) (lf 12416458905) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 116561118134336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 909804095508938760) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 909820588183650346) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 8855193843688383250456) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 516155) (lf 14965768200) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 111055640952840) (lf 16577781959) (lf 16577781959)) (node (lf 3375401) (lf 6979878960) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 1098993765584617520) (lf 1597573)) (node (lf 1400995) (lf 8855301930079440338968) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 105012756086796) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 1062958370958917640) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946296333) (lf 3473785) (lf 936857579513495620) (lf 1946296333)) (node (lf 1053937981793255562) (lf 783718699239850024) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625468941) (lf 945860936517435434) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315731) (lf 990868890815528972) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046451145187332) (lf 13087604776) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11289920815357227327522) (lf 131953073193006) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134705007206611) (lf 12818645060) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599019) (lf 891802890871013412) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537319477269) (lf 9150287701274697891856) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622839) (lf 16643981388) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 90166933094408) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 909820588183814186) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 101159633649720) (lf 1409392645)) (node (lf 127005338443943) (lf 9298140881439586730008) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023044231) (lf 105013292957716) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135039063399416036) (lf 738667308729532428) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301739535) (lf 3506559) (lf 134148204068932) (lf 5301739535)) (node (lf 4094042125) (lf 102265856147496) (lf 4094042125) (lf 4094042125)) (node (lf 8781650092566125265038) (lf 12818645040) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662549) (lf 1062930883168043028) (lf 16443662549) (lf 16443662549))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 1237015) (lf 1237015)) (node (lf 16443138213) (lf 116560447045686) (lf 16443138213) (lf 16443138213)) (node (lf 9076798001593970114710) (lf 1099000918181838922) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 828753594659766310) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572181645) (lf 7084369458605781860368) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 9150666041026793046100) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 93465468026888) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 97861098684464) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 7748524324844804292664) (lf 11208417415)) (node (lf 26940786663433) (lf 7822203199355556839452) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033081294923) (lf 105014366699556) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 76970377740300) (lf 16040911055) (lf 16040911055))) (node (node (lf 82208726765350394861289480) (lf 1080971123154092056) (lf 9003002010946742485066) (lf 82208726765350394861289480)) (node (lf 91277957943850287122169894) (lf 1134999473396219944) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131955422773392) (lf 122607895019576) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712130803) (lf 747687701318516772) (lf 16712130803) (lf 16712130803))) (node (node (lf 13745439023113) (lf 963883583041880142) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855654) (lf 9298113878533520130106) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825607806998102042) (lf 1099008064269221996) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606910172) (lf 1062940778772856870) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319055) (lf 136349106503696) (lf 1319055) (lf 1319055)) (node (lf 4362575931) (lf 105014366601224) (lf 4362575931) (lf 4362575931)) (node (lf 6778560549) (lf 97863514603528) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 111055640952880) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2885804043) (lf 3285391) (lf 134148203774012) (lf 2885804043)) (node (lf 89464347826477860678565896) (lf 954848888547278876) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 51132727140427) (lf 860280998456541222) (lf 51132727140427) (lf 51132727140427)) (node (lf 141303419347153) (lf 76972793757708) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622097) (lf 7822257252446690033710) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206032956583854226) (lf 115461539381308) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259515448) (lf 891802890870849572) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3959660571) (lf 16644595832) (lf 3959660571) (lf 3959660571)) (node (lf 9076653868811560468630) (lf 131954281152576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556749) (lf 1062926485121237000) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056431) (lf 1062942977795948586) (lf 2056431) (lf 2056431))) (node (node (lf 2214797329) (lf 7084333434206809341976) (lf 2214797329) (lf 2214797329)) (node (lf 1564859) (lf 108864469516296) (lf 1564859) (lf 1564859)) (node (lf 8121032807) (lf 6979813384) (lf 8121032807) (lf 8121032807)) (node (lf 3391789) (lf 108858631045168) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 129749620686896) (lf 1597575)) (node (lf 11342749829) (lf 981868287690899480) (lf 11342749829) (lf 11342749829)) (node (lf 1630403) (lf 122604942295052) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 1062963868517138440) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 3219847) (lf 1098987168514752580) (lf 86321394720907)) (node (lf 4094042155) (lf 9150368779262130241576) (lf 4094042155) (lf 4094042155)) (node (lf 1695823) (lf 1062954526829281322) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 747678906567671828) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 878301994572759086) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 7084387493895012302902) (lf 12282388627) (lf 12282388627)) (node (lf 16443416725) (lf 129757338239044) (lf 16443416725) (lf 16443416725)) (node (lf 16846315707) (lf 891802893152731172) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 756683907336044560) (lf 51131384569869) (lf 51131384569869)) (node (lf 136901614297241) (lf 116562057658446) (lf 136901614297241) (lf 136901614297241)) (node (lf 942181) (lf 828753594659684360) (lf 942181) (lf 942181)) (node (lf 17249018049) (lf 1098971775351947306) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 990893079265771576) (lf 4630814725)) (node (lf 127005875364007) (lf 9150666008041444212760) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 105013293056020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138554371817700) (lf 747674507178983436) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301985295) (lf 878301992559493136) (lf 909835983359918150) (lf 5301985295)) (node (lf 7315365925) (lf 864783492532666408) (lf 7315365925) (lf 7315365925)) (node (lf 62127843434573) (lf 134153237332016) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712114405) (lf 8707691946493453205524) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838921751) (lf 13087752250) (lf 5838921751) (lf 5838921751)) (node (lf 16443187349) (lf 136351656640566) (lf 16443187349) (lf 16443187349)) (node (lf 16711852185) (lf 122609640210514) (lf 16711852185) (lf 16711852185)) (node (lf 114852565098911132447113276) (lf 91266444820518) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990879889489084556) (lf 102264245534736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 67623924949035) (lf 136355548954736) (lf 67623924949035) (lf 67623924949035)) (node (lf 1597603) (lf 101158828245000) (lf 1597603) (lf 1597603)) (node (lf 3178773) (lf 1098976173398310960) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1140924423) (lf 3539291) (lf 8707773031077955321912) (lf 1140924423)) (node (lf 57727112241161) (lf 7084387479601361141788) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979607051) (lf 122606552842276) (lf 58829979607051) (lf 58829979607051)) (node (lf 1974385) (lf 990868890009862156) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849055752) (lf 783715955829489692) (lf 1062963868517335120) (lf 82209907429036952849055752)) (node (lf 855780147877691534) (lf 9298113868637915480104) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 1004418177973239864) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 747687705076613156) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428896601853558792) (lf 14227767331) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107957927) (lf 9298239979323086733370) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 747674506507681800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 9002947947960004640806) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 7822122132363240767512) (lf 1269903) (lf 1269903)) (node (lf 8389107771) (lf 122606955347976) (lf 8389107771) (lf 8389107771)) (node (lf 134156258156708) (lf 891813885987192840) (lf 134156258156708) (lf 134156258156708)) (node (lf 3473695) (lf 6979813424) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597722763) (lf 3457393) (lf 990902974870536252) (lf 9597722763)) (node (lf 11342758052) (lf 116558702215196) (lf 11342758052) (lf 11342758052)) (node (lf 59928551710789) (lf 1004423674323501094) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753663525072) (lf 936825693676273676) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 12013723795) (lf 1135014318951071772) (lf 12013723795) (lf 12013723795)) (node (lf 3288670225) (lf 7822284274044454305838) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045651) (lf 14966128700) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130805) (lf 990882084149395492) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361547) (lf 6198790635077291409424) (lf 10537361547) (lf 10537361547)) (node (lf 66524816023607) (lf 9298239982621621616704) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766869) (lf 81368424022024) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 801734199140040746) (lf 2023647) (lf 2023647))) (node (node (lf 10805813393) (lf 819738700165857304) (lf 10805813393) (lf 10805813393)) (node (lf 35738222010417) (lf 115461539381256) (lf 35738222010417) (lf 35738222010417)) (node (lf 8121032745) (lf 111055641018376) (lf 8121032745) (lf 8121032745)) (node (lf 3408175) (lf 990902974870536240) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 990906273405468720) (lf 155653)) (node (lf 864779649611399312) (lf 7084387477402337886232) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 96718788228421268019740704) (lf 14966128648) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742763) (lf 129749620391944) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3277173) (lf 115455700910140) (lf 13624270987)) (node (lf 3959808043) (lf 131951865233436) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 860288695306485802) (lf 51132727140421) (lf 51132727140421)) (node (lf 8255332403) (lf 7674755338759085572108) (lf 8255332403) (lf 8255332403))) (node (node (lf 7748434236364146507923) (lf 864783498371137576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416572945) (lf 963865983540887598) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327672045637) (lf 108864469516356) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315284664) (lf 8707691955289546227748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627467) (lf 9150269686876188377104) (lf 12550627467) (lf 12550627467)) (node (lf 66524816023593) (lf 14227767372) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510666338460) (lf 765702099425329160) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105473) (lf 93463052255274) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3440961) (lf 936846584397201458) (lf 1597587)) (node (lf 30239724216359) (lf 113259898847256) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042086981) (lf 1062954524816015372) (lf 55531042086981) (lf 55531042086981)) (node (lf 68727060930637) (lf 129749620686856) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 85771571798154) (lf 3473789) (lf 1098989367538040900) (lf 85771571798154)) (node (lf 7315218469) (lf 7896026211044618059816) (lf 7315218469) (lf 7315218469)) (node (lf 114912858300559) (lf 122607894986800) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724918087124272316500) (lf 828743699055116308) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268876933) (lf 927848737836482614) (lf 10268876933) (lf 10268876933)) (node (lf 133603213631667) (lf 105565330604086) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248573974) (lf 108864469794886) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 8707800041680603316260) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 6862972500923845558288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16711622825) (lf 117661971955796) (lf 16711622825) (lf 16711622825)) (node (lf 1876163) (lf 801734195516096520) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 936842187961401386) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3162451) (lf 936849882932084792) (lf 1105927)) (node (lf 8486322024707295297670) (lf 756690504405811228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094343) (lf 1004413777510744084) (lf 7047094343) (lf 7047094343)) (node (lf 7449731119) (lf 765688906493804556) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 734172511369134104) (lf 1062958370959196230) (lf 11745222795)) (node (lf 11068532865974057336844) (lf 8855301938875533361192) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 7583965261) (lf 122607492431922) (lf 7583965261) (lf 7583965261)) (node (lf 16443547861) (lf 909808493555908628) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282159251) (lf 13087801408) (lf 12282159251) (lf 12282159251)) (node (lf 134152365310100) (lf 8855301948771138011194) (lf 134152365310100) (lf 134152365310100)) (node (lf 16644751512) (lf 1098999268176199772) (lf 16644751512) (lf 16644751512)) (node (lf 141304224719085) (lf 8707691956389057855526) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270351) (lf 9298023783451228373008) (lf 270351) (lf 270351)) (node (lf 138001260109979) (lf 105014769737770) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 120952453464072) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 945857082320945200) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751602697) (lf 3228003) (lf 108856349327420) (lf 2751602697)) (node (lf 57728185999397) (lf 9150422815860589019164) (lf 57728185999397) (lf 57728185999397)) (node (lf 129206509461643) (lf 990896932388569124) (lf 129206509461643) (lf 129206509461643)) (node (lf 111225898279995991999184976) (lf 828739301813977100) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114359947894926) (lf 878304192388087836) (lf 114359947894926) (lf 114359947894926)) (node (lf 3288719401) (lf 138549740404776) (lf 3288719401) (lf 3288719401)) (node (lf 102158438020455122562727954) (lf 1098983324787834936) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 7305676355290286866468) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416393367) (lf 14362894422) (lf 12416393367) (lf 12416393367)) (node (lf 100617327796375) (lf 1116998268757835840) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 76969840574472) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 93462515286058) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826967) (lf 756688305382555672) (lf 1826967) (lf 1826967)) (node (lf 8389107741) (lf 4228349960) (lf 8389107741) (lf 8389107741)) (node (lf 6912794663) (lf 1098979471933243400) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 114354578554928) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 990907372917112880) (lf 1138821)) (node (lf 417827) (lf 864774696439644184) (lf 417827) (lf 417827)) (node (lf 140750441922720) (lf 860268902083624972) (lf 140750441922720) (lf 140750441922720)) (node (lf 16846266603) (lf 945864778902454280) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3375481) (lf 134148204068924) (lf 1155085)) (node (lf 129205167022219) (lf 9298239962830412316700) (lf 129205167022219) (lf 129205167022219)) (node (lf 59929625468997) (lf 105014769516586) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662547) (lf 9002920912068589207564) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980732527781374738436) (lf 11274616867) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 9150539919346505515054) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 122609640030276) (lf 14832804051) (lf 14832804051)) (node (lf 8389615675) (lf 90166933291044) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944730714125) (lf 7822122127965194256400) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526455) (lf 14630469708) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 90164517175304) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 1062942977796046890) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 936846586007912498) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 9150539907251877609496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6912925767) (lf 1004393986301149204) (lf 6912925767) (lf 6912925767)) (node (lf 110016824881924623630630988) (lf 666609717644263436) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1140973579) (lf 3408255) (lf 1062970465587003460) (lf 1140973579)) (node (lf 4094042149) (lf 9297978760649094119464) (lf 4094042149) (lf 4094042149)) (node (lf 8781650092566125297862) (lf 14965833776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114419) (lf 945837291111579668) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295474325) (lf 13087719478) (lf 14295474325) (lf 14295474325)) (node (lf 12416606357) (lf 954863182198439990) (lf 12416606357) (lf 12416606357)) (node (lf 16577650887) (lf 1004418179181199434) (lf 16577650887) (lf 16577650887)) (node (lf 70926889558077) (lf 765703200681836582) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 88521223348365) (lf 8855220860888101011472) (lf 88521223348365) (lf 88521223348365)) (node (lf 136902151184537) (lf 131955623329876) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892547) (lf 909820588183601160) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 1062942977796407338) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 1062950674377506872) (lf 4765048839)) (node (lf 22542605918217) (lf 9297915703657241051164) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436383241) (lf 1062972117538930708) (lf 5436383241) (lf 5436383241)) (node (lf 16175194287) (lf 8707628891700623392780) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892968591) (lf 878301993096364056) (lf 8117513259410799607882) (lf 13892968591)) (node (lf 61026184060967) (lf 11274911784) (lf 61026184060967) (lf 61026184060967)) (node (lf 132505178595473) (lf 105015306682418) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147447) (lf 8117477200926966628372) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 1597516) (lf 14429905047) (lf 14429905047)) (node (lf 30239992635415) (lf 1116994970222952506) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694859) (lf 129757338239080) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345131228) (lf 891803990382641190) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86441664369572614215221262) (lf 1116971880478769168) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1126004372998078618) (lf 122604941836296) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693605) (lf 97860561813512) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 1098979471933243440) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006739467) (lf 3211625) (lf 120952453627964) (lf 1006739467)) (node (lf 57727649128457) (lf 105563585773596) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053962173196812426) (lf 1062954526426628132) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111225898279995991730552880) (lf 76970377838604) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5570207763) (lf 981870486713819164) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622121) (lf 7084369475098456277038) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206034056162730178) (lf 111057050353724) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 70926621122665) (lf 828752495148138532) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 828750302635278484) (lf 16107462768) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651925158) (lf 9150539929242110165056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 936825693675814920) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105567) (lf 936842186350526506) (lf 2105567) (lf 2105567))) (node (node (lf 2214830105) (lf 9150341748868272947224) (lf 2214830105) (lf 2214830105)) (node (lf 516151) (lf 12818350088) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 114354578489352) (lf 16577781927) (lf 16577781927)) (node (lf 3424553) (lf 129749620391984) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 120953259130928) (lf 1138823)) (node (lf 1466531) (lf 9150449835259330035736) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 860288693293219852) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 1098987168514752520) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143965709) (lf 3506553) (lf 990900775847247940) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 7600842277067709333544) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344237589254090412032012) (lf 990896932791222314) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846315699) (lf 8707854071681992327180) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321931657363) (lf 1080956280485314600) (lf 86321931657363) (lf 86321931657363)) (node (lf 11289920813158002606098) (lf 136351119769646) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510330785941) (lf 6980100164) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599003) (lf 936838887815807012) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 9297861653864642740240) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115288719529) (lf 16912449612) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 1062939679260966920) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 936842186350690346) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 891813885987225656) (lf 4630618117)) (node (lf 100616656707719) (lf 131951596797976) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575865442498) (lf 122605479002132) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1135039063399416036) (lf 738667309266403340) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154239499) (lf 878285499884830736) (lf 1099008059235991620) (lf 3154239499)) (node (lf 7315365937) (lf 8855274917277769089064) (lf 7315365937) (lf 7315365937)) (node (lf 8781650092016033906830) (lf 14966128688) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 1098959680723877908) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691192343) (lf 1135014320695902262) (lf 3691192343) (lf 3691192343)) (node (lf 16443138197) (lf 9150539923744552026166) (lf 16443138197) (lf 16443138197)) (node (lf 16711868629) (lf 122609505992784) (lf 16711868629) (lf 16711868629)) (node (lf 68726792364093) (lf 91263492030502) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 720662262378037388) (lf 100065222246416) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 33539064487979) (lf 119861129461846) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925283) (lf 1062942977795899400) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 936846584397054000) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3440987) (lf 891813888269008952) (lf 13355901063)) (node (lf 57727649128487) (lf 95667980976156) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979623499) (lf 860285396368900132) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 891789696731316236) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429028706310520840) (lf 1134996726496591896) (lf 1062960569982451786) (lf 82209907429028706310520840)) (node (lf 96218744414351) (lf 116559507521576) (lf 96218744414351) (lf 96218744414351)) (node (lf 131955422773392) (lf 122607895085112) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712130791) (lf 6789149506826970382372) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 13825761358) (lf 18143619751945) (lf 18143619751945)) (node (lf 93696104730989123407855638) (lf 131953878499386) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 1099008066416705644) (lf 121510733439179) (lf 121510733439179)) (node (lf 1139548161054703836) (lf 1098969576328691750) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1564833) (lf 138548129792016) (lf 1564833) (lf 1564833)) (node (lf 35738222026781) (lf 122606552645640) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443613413) (lf 1062947375842476040) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 114354578489392) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033287691) (lf 3375473) (lf 936857579513495612) (lf 5033287691)) (node (lf 101716168335525) (lf 10469605404) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162635) (lf 105014500917286) (lf 59928820162635) (lf 59928820162635)) (node (lf 140753663541484) (lf 1062926485121630220) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403094675) (lf 1080953531236483100) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 102266258800686) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206034056095482002) (lf 120959097602108) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872496543863466164280) (lf 909817289648767012) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107144219) (lf 16912769148) (lf 6107144219) (lf 6107144219)) (node (lf 1515577) (lf 136352327729216) (lf 1515577) (lf 1515577)) (node (lf 51132995575837) (lf 1098955282677071880) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056415) (lf 1098971775351783466) (lf 2056415) (lf 2056415))) (node (node (lf 4362346521) (lf 95667712540696) (lf 4362346521) (lf 4362346521)) (node (lf 1564855) (lf 122608834625544) (lf 1564855) (lf 1564855)) (node (lf 8121098345) (lf 129749620326408) (lf 8121098345) (lf 8121098345)) (node (lf 3440941) (lf 1062958370958917680) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 134148204068912) (lf 1204363)) (node (lf 15369314469) (lf 10201169944) (lf 15369314469) (lf 15369314469)) (node (lf 1663171) (lf 945860934504169484) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 1062964968028782600) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720901) (lf 3375485) (lf 936859778536783940) (lf 86321394720901)) (node (lf 3288686605) (lf 9297942731852075089960) (lf 3288686605) (lf 3288686605)) (node (lf 100949364644900102929465358) (lf 1098983323848310826) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867093) (lf 7748380189865518874644) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408787) (lf 11678277678) (lf 14295408787) (lf 14295408787)) (node (lf 16308953267) (lf 102266795671606) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206549) (lf 134153237332036) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250203) (lf 8707755005684329529380) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 92368640737296) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953526441) (lf 117661569302606) (lf 12953526441) (lf 12953526441)) (node (lf 106994141370981130044981282) (lf 91263491948552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 7674737340853250474026) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 101162049568824) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 9298275989428408090648) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489704943750) (lf 122605479100436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554573168868) (lf 6789149493632830849036) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9731956875) (lf 837759150552727568) (lf 9002920943954426413126) (lf 9731956875)) (node (lf 7315169293) (lf 7600923341861002149928) (lf 7315169293) (lf 7315169293)) (node (lf 44535523155985) (lf 134155384815664) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712114389) (lf 9002839851673342902292) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893331) (lf 1135009371618508858) (lf 10268893331) (lf 10268893331)) (node (lf 16443023509) (lf 138550679928886) (lf 16443023509) (lf 16443023509)) (node (lf 16644751572) (lf 1098993770618060882) (lf 16644751572) (lf 16644751572)) (node (lf 114852675792886373586534460) (lf 828753594928267302) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990878240020267148) (lf 864770298393133072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 94905178124558541550665754) (lf 138554572243056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 4026925064) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 101159096746032) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1677795335) (lf 3318163) (lf 936849884542795832) (lf 1677795335)) (node (lf 31339370061861) (lf 837755297698627612) (lf 31339370061861) (lf 31339370061861)) (node (lf 99740291179273090748661770) (lf 105014366863396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722695761) (lf 76972793659404) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697059469) (lf 878297595318222876) (lf 8707854110164899299410) (lf 114908697059469)) (node (lf 1071961176664260774) (lf 117659019165736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 50033618231379) (lf 1004423675531460664) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 8707610890496253411364) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345598984) (lf 14227767363) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101717107957911) (lf 9298276008120105762874) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 765688905285599240) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 9002956955159259398182) (lf 1056879) (lf 1056879))) (node (node (lf 1564827) (lf 85772107743256) (lf 1564827) (lf 1564827)) (node (lf 68723570860061) (lf 12818186248) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 936849882931986440) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 129749620326448) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10403029131) (lf 3482023) (lf 111057654333500) (lf 10403029131)) (node (lf 101166412513444) (lf 8855392004271011168284) (lf 101166412513444) (lf 101166412513444)) (node (lf 42336231399437) (lf 122606687420454) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 990868890010025996) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 878297596123529256) (lf 14161207443) (lf 14161207443)) (node (lf 7583703081) (lf 105564793733166) (lf 7583703081) (lf 7583703081)) (node (lf 51132995624981) (lf 129755190755388) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130745) (lf 90166933192740) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550643867) (lf 6420151563962208682000) (lf 12550643867) (lf 12550643867)) (node (lf 31339772715033) (lf 9298276011418640646208) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733455517) (lf 945837291111350280) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023615) (lf 828755793951522858) (lf 2023615) (lf 2023615))) (node (node (lf 12953329821) (lf 7822239225953552613400) (lf 12953329821) (lf 12953329821)) (node (lf 96716463925156082222497824) (lf 122609640030216) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108807751488355205487820840) (lf 114354578554888) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440943) (lf 111057654333488) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155659) (lf 3326259) (lf 114356189265968) (lf 155659)) (node (lf 303139) (lf 8043618169236979400728) (lf 303139) (lf 303139)) (node (lf 106115624272032) (lf 129757338238984) (lf 106115624272032) (lf 106115624272032)) (node (lf 8255266891) (lf 134148203773960) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476885643) (lf 3309941) (lf 120953259130940) (lf 11476885643)) (node (lf 7181033515) (lf 136349911810076) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162629) (lf 105014769451050) (lf 59928820162629) (lf 59928820162629)) (node (lf 7718199347) (lf 7748542315054057996300) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 878307491728326696) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 11677564974) (lf 62126769446953) (lf 62126769446953)) (node (lf 51132995510293) (lf 122608834625604) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615731) (lf 90164517371940) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111115) (lf 6198808649475800924176) (lf 14698111115) (lf 14698111115)) (node (lf 66524816023577) (lf 1117009263874179148) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135028616763703452) (lf 90163174998024) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067577) (lf 891806189405831210) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 97863514751026) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 9298086838244058185752) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412128261) (lf 1062972117002059788) (lf 46734412128261) (lf 46734412128261)) (node (lf 8389533805) (lf 134148204068872) (lf 8389533805) (lf 8389533805))) (node (node (lf 85771370446980) (lf 3539325) (lf 114356189265988) (lf 85771370446980)) (node (lf 4093992973) (lf 100066832859176) (lf 4093992973) (lf 4093992973)) (node (lf 131405666967751) (lf 12818284592) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724936101522781798484) (lf 81367887380500) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295441557) (lf 963877534855512118) (lf 14295441557) (lf 14295441557)) (node (lf 133603213598867) (lf 8855301946572114755638) (lf 133603213598867) (lf 133603213598867)) (node (lf 14430134471) (lf 122608834904134) (lf 14430134471) (lf 14430134471)) (node (lf 68727732084845) (lf 8707854084876131860516) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86322065875085) (lf 7084333429808762830864) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622809) (lf 119860995244116) (lf 16711622809) (lf 16711622809)) (node (lf 1876131) (lf 93462515236872) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 8707800044979138199594) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 945857082321043512) (lf 2617319431)) (node (lf 1384489) (lf 92369446043676) (lf 1384489) (lf 1384489)) (node (lf 5436399625) (lf 1004418175557320724) (lf 5436399625) (lf 5436399625)) (node (lf 16175194347) (lf 765688907030675468) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 878287699444989976) (lf 1098987168515031110) (lf 13892706443)) (node (lf 1433647) (lf 9150449844055423057960) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 945860937054306354) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040563618513108) (lf 1062930883168206868) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642899) (lf 1080971125838446656) (lf 14429642899) (lf 14429642899)) (node (lf 134152767963284) (lf 9150449853951027707962) (lf 134152767963284) (lf 134152767963284)) (node (lf 16644735128) (lf 1099000919389798492) (lf 16644735128) (lf 16644735128)) (node (lf 141304224719069) (lf 91264028999718) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221207) (lf 954842291477512208) (lf 221207) (lf 221207)) (node (lf 138001260044443) (lf 14966128703) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258149) (lf 6979715080) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 990893079265738800) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2751668233) (lf 3260771) (lf 111055641018428) (lf 2751668233)) (node (lf 57727112224777) (lf 9297996768450533867548) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398212802) (lf 1004423674189283364) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 111225898279995991999184944) (lf 7453313345080875483148) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 114359947894924) (lf 864780749122306076) (lf 114359947894924) (lf 114359947894924)) (node (lf 4362477615) (lf 9150666016837537234984) (lf 4362477615) (lf 4362477615)) (node (lf 120410953392339) (lf 12818350140) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 7674611236765148987428) (lf 2039929) (lf 2039929))) (node (node (lf 10805780629) (lf 1135024766928781398) (lf 10805780629) (lf 10805780629)) (node (lf 135801968418983) (lf 1135012667535753280) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294605) (lf 76970377445384) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105595) (lf 93463052156970) (lf 2105595) (lf 2105595))) (node (node (lf 1564815) (lf 7822176175558769311768) (lf 1564815) (lf 1564815)) (node (lf 1564735) (lf 12818284552) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 4563894280) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 115454224400432) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 115455700910128) (lf 1204357)) (node (lf 1351843) (lf 8043645190834743672856) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119008) (lf 1004384090159480844) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726091) (lf 990900775847247880) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143932939) (lf 3424633) (lf 1099008059235991612) (lf 42333143932939)) (node (lf 837765199679471754) (lf 9298275991627431346204) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458639373) (lf 93464864260138) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880275) (lf 936825695286984716) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981044251920580612) (lf 11275624488) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439284424723) (lf 8043744282121173909550) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443416787) (lf 120959097602116) (lf 16443416787) (lf 16443416787)) (node (lf 8255135803) (lf 1062939679261163556) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537051025429) (lf 85771570872336) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416639145) (lf 1135026961187029068) (lf 12416639145) (lf 12416639145)) (node (lf 778331) (lf 891802890870751240) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 1098971775351881770) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 9003001997752602951730) (lf 2483101701)) (node (lf 100617059377319) (lf 9298113859841822457880) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023109831) (lf 860280997248581652) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091627) (lf 6272631652368769122316) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973575) (lf 3441023) (lf 1098999263142838340) (lf 1140973575)) (node (lf 3288637453) (lf 7084387486198430908456) (lf 3288637453) (lf 3288637453)) (node (lf 8191291231262545068174) (lf 115461539381296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664576213) (lf 990873288056373268) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408773) (lf 1080971125167358006) (lf 14295408773) (lf 14295408773)) (node (lf 16443187379) (lf 12214435894) (lf 16443187379) (lf 16443187379)) (node (lf 14430036119) (lf 1004423676739420234) (lf 14430036119) (lf 14430036119)) (node (lf 68727329366109) (lf 7305676356389798494246) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682645) (lf 9150368766067990708240) (lf 121506840682645) (lf 121506840682645)) (node (lf 136901614182553) (lf 136353669906516) (lf 136901614182553) (lf 136901614182553)) (node (lf 1892515) (lf 936842186350477320) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 1098971775352242218) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 1098979471933341752) (lf 11208351879)) (node (lf 57727112241189) (lf 6862972507520915324956) (lf 57727112241189) (lf 57727112241189)) (node (lf 7046995977) (lf 1099000914557960212) (lf 7046995977) (lf 7046995977)) (node (lf 16040943823) (lf 828739301008605196) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600842263877932630150) (lf 927848735823216664) (lf 9002956974950468698186) (lf 7600842263877932630150)) (node (lf 25841409253391) (lf 1080956277062467624) (lf 25841409253391) (lf 25841409253391)) (node (lf 16107839694) (lf 122607492726834) (lf 16107839694) (lf 16107839694)) (node (lf 7986798647) (lf 9002920916466635718676) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 138546787221539) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424633258023) (lf 1135009369000869946) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 134153237332072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975724) (lf 945847186716393510) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319067) (lf 113259361976336) (lf 1319067) (lf 1319067)) (node (lf 1126004372998013082) (lf 105013292728328) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852564549) (lf 97861098684424) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 4563894320) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2885787659) (lf 3260777) (lf 6979878972) (lf 2885787659)) (node (lf 57728185999369) (lf 8855301932278463594524) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 1062972118612672548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225898279994892218925104) (lf 909804095509331980) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3422773267) (lf 981891931620196380) (lf 3422773267) (lf 3422773267)) (node (lf 26941189333009) (lf 100067235512366) (lf 26941189333009) (lf 26941189333009)) (node (lf 8043744303020015894674) (lf 122609103093820) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306077753) (lf 90163980402724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 9298113881832055013440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398229021) (lf 990868890009567240) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105535) (lf 990885382684278826) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 9297915701458217795608) (lf 2214830097) (lf 2214830097)) (node (lf 516143) (lf 6375899144) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 115454224334856) (lf 15503777959) (lf 15503777959)) (node (lf 3457321) (lf 134148203774000) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1062970465587003440) (lf 1204359)) (node (lf 1351717) (lf 9298023787849274884120) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 105012756185100) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 1062960569982205960) (lf 16846250187) (lf 16846250187))) (node (node (lf 5167521805) (lf 3539321) (lf 108858631045188) (lf 5167521805)) (node (lf 8633913991695749628042) (lf 95668786282536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344827939109294114947084) (lf 105014769811498) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16309182643) (lf 1062926485121990668) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876947) (lf 1080971124227833896) (lf 10268876947) (lf 10268876947)) (node (lf 11289920815357025861650) (lf 138550143057966) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16443482325) (lf 14966128708) (lf 16443482325) (lf 16443482325)) (node (lf 16980598971) (lf 90166933356580) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 6420223621556246741008) (lf 51129237020685) (lf 51129237020685)) (node (lf 101717107875993) (lf 1117024657037197388) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827031) (lf 765703198936973320) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 93465468239914) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 909828284765143096) (lf 2483200005)) (node (lf 127005875314855) (lf 136349643374616) (lf 127005875314855) (lf 127005875314855)) (node (lf 963883583311200390) (lf 860285395295158292) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957302051044) (lf 738667311682322444) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301723147) (lf 878294295977984016) (lf 7674755370644922777670) (lf 5301723147)) (node (lf 7315267597) (lf 9150422822457658785832) (lf 7315267597) (lf 7315267597)) (node (lf 1712209) (lf 129755190755376) (lf 1712209) (lf 1712209)) (node (lf 139104933028053) (lf 828743699860488212) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838675991) (lf 864793393975787578) (lf 5838675991) (lf 5838675991)) (node (lf 12416491669) (lf 117659958689846) (lf 12416491669) (lf 12416491669)) (node (lf 14430150809) (lf 990907379560972370) (lf 14430150809) (lf 14430150809)) (node (lf 114852675792889672658288700) (lf 91264028901414) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117288054694580748428) (lf 9150404794865009737744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33539064487963) (lf 131955757547606) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990851) (lf 1098971775351734280) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 990889780730806320) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 9002902921859335503928) (lf 13356032135)) (node (lf 31338833174537) (lf 8855220867485170778140) (lf 31338833174537) (lf 31338833174537)) (node (lf 50032947060747) (lf 860288694903832612) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040714415) (lf 909804095509233676) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849072140) (lf 756694358065217564) (lf 9003074068540780544074) (lf 82209907429036952849072140)) (node (lf 131403384971431) (lf 8855392010868080934952) (lf 131403384971431) (lf 131403384971431)) (node (lf 131955422773392) (lf 1004413779926663224) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712130775) (lf 747687702123823140) (lf 16712130775) (lf 16712130775))) (node (node (lf 31337759285257) (lf 13826023502) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 136351925076026) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 666609712007053320) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609204256988) (lf 891803992664358950) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1826977) (lf 9298239956233342550032) (lf 1826977) (lf 1826977)) (node (lf 68723839311931) (lf 122606686879752) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676901) (lf 101159096745992) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 115454224334896) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033517067) (lf 3408241) (lf 108858631045180) (lf 5033517067)) (node (lf 101166412513444) (lf 1134992876326453276) (lf 101166412513444) (lf 101166412513444)) (node (lf 44535388921869) (lf 105014501015590) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124990160) (lf 891789696731480076) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12013707411) (lf 1116982328255512604) (lf 12013707411) (lf 12013707411)) (node (lf 62125695688721) (lf 9297996778346138517550) (lf 62125695688721) (lf 62125695688721)) (node (lf 1744981) (lf 122610311200828) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259417144) (lf 936838887815643172) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107389979) (lf 16913031292) (lf 6107389979) (lf 6107389979)) (node (lf 35737953558569) (lf 138551351017536) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718556701) (lf 81367081844744) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056383) (lf 801734196724121642) (lf 2056383) (lf 2056383))) (node (node (lf 4362346513) (lf 8855220865286147522584) (lf 4362346513) (lf 4362346513)) (node (lf 1564847) (lf 122609103093768) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 134148203708424) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 936859778536783920) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 1099008059235991600) (lf 1335435)) (node (lf 15369281669) (lf 1116976278525280280) (lf 15369281669) (lf 15369281669)) (node (lf 1728707) (lf 990896930777956364) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 1098993765584617480) (lf 1941613) (lf 1941613))) (node (node (lf 702640716170477700) (lf 3391869) (lf 945866977925742660) (lf 702640716170477700)) (node (lf 7315267627) (lf 7084369471799921393704) (lf 7315267627) (lf 7315267627)) (node (lf 100949364644900102929432590) (lf 1099000916034355242) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434676557187077582389332) (lf 9002758786880050085908) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 86321931657349) (lf 13087653934) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824083) (lf 9297996782744185028662) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364884) (lf 134155384815684) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846250171) (lf 8117477209723059650596) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 8855193839290336739344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526425) (lf 119860592590926) (lf 12953526425) (lf 12953526425)) (node (lf 1892581) (lf 91266444738568) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281792) (lf 891806191687614506) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 1062950674377441336) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 6420223628153316507676) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436399685) (lf 105013293121556) (lf 5436399685) (lf 5436399685)) (node (lf 1957999) (lf 747674510937079820) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 878304191582781456) (lf 936857581124190278) (lf 9731956871)) (node (lf 7315365901) (lf 7822284270745919422504) (lf 7315365901) (lf 7315365901)) (node (lf 7583965263) (lf 860288695843356722) (lf 7583965263) (lf 7583965263)) (node (lf 139104664461525) (lf 81368424349716) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268893319) (lf 1135014320964337722) (lf 10268893319) (lf 10268893319)) (node (lf 101167016476820) (lf 864793388137316410) (lf 101167016476820) (lf 101167016476820)) (node (lf 14363033752) (lf 1099000918718709842) (lf 14363033752) (lf 14363033752)) (node (lf 139105067245805) (lf 828753595465138214) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990879889489035404) (lf 105562780467216) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 94905178124558541550600218) (lf 138555109113976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 4563795976) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 101159633616944) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1677795333) (lf 3514795) (lf 9002956965054864048184) (lf 1677795333)) (node (lf 26940786647049) (lf 7822257242551085383708) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233316286277107722) (lf 122606552907812) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722695729) (lf 1062926485121531916) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114909770817677) (lf 819744752848519196) (lf 9003002015344788996178) (lf 114909770817677)) (node (lf 1071961176664260750) (lf 119858042454056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 63228026216531) (lf 105015709335608) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781975) (lf 765702099828031524) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345582600) (lf 14228676692) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 135802102669491) (lf 954868679756578880) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 76969035268104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 9003001991155533185062) (lf 1007735) (lf 1007735))) (node (node (lf 1826971) (lf 6420223625954293252120) (lf 1826971) (lf 1826971)) (node (lf 4362575901) (lf 14965669896) (lf 4362575901) (lf 4362575901)) (node (lf 7047274567) (lf 945857082320945160) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 134148203708464) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11476770955) (lf 3506545) (lf 1062960569982206012) (lf 11476770955)) (node (lf 12349415590) (lf 9150539909450900865052) (lf 12349415590) (lf 12349415590)) (node (lf 59929625469003) (lf 1062954526560845862) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255348851) (lf 76972793823244) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013756563) (lf 878301994170105896) (lf 12013756563) (lf 12013756563)) (node (lf 4362477585) (lf 8855301942174068244526) (lf 4362477585) (lf 4362477585)) (node (lf 64327135158341) (lf 129757338239036) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018101) (lf 1062939679261065252) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698127515) (lf 6715299469142098378768) (lf 14698127515) (lf 14698127515)) (node (lf 66524279136297) (lf 954876376337989708) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 990873288056143880) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 828755794488393770) (lf 1958111) (lf 1958111))) (node (node (lf 10805780625) (lf 100065759117336) (lf 10805780625) (lf 10805780625)) (node (lf 96718788228421268288241712) (lf 122610311200776) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925227) (lf 115454224400392) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 1062960569982206000) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 1062963868517138480) (lf 77978150488493595035746308)) (node (lf 319523) (lf 9150422813661565763608) (lf 319523) (lf 319523)) (node (lf 140750441922744) (lf 134153237331976) (lf 140750441922744) (lf 140750441922744)) (node (lf 7181262891) (lf 909835981346619400) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3342709) (lf 1098999263142838332) (lf 13624369291)) (node (lf 102816082649227) (lf 138548935098396) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388872717) (lf 93464864194602) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 8117477196528920117260) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 927848736896958504) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695639569) (lf 113261375242286) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327672045589) (lf 122609103093828) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615723) (lf 909817289648865316) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698373275) (lf 6420169578360718196752) (lf 14698373275) (lf 14698373275)) (node (lf 66524279021593) (lf 1135023662652096588) (lf 66524279021593) (lf 66524279021593)) (node (lf 138553297944732) (lf 828752495148040200) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067569) (lf 936842186350624810) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3506497) (lf 1062947375842623538) (lf 1089541)) (node (lf 56628540203047) (lf 8043735262827291246616) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943859833552900) (lf 1098983321835044876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584194637) (lf 1099008059235991560) (lf 7584194637) (lf 7584194637))) (node (node (lf 85771571798148) (lf 3359103) (lf 1062963868517138500) (lf 85771571798148)) (node (lf 7315365931) (lf 8855256902879259574312) (lf 7315365931) (lf 7315365931)) (node (lf 114912858267791) (lf 14965768240) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724936103172250566740) (lf 81368424251412) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537312389) (lf 981891933365026870) (lf 10537312389) (lf 10537312389)) (node (lf 8929061901273685835922) (lf 9150449851752004452406) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650899) (lf 1062972120894373958) (lf 16577650899) (lf 16577650899)) (node (lf 68727732084797) (lf 1062939679261524004) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121506572230805) (lf 783705505100316688) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115288604825) (lf 8855419056655101018196) (lf 106115288604825) (lf 106115288604825)) (node (lf 1925351) (lf 93463052107784) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 9002947950159027896362) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 990893079265837112) (lf 4764803079)) (node (lf 26940786663461) (lf 8855193845887406506012) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047012361) (lf 1004423673115541524) (lf 7047012361) (lf 7047012361)) (node (lf 16175194343) (lf 7305676342096147333132) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 878294296514854936) (lf 936859780147445834) (lf 11745222791)) (node (lf 26941189349415) (lf 9298023796645367906344) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418129) (lf 990896933328093234) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023543) (lf 7453376399873705295892) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 1135012670153392192) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 9298023806540972556346) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 129749620686911) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 91266444918822) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221199) (lf 9664299024) (lf 221199) (lf 221199)) (node (lf 855786745484361882) (lf 12818645087) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852630117) (lf 129749620228104) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 101162049536048) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 114354578554940) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 864776895462899740) (lf 31339370061833) (lf 31339370061833)) (node (lf 981897982089117834) (lf 105014367158308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111225344864161882050265136) (lf 828739304229896204) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1204243) (lf 927848736091652124) (lf 1204243) (lf 1204243)) (node (lf 3288719377) (lf 9298239969427482083368) (lf 3288719377) (lf 3288719377)) (node (lf 133605092925651) (lf 14965833788) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528440393833) (lf 765702103586127908) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416393365) (lf 14631329882) (lf 12416393365) (lf 12416393365)) (node (lf 135801968418967) (lf 113262583201856) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605909) (lf 891789696731021320) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 891806189405732906) (lf 2105591) (lf 2105591))) (node (node (lf 1826959) (lf 92369177608216) (lf 1826959) (lf 1826959)) (node (lf 532543) (lf 6375833608) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 108856349261832) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 120952453627952) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1062964968028782640) (lf 1335429)) (node (lf 1368227) (lf 105563317338136) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 860277698176778252) (lf 1597507) (lf 1597507)) (node (lf 15906726059) (lf 108858631045128) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140957189) (lf 3449251) (lf 909835981346619460) (lf 1140957189)) (node (lf 1053944579064422562) (lf 7084333443002902364200) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928551661581) (lf 122606955561002) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 8707800028486463782924) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 11274838056) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 63225878470707) (lf 119858445107246) (lf 63225878470707) (lf 63225878470707)) (node (lf 14295916693) (lf 122610311200836) (lf 14295916693) (lf 14295916693)) (node (lf 16980599027) (lf 1098968476816998436) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237069845) (lf 8855139796094808195088) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416639129) (lf 16107044940) (lf 12416639129) (lf 12416639129)) (node (lf 778327) (lf 936838887815544840) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 891806189405896746) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 1062947375842918450) (lf 4630585349)) (node (lf 96218610196615) (lf 119856968712216) (lf 96218610196615) (lf 96218610196615)) (node (lf 118211393151111) (lf 1004396185324437524) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091621) (lf 738667307924226060) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154255887) (lf 3473791) (lf 129749620686916) (lf 3154255887)) (node (lf 7315267621) (lf 7822257249148155150376) (lf 7315267621) (lf 7315267621)) (node (lf 8781650092566125297806) (lf 120959097602096) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549875) (lf 81370840170516) (lf 16980549875) (lf 16980549875))) (node (node (lf 7822122132367603810436) (lf 1116999922186387510) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12013838485) (lf 1116992771199696950) (lf 12013838485) (lf 12013838485)) (node (lf 16577650839) (lf 122609103339594) (lf 16577650839) (lf 16577650839)) (node (lf 68727329366077) (lf 8707628905994274553894) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682637) (lf 9297942718657935556624) (lf 121506840682637) (lf 121506840682637)) (node (lf 9150449853405433495704) (lf 138552693194836) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1990891) (lf 990885382684229640) (lf 1990891) (lf 1990891)) (node (lf 3457291) (lf 828760191729549360) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 7674737348549831868472) (lf 13355835527)) (node (lf 31339370061863) (lf 7084333436405832597532) (lf 31339370061863) (lf 31339370061863)) (node (lf 7047094281) (lf 860280998322323492) (lf 7047094281) (lf 7047094281)) (node (lf 16040943791) (lf 76969840869388) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 13087473688) (lf 8707854105766852788298) (lf 1187857)) (node (lf 91276186993368266130636814) (lf 1116985074618302504) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027440272) (lf 105015708975160) (lf 14027440272) (lf 14027440272)) (node (lf 7986667575) (lf 990873288862040084) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 138551552344140) (lf 1253401) (lf 1253401)) (node (lf 93694038668630720082395158) (lf 116560715481146) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357895706) (lf 134155384815720) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975708) (lf 91266444984358) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319063) (lf 131951059927056) (lf 1319063) (lf 1319063)) (node (lf 9224227823600260169882) (lf 122605478772744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 936846584397053960) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 108856349261872) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033271307) (lf 3244397) (lf 129749620391996) (lf 5033271307)) (node (lf 89464347826477860678582280) (lf 9150449837458353291292) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535388921925) (lf 1098983323445657636) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192107217) (lf 936825693676208140) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5570453523) (lf 10940022812) (lf 5570453523) (lf 5570453523)) (node (lf 62125695688745) (lf 7084387489496965791790) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929188018558074372242) (lf 114355585286204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259515496) (lf 90164517273636) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1946378251) (lf 16107724912) (lf 1946378251) (lf 1946378251)) (node (lf 9076653869361651826838) (lf 119859653066816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 76972793364488) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 93465468076074) (lf 2056439) (lf 2056439))) (node (node (lf 4362346525) (lf 6715398552731947221016) (lf 4362346525) (lf 4362346525)) (node (lf 1581247) (lf 14965833736) (lf 1581247) (lf 1581247)) (node (lf 1108016365720617126) (lf 120952453562376) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506473) (lf 936857579513495600) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1098999263142838320) (lf 1335431)) (node (lf 10773348921001831055364) (lf 954846689524023320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 680003) (lf 105012756250636) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 114356189265928) (lf 16846250155) (lf 16846250155))) (node (node (lf 5167620109) (lf 3187075) (lf 1062958370958917700) (lf 5167620109)) (node (lf 3288686629) (lf 8855220874082240544808) (lf 3288686629) (lf 3288686629)) (node (lf 100344827939109294114897932) (lf 122606955855914) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224480056519836713138) (lf 738671705970737172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 1134999476013858856) (lf 10537312403) (lf 10537312403)) (node (lf 12550856883) (lf 9298239972726016966702) (lf 12550856883) (lf 12550856883)) (node (lf 14832803989) (lf 129755190755396) (lf 14832803989) (lf 14832803989)) (node (lf 16846315739) (lf 1062939679261229092) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 7084306408210998558736) (lf 51131384569877) (lf 51131384569877)) (node (lf 136901614297257) (lf 1135043453861691468) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827023) (lf 91262686642184) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 1062942977796112426) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 936849882932019256) (lf 4630683653)) (node (lf 100617059360903) (lf 138548666662936) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035941177349128326) (lf 1004400583371014164) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 138554573168874) (lf 8707601870102859120652) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301723143) (lf 878297594512916496) (lf 7748542346939895201862) (lf 5301723143)) (node (lf 4093943821) (lf 9297996775047603634216) (lf 4093943821) (lf 4093943821)) (node (lf 5436465229) (lf 129757338239024) (lf 5436465229) (lf 5436465229)) (node (lf 16980582645) (lf 7748461254658811691028) (lf 16980582645) (lf 16980582645))) (node (node (lf 3691175955) (lf 12483584058) (lf 3691175955) (lf 3691175955)) (node (lf 16443187365) (lf 131953610063926) (lf 16443187365) (lf 16443187365)) (node (lf 16711868569) (lf 115461539561554) (lf 16711868569) (lf 16711868569)) (node (lf 114852675792889672121417788) (lf 936839987327270950) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990879889489084564) (lf 7084387473004291375120) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 32439015923739) (lf 138553095848026) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 97859890708488) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 97863514603568) (lf 3522833) (lf 3522833)))) (node (node (node (lf 891803995751956615) (lf 3490139) (lf 8117477220718175928376) (lf 891803995751956615)) (node (lf 57728185999399) (lf 7822239228152575868956) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829040082955) (lf 105014366797860) (lf 58829040082955) (lf 58829040082955)) (node (lf 8855513644349823500462) (lf 936825693676109836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072136) (lf 878294296783290396) (lf 945870277937086544) (lf 82209907429036952849072136)) (node (lf 131403384971407) (lf 9150539916047970631720) (lf 131403384971407) (lf 131403384971407)) (node (lf 16107839632) (lf 945860937456959544) (lf 16107839632) (lf 16107839632)) (node (lf 16712130743) (lf 7674593222366639472676) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598996) (lf 1117005970372755534) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730988573316399126) (lf 138550948364346) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003542139083) (lf 738667307118723080) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 936839988938145830) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 6862891440528599253016) (lf 1269911) (lf 1269911)) (node (lf 4094124061) (lf 105014769303560) (lf 4094124061) (lf 4094124061)) (node (lf 16443547813) (lf 101159633616904) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 120952453562416) (lf 3440927) (lf 3440927)))) (node (node (node (lf 80396297311661228071944203) (lf 3441009) (lf 945866977925742652) (lf 80396297311661228071944203)) (node (lf 101166412513444) (lf 8043708243428550230044) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132458688581) (lf 122606687125542) (lf 51132458688581) (lf 51132458688581)) (node (lf 140753663541456) (lf 909804095509397516) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161191059) (lf 1134996726765027356) (lf 14161191059) (lf 14161191059)) (node (lf 4362477609) (lf 864786791067549742) (lf 4362477609) (lf 4362477609)) (node (lf 51132995625029) (lf 12818645052) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710125199416) (lf 945846087204601892) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537361555) (lf 1135043456478969976) (lf 10537361555) (lf 10537361555)) (node (lf 35737953558553) (lf 9150666030031676768320) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718491165) (lf 81367887151112) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023663) (lf 7305712387385840779306) (lf 2023663) (lf 2023663))) (node (node (lf 10805813401) (lf 7084369463003828371480) (lf 10805813401) (lf 10805813401)) (node (lf 1581121) (lf 122609505796104) (lf 1581121) (lf 1581121)) (node (lf 7584161833) (lf 108856349327368) (lf 7584161833) (lf 7584161833)) (node (lf 3359023) (lf 945866977925742640) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3375425) (lf 97861098766386) (lf 1597579)) (node (lf 1026913085091496068) (lf 1134990677303197720) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5704884293) (lf 1004423672578670604) (lf 5704884293) (lf 5704884293)) (node (lf 7584194667) (lf 1062970465587003400) (lf 7584194667) (lf 7584194667))) (node (node (lf 702640716170477700) (lf 3416479) (lf 990902974870536260) (lf 702640716170477700)) (node (lf 4093992997) (lf 819747496258879528) (lf 4093992997) (lf 4093992997)) (node (lf 114912858300615) (lf 105015306240048) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724936103172250681444) (lf 765693305077186580) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537345173) (lf 1116999921649516590) (lf 10537345173) (lf 10537345173)) (node (lf 16308986035) (lf 864791189114060854) (lf 16308986035) (lf 16308986035)) (node (lf 1761367) (lf 1004413780866187334) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 8707773020082839044132) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 9150341744470226436112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16711688377) (lf 131955220676686) (lf 16711688377) (lf 16711688377)) (node (lf 1925349) (lf 1062940778772611080) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 8707755008982864412714) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 891813885987291192) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 6862945485923151052828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047012421) (lf 122605479165972) (lf 7047012421) (lf 7047012421)) (node (lf 7584211023) (lf 8707610877302113878028) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 10939924496) (lf 8707800060372300988486) (lf 11745239183)) (node (lf 11068532865974057385996) (lf 8043645199630836695080) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 5436465169) (lf 105015306321970) (lf 5436465169) (lf 5436465169)) (node (lf 16980549861) (lf 990873288056471572) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282175639) (lf 927848738507571264) (lf 12282175639) (lf 12282175639)) (node (lf 134152768077988) (lf 7822284280641524072506) (lf 134152768077988) (lf 134152768077988)) (node (lf 136353804877976) (lf 122610311299164) (lf 136353804877976) (lf 136353804877976)) (node (lf 139105067245789) (lf 7305739406784581795878) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270363) (lf 8855301925681393827856) (lf 270363) (lf 270363)) (node (lf 102816351084699) (lf 105012756471820) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 108856349163528) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 891813885987192880) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 8707854095871248138296) (lf 22541666230281)) (node (lf 57727649128485) (lf 102265050841116) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291233317385788735498) (lf 909832139095752740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722499121) (lf 1098955282677366796) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87970662170764) (lf 878301993364799516) (lf 9003074078436385194076) (lf 87970662170764)) (node (lf 1071961176664227982) (lf 131952670539816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618214931) (lf 122607895380024) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 765702100633337892) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 1135023667417153620) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 12885524544) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 801717702841434120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 1062940778773151782) (lf 1007727) (lf 1007727))) (node (node (lf 1237135) (lf 6715371531134182948888) (lf 1237135) (lf 1237135)) (node (lf 8389140541) (lf 105015708942344) (lf 8389140541) (lf 8389140541)) (node (lf 7047274535) (lf 101162049536008) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 108856349327408) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13624254603) (lf 3539313) (lf 1098989367538040892) (lf 13624254603)) (node (lf 12349415588) (lf 9298113862040845713436) (lf 12349415588) (lf 12349415588)) (node (lf 51132458688525) (lf 105014769352746) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 1062926485121695756) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 837761900606865448) (lf 14161240211) (lf 14161240211)) (node (lf 7583834161) (lf 9150449847353957941294) (lf 7583834161) (lf 7583834161)) (node (lf 46734814781461) (lf 134153237332028) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114361) (lf 828752495416639524) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627475) (lf 7084234350616960499728) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 13825065036) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053717661) (lf 1098959680723648520) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958079) (lf 7674674290458467172394) (lf 1958079) (lf 1958079))) (node (node (lf 12953329817) (lf 9150404799263056248856) (lf 12953329817) (lf 12953329817)) (node (lf 96718788228421268288241696) (lf 12818645000) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449976939) (lf 120952453627912) (lf 7449976939) (lf 7449976939)) (node (lf 3162419) (lf 1098989367538040880) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p28036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106c8a651538d2a454a8a0c41b228144862089120a27b0fa489e51058836441288bc3f5222d03ce1f880f2a21315f488442db87ea0b6a170c3f505c112ce2cb84b2851b0844146429184220a42147c211051d15662c9855888db106c23644678836119a232c41b08c912b62cb84ac8957165c25544b18b2e12c21b5c3f306d50dbe1f9836e86e30fcc1b844eb883a13aa1e7c3f1079d0f261f883c8878f0fc41e34241841e090211ec20f0479090e10782428527084414944f3883a13ca276c41d09d908ee107823a8873106421c45318b2a14c21b4c3f306d10db61f9836ca2070fc4881432784260c9a14ac211052910de20c8436886710642194435883210d2234c41b08d111ae20d846a89e31074278440787de101a202c3ef080915862c985608abb164c2ae455b8b26156a2afc5930abd10ee20c843aa33b0e648ce51918baa453a8c4c41d231145d610891748b7316e48c851bd83f6457a892c3f3224946ee3258676a37303a41899159021d46de071804d047d1f0e44787c28fab1f540e547eb911e1faa427c85d109d202e447880aa36b01340f451b38c9619ca8d8c1fd01c546be0bd81b29d3b20c44424e999d323a728d6c1fb081546ae0ff840aa3531ef444251a78bd61c0a8d2c62d0c5e16ea889c185222510ee02a85ed08751c3e10987150e1e0c9a8d1c0c7018600928d0c0110b46029a8cfc5ab003208fa8cec3f30dae04fc1b6519b9d5a3f5c0c98e58a3330be417d89be9d371c4c2be874e89df10742774e999d323a6c2848f4c9d33140427e8e98a32f0fd405f91168fa320ac3e84f5b83fa05aa6bec715079135b62ca853a953b191c32285ba93ef0fcc09f8368911b223c44649df93ee2a744f0837913bd2a761c2837f153927de1c3837d070627da6aacf5b1ada065c0cc8d549adb35f40c98d6c9eb735dc6b181951bdd2aa623c848f1d1513be34a84ee93ff2aa44ff4f53a30629bc1e88a629d3b3a747ad84ff1ea546567f68eb309fe4042277c10109dd464e20d86190b7546462d5801904810f2e1f883ca964f07340eb816a95532c9c1c0837715512c9e562837b164d284e0ea81e302d527fe4ff89eb06ea284a8c7d18503ee075c0db518d8b2a14fa8c5c327004a0a1c0c183cca313164c2ca84eaa30f17ac2f387808627082c189518583ee05aa8c1c3d707ba2d128c0c2b3057a38ba8bfc41d01ee13ba8bec715079544e63c9913888131e54204493f883a13ba3d6c85b0f59233648388cd070224fa8bdc3ef03fe10221e6c3f1079945e61f88715079945de0bd81b8a2eb1864044829285bf0fd416f517387de07ec2025171a2e2392c721829d1ce5392e87282991c9545c67208e4f054e397287dc2b121f545be16d8e938ca6193c2dd4e879d0e45bc73d84791d2545be743916f08ee39fa8b7c47d1d0f3a24743848b1ced45b623f847b215545ae01991698b92109a418c85b10611ef642d87bca2cf10442468195224244d48b2c8330f7f20743df51638b3e1684390509b8bda426a8b0c89d113e21d28afc795081545763c483fea2b7080420551598ffe1ee28abd1470f221e028aac4190b2e165421d47ff912e1ffa072c6250c4e2e4a070c0e503a20382177c2ef060a26928a9c10109e50d4e1f58352a2a30d6484d514f807a029a8a6c07f08cd452e0be817908cd45262ca8145004a05dc0f447f791521fda3e5c89f0f95451e388870f0b75450e100821f817e038a053c20d043d028e051800b014d08fe107823ea20b01fc234509b841e4412747d00708f23fd2741ce83214e450c84d4e839d0611ec23c8e8e9d0743242478e82881b0fbc206514582e6153a8a1c48108f239e2257c597019612ba8a0c07f08d544fe01d80f1004944f63868175077544ee1f8871d227319143c051378b260fc438f8780837b02fc10080de837706ec0e681bca26b1424074810ea2670e041bd8b1ea263171410b512f840a1f7c10b512d8e2a1e02895c62f0b0d44a604e81a5035607a2437c88910dd449e39786a48f4f1e9c44186a4a24b1b840a5836c906b20d444b882ca24720d444b87dea243173401b8509084d447e28080eb021d4476087911b8fc21eee43887ba8f8b04d4364815b0dea1f1442e8892a23307440e782df0eee0dba88bc64b05bd44561f581330d960d5437a88071152222a889c7130ab9444603e809c8cf3106c88846758cea1da433c51118c32022423440f38e3a0f22078c0f301e207a2257c655095d0b761fa82dc8eab165c32a84b28ea71d4c3b28754a21f04fc1c7816aa21b165c25748998ec619ac45388a910e520ee43d883a90d711f47f34847828207a2400c7a7108d1e8e3d1886a8fcf1e9c400463b91321f9a16cc3f505b105160a28149004918de31d859f0c6d442e0a38143004904ee09e813b0049102e1f7840aa2131c4c0be855ca20f02bc17880d6a20b0154120510383f6102a200c3e70801440687f8e4105763dc287fc2af055a0a5c72550fd9c5e3bf41548edca1f70ad414d8f8aa1f3073c0eb81b8a1ef43dc82c848f208143de240847b209543d610780190b56090a879c1d103b206e2878c76d0eca05ec1e5465fa1e2197c32d8fd8a1e33f6c3309088a1db43b4877c4c3097a2dfa876cb8f21d7131425b89cca1d31db43b590e7809a01440f450e5857a0acc1538e40a1c70a9c15982b91db9) (ReplayFast.packedGroup 6 0x6f403e9279243e4a5494c82930c1e27aa94cc201017e06f403e927f24f20fbc20589db252f026c0bd8e86a52b4a4c1009287146a17d417d83e31fb14a4e93c89e6a5233fc42208fe8a51f0c2c34c834293d701f414989eb0b3e17d4946d14f2519491e1d883d9248e0a4a946d0191c460974793528b84021012944c2611df54a1e1cf92858f321032452c3db114948be91792851e0209747e3528584d60994775522f9b72377c12f8d869d0f16e43b5876521d207a4120922f1d0d4a0e1c58404a503442c012831906d949fe16f927d8ed2102a89fc07d042244fa59dc07d014922be4578b3aa4f3080493c527b807a09fa93cc39b080949de1bf81330d960d5293ad27505760ad477d52759cb60abc71a52739e4e40641568e9481cb03945dd8629171d49c65c78a3b159548be1088287245e0f2a929c88b02e20f6c385925290bf1c2442f4ae98be62ba2937c14b0a6149b636486f09d0f169c14948ab82ee06ca07fce871156427c24790ce81f703fc07d81e8a4d713942a152698a521472933c4b3099928ee2fa82fb203127ae51c89eb1476281c31282fb07b23f6a0dcc1b922ee05e4149521584021c8c1f192051772189490a52658012004c052526387e205ec0f4526182f60f3292fc0612441497632a80cb0961496e1508c50a4b33bb472782a11ec548f609c923ca4af01f492ac60f0521494e40983bca4831954920525185b2077c1b8524f80c2056a926c1c50779492e3848736a49313cc28e52478c1e3f6a922d1a305bd490e20e841b0ab5490606582dea47f05ec0db523d8d9e0d4a8f6c4af22ea45ba420d1ed108148de1c9840d0ece1da491b523b8fa2067a452c1710e1622940cf5239808a177c8b4485f82e615323d1c7a310bd48de11682df03be0dba8b7c0cb22dd482e1f8920aa46b076407152338f86208c20152318a5a17a421c522f81f20092747ce8f1fc5066e083819aa45b10040cf87cf104d48ae11b8321004948a634786e2a44f1e6c8ad5225813645228fbc17123ed488e0bb8179004947de1ed91f6a44304cc0ad521f8402457a8eac3d123a920fe428883ea43b17dc03187b6a43705ec8bc52198ece1dbc3a852178f120f7c8ea52158c6e3f6a909ce591ca211dc72a521185063d8a907c47b1fd5483636c878089371144321849aa4171c641e592098d1e1e02903c1fb240b1e6c20552038ed20b7a900d201091a11fc7f052019fce11ec7fc51ff82e20f4c0cf51fd87c21e2420051fb8ee20f328fcc17123ef1c2c1de51f58c1e0a3a423c595108d47ce3c491f188021cdc4418820a3ab07d417e809523a947be08e8113004947b64268522a3d70b6416f864f052547a63f28832a3cf07f48ed91e583be05aa8f1c70d08a2153a8f0d10b06dd477e38f8560874f07fc1d3840ca3bb1b3c09c8522a3b707f406f51d9827e0db28ebc2f1015e475620091c701a90c9638c817f064a0f3a3eac7cb0fa9229639b87d18fa222928e9c13f06dd47460be855ea39f17b421c51cd82e615bc384854e8f8f07dc09081b48eb7071c15083bc8cdb1f1c42c46678cda1d6c33351cb83de47263c78400a38f1ed441351c5817e0b728e1c0bf2301470643c866aa37f01fc0525199890a394243fc82910fd42d622884292169462e31c91b2a303192c16e516f8caa0b723dbc0d70f6e19aa8b0d1610e6d45b612c8efaa2d707ec20651698f521f628b3c1cb10cd1ede3db887ea2bb1924258514590e2166a89cc4fd1d4d44d632582daa263371c2e48dbca253220c39d51198426462a88ac5cd225d441e01d91289c970fd48b749ff8562392a458c5cf224d22be1bf9114915b0bdc8cc48ab890245b2454c48f22d5229e3889138913f0ae48c0489d93be27fa177c30705dd225e1f3915c911f10448b44889806e459a43dc58d228921760e9911890b708148984857806e44d2201c3e70805117e20a845e905707d4883435587d60d52115c20704550b3e1f682ce88b7105422d435787d60d5a1a8c3eb06a10d3e1f5834e85a30fb41684217840a085a18ac20b06290c46105831087ff0f9c1ff43fd87ce0ff21fdc3e707f5109e208842689c3105c270454f8b1a153a24dc59109351f4e41587d2905320ac414481b9056206a3e3c82b0f8d1ede41587b6839721740e547cf90ba1f3a41ec85d1079207642e88568f6b21743da4007903a001a3f2c81d0fc9201640e88048f53216c3d4484990b6212203bc87b00ed21e643d88788ffb21ec3fe47f590f61fd23f6c87b0fd92136447884c9107227c44e4851913e214240ac89f10291fc644f87f090c722a443147ab91521eaa409c8a91025201e454880690e321c4441481190e2204241bc889106d1f7644b87dc8f3f225c3cf4843912e210a3b1c8af0ec521a6455876290cf22c43b14865915a1d8a431c8a70ec5166e432859a90c3218c2cd485f90c2166a3eec85f0b351f6e434859a8fb3219c2cd41cb8fb6072a3ebc7d903951f4e3ee81ca8f5f1f5c0e547ab8fa6072a03bc7af00ed001e3d580068f531ea400347a58f4a001a3d0c7a1000d1e7e3cf800687770fa41dd43bd87d20ef22a8c58d0aa115362c6854c8a43163c29045238b1e148a24ec5910939117620a845c89c7105c27151138b26444a6bec3f11af910261f78408a32708448c9517d87e245f28a8c5ed22a1452e20d914aa29b)) (q (ReplayFast.packedGroup 6 0x1dec1f7832f065227bc6168c911906321401b8bc9223e1c0c64a86ed23052f2633f85090f7a221435186ed192927be4f78ccf053232824f7cbc9187233c401b85090cfe03ac6528c3917d607840e983f307ea0b1c0b58be502aa31d494689ee97931a641f8876d0ef60fbc14c8c31195a00dc284867f01d61c0c65886ed23061a8c8d4810e978f0a6465440f581ea17342e38bbf9a2e114e9498ca919ca0a6464540f580e603d42e48453116335449498cff0cfb32e414c8c9a88a7170c1988c6681eb316c1988d1a80e701cc2e885cb182e4b3468b4073a52a2fac22980f5258a00e44588c1b181603ac27f8073184e0cb46098249042e1f8c3de810d02aa2f22039d2c501ea114c4588c0b252a306c27f80eb177e00e41f883f307de19fc5e3821700e61f8c3f087bd10e2043408786a30d4a07ac33e4bc797d6091c60848b1a52a2fac4588d3719ae2f1c1238cb0978f13fc0758bc70072085c5ff807299af4a5469b84ff01d600e45f58d4d065a3374124821717ff1f8c3de810d02aa2ffa5fcc01b001a02825e6c0130141242e006801b013d22c66188c73052e30b243dc01b014919f61bf83850cfa0f6c58c467d8d324a5418583f107e60fbc1bf838516322c840b8851d0ac6067c3e488130776242c33e86a48a9f3054270c2ab182101ce10b867f0a0203ac20b8beb040e0f943ef87e30fc2210c3de887109c2138c88f810d0d461a9436481350e1215bc0b981eb0f0a1bd43e28893008a20740e5879f00e6153a42dc5010cfe449a07ac453258216bc07a8c1719ca0e24408c29f191503d61958beb007203d444387e510f6085a07ad2c10b4216bc33d8333252a03d460d8c27182a13f435288b10e4618e4611466d852e32921c4c3f107ea4ada07ac03b00720cac960867b01ea0ccc94a8bcd042e216c3f088110cda2fe427a8cd709fa140c6788d35036204bc0a7838907f232b266bcbf909ea00e45e682170fc2204401d8d3b19fe13dc6a181b1025e053c1c483f919712fe63518d4c8cdb0cac960867b0616344433686a2979b2fac43dc24904962f7a42dc32b258219ec1998215252a2fac11083f107e60fbc69b8d4d19ba33dc13d84fd0d4a277c42d812507aa2aba42dc3f307de277c0928abc8cdb0cac94a830b1a2213f466b4453a52a2fac12692c50072114c19992c10cf60cac42d87e110e211345fc8c07257213f43514453a58a114c2268bcc88a74b1401c841117d6177c1269295040e216c3ef87e30fc21ef44188871259e1424890844d17f2210c075867f223e04343ee84e109c61a8c35281eb026a114c384856d10f61bb4336815aa59f4b3c2268bc8a59f4b3c639844d17ad4b3e5f5824d042a1134603832d17d608841fa83ef04ee2f7c5f28bdb07f20b1c54752c5982e31cc96252cda58a4b2e1f883f50c1e4ada964c2e705fa2bf2952c0eb0219344667183331979340e2d7829498e314542a24bf18dca1a8a5f5cc711a222fc49528beb1a054a8600480a69a470fc41f983f5051e4a841464d119a224a94691844117fd4b1e2d3863097e34a9421f844d17e14b16645829f19c94b0e2ce85a70c694b061f883f301ea0c9a95fc1b1025d4af62e987490d894aee2d38638a573301c3768bde97d7111c5f552b780fa0a5295ac00901414ace30c808905294ac6016885aa55f1ef408752ad943a4aa69548b2ea557169c23452a986ee0dfc5b152a78b9e085a4bec97d06f225fa952c3f307ea4a8e2f6805504854a862d3801304854a7e3069140a53b047c2a2529b893e19e294cc55322814a5e28a8588a52b0fc41f98c7d82021a541934c7587e20fd41f78a03050627c2639c3f107ea49c2638cc7318ea31f4949829918e14a4e1f883f523e931f663a82b318f94a361bc8377021a46a4351528587660c52938c07d0519491e34280ef09c1485643887e0a4131a04351515d899645728e3c807103d450e108820f05b544563cd83a6a2071e5c3394e878d26482235ec09303da067a356c6ad0d7a3a4a5a9c60f0c612a163b387770ce528ee0ff840493d702ec05e802482df471c201408d811a05bc0cf490b82e21c2c1dd43a984020ea494248af85be47ac3b49102901f0f8c14191f8804f080405f802724fa0b72404c1350d921482382c80b102d009e0139227243e0392013c2010e0a009c913927915be487c0de8201250e489c01380bf00fa49fc11092790502022c1f78bb9177628cc945838b166e49dc40487f1101e102c31b88af07c64a5c54148af857e0b0412f9088901f01f4140808b05262d4c94683d9057e097c16040278402009c382c39d0809009e457928b0716080405f81bd00fa49fc93c928707de009c57082fb081648549238a85252e2d52013c201017e06f403e927f24f227ac457878725160e2c91382210116487c1f7840b1476242c4878aa524ee203c40487cf107a20544419143096a18dc9499295048216742ed914f25323a1c013809b24e229142bb83e30e6e125c39d8f0d21121c1438385c30fba445294cc16d02f6061c5228add03d60f8c2b7819ea52b1dac004805124c60292949c28105262ac42d3870b07b209041de816d21d128ee913921f0c6e28ea946c59f0c1e4a32457c201080a27ac1009287017e49fc1109279243e0e2c2058bbd15c61e0c2fa88ae93d7487c51b820125064a4c1009287244e) (ReplayFast.packedGroup 6 0x31568c88344973730a428e4b89a2ca042a581cb891736345462d8cb30b2a1df40f3859718061104692843b086a31ec16f8013160649541638c96973731542cb85951735315662a8d2f0b2a164c2288bb298b71df43b5867298ab3454629c5930b2e45346138c21091e352a5c4cc550b2a165c5cd8b890972314a62bc50909fe353c61a8d3898ab16545da4c53899a34ca627d1c1104903de07b84f290db21c44364c3d8e92160261cc5950b2630b260ecc1d184130d63459188986306cc2c14c2d81ee13b2614c41d22a5309e2c98597184718342324c1d889a2f2a60dc71f030e0f3260ac7890e1247c2609d20124251a0e341870b06290eae0ff83ab0819303e107820d04ed302e02a91ce97ff1e4c8964bc9872a0dba5e3d159062921264248802977f13642b18bbe9787064c88f4bc18e2615625dfc5590a9211fc5c04b518a922e025a3c60f0c692be6306846895e30a442d3823e94cb18642354a598e021e02503c5450cfa1e5c3c048b182d2058c0f448118b0205f42c447d78b0216243d0c17d0ac1033e06784ce8cfb151436a853c8cdb1e442a2463b84ca4ac222dc06f0c02116a2e5c4471e35153e1d185448a2318ec3d044e180b6043222dc48108b5115e42582258f7e04320c8c6bf0e9906360438089079903b6370926e8167167c2ce849f086e004c234407780e201cc03b80ed0686153c27085d1007213d40598c39044a03a43ef87e310861ef4418810f084e13d4286851519e2115c67940b38072174405987e30f7a1f7c3f284e1031a1b043ff841109ea0fd41f780e9021e065c28a850d1a6a1a1418a831307660f6c1e98c9303222c02270c5d1007230d465f80b30fc61ef427081970a21144e18a885707b61a92288c515198d138627a810f01d6143466244578ada089a1f2c86311161bd2076c07700e201cc60b8c3d006a33941f280b30b9603b468b43e599ca330461e80e9006a13d43f187bd021e065c686851506850e260f7922c862322343e6422781de1a14271407780e201dc1138c14861f1bfc2a24227844e31cc6424227844e0a8c67d4227a59619b4642422597d6085c1238ca480ef01c403b84e083232fac10383f107ea089c11287db0f3e17f4034829480ef01c4039807703210b366398c8a832303b415c8d1681db4b2c4084077867a0d0c03b829f18e6320203bc07701da063614f8c73185903b614f850509fe03b207ac3a10a8903b615c8c731932324464985d30d161d2437f86c481672fac10b8247053e02ca03bc5d100722fac076829f00ee085c12380b398e631fa03bc0e908222fac10383e507e60fd41f787df0fc61ef4418810f084e06440c680f507a62c8457c834b061e089c11287dd0f3e17f422b80b3071201dc5e187d681eb0fc45a740ed97d60fc41fa8c73185a0ecc57882c71861039e414889480e301cc62d8c0f01ea314c2888c291162315419c8c6f0cfa1a042e6803b18ae1dd41f8876d076601c407380ed01de318428986a511021ffc18882cd036204ac3a78b50859b315c1d98c551782143c5f583f107ea0fbc5788b3f025e297416382cd03de053c1d28a068a270fc41f7873118c606c42898a5d07c22cfa038c3b30d020c543ff888100e119f601d84f509fa140c6308c6301ee059c95f40718d4a1c8c3988c63036201c2288cc5718aa314c0e981db020a03a401b834314b206240db8b47029e0e9408487b90ffe19f4532851118e631846278685250919f63a4867c94cb299433ec67d18d52d1e37f8c70956b0c5440287da94cb00dc07492cb0ba6313c36283b30cf61a2c18a8c61100613fc9574a5998ae29642828a6518c5281e5f583f107ca0fbc1a582230396209c55a83a114062c645034ab587e20fbc5568ab516331e342014a6598e6313c1d982a700e21d246354a5998ae0fc41f78c73189e0ecc03886c114ba0f7459f407187e20fbc0388a6507be2962038c3f107de0f741f18b468093081c0388049000d03d660780f518d6315c33ecc73054e313a07acc532596313c5f5834907e20fcc1f78c5718a20ecc1fc8b1880e74a54039867d18b6303c63080f518de0ccc1968c2918aa315c27f8c73189e2efc6288beb07e20fd41f782c707f22bbc57c8a4f07b61b045804bbf98ae31cc62781d303b606dc62a8beb07ea0fbc62882c707f2145457c40f580e619f460780f5116331cc627485b9062448207ac073252a19f4630867f01ea303c62d84fd11624b0461483f107e60c9c00680e7003600dc5e4885b18d64a7c2a384e310961efc5df485b80e64a5433e8c6101ea303c62d88b1258230a41f883f3064e0034073801b178e216c62b4bc998c213f433f8bc70d4a1dd40ed8c5f0ac2181c5e48723006e1eec400810f09c606242b7858718c52f262088beb040e166c2ef8c66978f00dc27e88850f7a2efe08789ef83120292458cc570b5e0e24627829918a119f633e88b106620cbc07a929513de305c6728c73178e322a4f7c9ef181630e46398c2d053230c24f7c76d0c3a1dd43a689ef177e03ac33f8509006e074c0ed8c150366216c440888510861ef4271911f0a8e065c2c38c1c977f31cc5df8c85056631fa5dfc2a7053a32924f7cc1b19e231cc6568299192119f61988c2719fe31cc33e48b1866222c45df89ef184633ec6398c99053232d24f7c0f525261a6494a83f10eda))) (q (q (ReplayFast.packedGroup 6 0x1b948c6851d0cfe1734213882f10e220cc3df8593223e1a940c48a20800b353c024867f000a1734213882f10e200040a78c49031e1b9435280b5021634fa0c7cd4f009219fc00285cd084e20bc438869d016a31243918d3f0b26145c2c040b58a921cb45138d2e809300146a785cd084e20bc438882d0ffe20cc0008bc50b2a162c2c98d39083a454c66680490a1a3122024c6810f7e1734208885701d21a9435181eb02e61a0c18a83130ade15341ed813310a62164405881b0fa649dc02491f8800b353c2e68427105e21c441987bf105a1ffc2088001178a16542c980051a7210748a98ccd04161a0441a8d3f0a1a312442b80e90d4607ac0c783130b2a162c2c9859717662e7409c8809016a21343d748359a9e20bc43888330f7e173441a87230a1616542c9841d22a6333461c85851892062442b48359a9e16542c9841d22a6333422ec6810d49042e28b918c800b00146a74033870e1f12002c5cd084e19fc41788710002053c2ca8a168003316c69780330c02345423c810b1a7e281469c854909ee000441b8d4f0cfe138c002800308ba20d44474837940a34e40858d3f18b634bc2a48d1509ee00cc0008227199a22241998c48800311e43008845100220dc417845d0002223a444cd15021634fc5028d3909ee316c697803308f200dc0758888940b042c69f803318b634bc68a84790b2a164c20e9153199a143462480370a0a03a4444c225111d14362878c388217143441987bf1a2a22246248037021613d464548eb8b2a165c21d843518f6010c10380069113145c085450d821613d40198d1518b634bc23c888f006e145c62444578a1213f450f8c48821700cc62d8d2f1a2a11e430e8b030ee61dac2c985810b06062422b8c21036231243a6803718ae30d44478b811a7220cc26f87bf0215115e01982bd19f102de0b387031ad900ce68a80b7006613d462d8d2f0a1a146428a8d39189234fc075803708ee152444484270b32115c2714889806602dc2868d390a32312401b80eb09ea089205bc033016e34fc28b88888f4f1e9c41748899a96353c62480b71a7e345401985950b2e300c50684410e463494219810d8b3a4aea05bcd150ac600cc62d8d2f016e11dc0928d151a9e13d42ca85931892147401b9121083a454c4198ccd0f7e03a408640338b2a164c0198d39083a454c61c84ed231230d46668c49002a16a433d8d4f22aa34940888d3f0a0e316c6978b030b2e345423b842916f904462c98c910b02160c68a87230312173435291a910ad00ce0198c210b2623ac6a7867f111234fc2c085831a2a1c8c0c481b10b9a13f4624803718ce0442444c8eb1a9e316c697854909f22222475cd4b140a23ac69f4a058b2630f2475cc5b1a5e152444484f71a29222662d8d2f0b262e0423b8d148067352c62d8d2f0b2622245028d3f08fe34540198c351a72152427b8b80806700cc2868d388067281428c8d3f18b634bc2a480b7011607743e384f51a2a00cc0378415160616542c985971892065407588eb14ee042c3dc84290f3e34940218434940b1d2428a8a308a371d242c9851b0b0122266a788891a7e28145f88c60992f11ec2134c61987234e433f8c5b1a5e02dc2c98d1508f600cc2e684fd084e20bc43886a50e46047c2c24bf18a2e281664b8c4918c22fc45024c97811630c60ea81dd0b2630c2648c5091a29322e28592a51a71318662d8d2f08f634525f8c19319f1222644480331a2922266a780b711122fc469c812518712fc605b812518b634bc6a78d150a061dcc5df488998923454283819518b634bc23f8889224233344198c290f7e34e4075810a844b08944194b8986761d32518c5930b0128b62c98597011218642364a27984e352a510c7230b0d287e61c8d38940b13d428b850b0a2a312468a8d391a9e00dc89080eb171102de2c98a05016e1c8c2c381890b0213d42ca85170a1614546248d151a72353c01b85cd01d619fc08587bd110a285e5f88542816f28846a580b7142e288450287730ed6287c50cc5150e99285e5108a0516061dcc3b585930b02289c50c8a1709b634e48c4868b0e99289e6a580b79a2a314c23c8d2e816b02d405b879e944b223437a4a21944a28142c98a2114621d246a785171a2a30e451384fd1a7128866138d2f144a281428b8b030b2e30e451084db1a7128962c98597184e34bc5168a31144a114450f4a2d9892309c6978a050b26165c3a48d4f145a34542848a271443285c2288a20945b353c5028a0d89ea142c68a8d39006e1734075867f18d528165168d3f0b2628346308a0503aa077419c81b6945b322c6248d4f1a7e164c5068c61025630e467c8d390e6213e45164c8b9a7e164c5068c6103aa077408281b6985316542c98c2898eb16542c98597086610d42d3801308d931be2ca8542941b1dcc3b58a0d0e9d31ae0868c67a3521a92517c12b036d28163b58a05145e1dcc3a74c6386da0dbc18d8a37846a16ea517cd3f145e28dc2b58a1a945f164c5174a059a7e164c5028a0d18c3276c517856f146d28362ca86c11419281666f8d3f0ee6078c3b5859503aa07743bc8cf9081a06dc095833306da0f2c5028a0d8d6e14fa502c59318c2283450283d51461318651b8a0f13fa159c1bc8a290d7628d262fc6c10ee61dac3a74c5b8b26165c8a68679184e308464b82a91a95) (ReplayFast.packedGroup 6 0x48bc12d82691b2130ee2a9846a987347ac1464c338af630ca61bc6cb06a530d603e807905b930ce272855c985f006c00680dd035e027a2aec17d0ab930ae3bb87710d2e2a72610c053086911b6308846c983f179421b4c1d809e07a25bfd0eb138e12fc5bf4c0d981a273c26189c6981b13242628b8e980708cc1b74bfd84ce2fde136928897e307e405e81e897ab2ff45ea8bf7088e2fc25eacbfd17aa37ec2218e0097fb300c5fb8bfd17e1300e5ea8df697fb2fdc227909097e32fc48524bf78896113422090bc97e3113c222909497ab2f5470b843f1c112f56224843d1c1d2f1622684411ea92efe19a81b697672fac125824717b52e762cb80c103d12e5e10784190bda451a5becb13015e27425a8c619011215f42354b4b8cee09e43238242960719342dd4ab58c4a1e1c3344a7780fa0a4a1d5c799075528b61e581d706d1289e0fb91e70136026409d816a944307bc8ff4a1f86f20ddc51a4a17806a1152189c68106251a7634e8c188f5f00d488e82168b171ebc2c5843a941b175c8a7494d887610fc63b486f887e162a3d7c43f087516160d9874d0b0910ee21d844d0b2a165c3d7486d89fe325a430d215042d20d62ef85dd1069214e2ca8543108b1aec29e48358876113441a47a38b2a165c219443b8b2a165c5f9843b17a9000e1028ab50fba000c897474b8b5e168431c468380fa0a4233dc4f708ee2d4222bc457000117ee00080b708ad143643685fa831f06c42c985170b0502de05b818f0362164c28685828a37079c0ea80e28a1b145c05b42278e9a161a0c7c00501ef307460c40b78ee61dac05b875101ee02dc0c7833b044e354c6a287331a01089e113872d0e6233f2113cd410e5e33d20c7c0f7016e1df43b5867300021de419d83350e06063c65d851b1945063e0ea876b081a2eec32e8d5319c21bb417f8b7a81ef02dc00280010ee61dac2ca85930b2e30341138c4b188e16fc07b8c4d0e961cb48a68c43082a180423e894d129e2e342a48c4522a630dc340886110de143207bc0b7000a30346238c4b0b2e164c8a68c4308fa1dcc3b581d503ba0cdc0db8c3b0ea210343998b6507ba29d205bc00503aa077405b8c0d007a06dc61d80a500fa30bc14c8c32816f1dcc3b580b70cf60cec3a780f700021dac3bc8c2719da34c439883350e0633543768b9681ef1dac3bc83350e061dcc3a7867b016e175400086390b5e183c07b86831a02063c64e46838b262e44376884519a215243988b8c8cf702dc00087730ed607743bc8cf506760cbc19a874f1a8a0f2c3818cdb0dda2d2c1ec8b96816f175400087730ed6214c20a80b7183e19ec341919106760cbc19a82450e9e35146648cdb0c6e18e42e086810dda19642fe87a30bf502de19d87730ed61d3c42984770baa18e430780b6940b04ac0514853984e00043b9876b0ef234b4676833b066a1d3c698870319aa1cc428dc6ed1779063e14c8cba816f07743b983cd00021dac3bc8c8f1a1e339c19d832f066a3474381874f1986334c39883b30dda2d6a002c005184e02dc0028001145a063c1548c8e831f10fc2268c7517e502de000800518ea349c21f8d18800b214c1568005031e214c05b82bb196d02de28b851b016d23ae2668d0890a700140c788530d32145c05b4889899a34a2443c0ef0629214e429818f000a221c444851b197522260c782b11a020cec62c488798da0cec6a94853856a0af465348459a7a1bb466c48378c1e0a4a315c44d08922fda286c62b0cba30ca002c001000a115e61f844d179d089e2ca85970bbe1774615843b188100160858227000a000428687d30216089c002800108ae1a8e2268bf488af089c0858005091a152422b4005800216546838d1d000a1b9437686a319a520d62ca85970bbe17743d7cc7708763412002cd1d0a1a342c27c854900021dac3bc87af0e060014400cd050b17111c5f740058a1a342c03785950b2e10ec21a8c770086081c5f78029000a0cac6614005882a0014077858a8f5f16542c98ba9024a150a07bc5950b2603da351c1670a85042e0008d0f089a2ff205bc76b0ef202dc0854683840a082c632832f199119ee2ca85970bbe177463c843b1a41089e00082270cf61a0c19d8c65056e33d2341c6830ee61a8c3d788009037164c2b48b8a900330d43e9c44d17f51ebe27b8bbe8d4711fc61a85931a1615245c5469d855a32aa341cc351a5634b4683848d09ee2e0a33dcc43188e30d4622854908fe115e2c98b8a844f14640c7cc3b056230ca002c549044d0006002818f000216540a786bb0a8504462c98597229902d6377888d10c900162ca85931a9e001468a8c530b9a34bc23b847b1a7e308405a84570b0616040c481b10e46312401b84551a7210748a99189199a19ec08844558cfe319c88f40b59a2a00146298d2f08ee34fc6a785cd0002053c2ca84f50a1634e433f8a170d06312468a800518a634bc23b8d3f1806142c69c80eb1a9e19fc01784f508222204443884309c6115422080b48d0734540028c531a5e11dc28b8d3e800b001468a458b90021e920c7c001029e042e2ca853c800b353c00284f508ad0016002803700723124634810b066a337a085c001029e1dac2ca877906e601263818542800b353c2e68427105e21c4024867f000a1a8a05ac8eb1a4900160008d4f0092001408284d9029e)) (q (ReplayFast.packedGroup 6 0x6760e2819c9a7b0aac15782ad1ce534ee3938769235a028a69cc59d1a6a167c2ce86571a6f10dc06382d89a6b348402a8d338caa307a698c51f0a8534be2a285430a1614c2696c31519e133d667a82ff06020ba44d24d2b843609fa508c387142134a602882409a37346c6ef82531b31346e13582511e8132ee65d8f269a23344468d4cff80fe0282456ccff06020ba417d89948e4f1c9c45682ff0602265a678ccf105fe0ba417d8a8e9a4f01541c682429a4b061c1e74cf199e22b0c1728a969a43015411f4d159b02094c6c84cdf80a2337a568c6250c4e2b422e5cd150b960a7477384471dc5346e774829b1c6d2a9e0618aa69a2b364c14e8d829a230ad414e8e2c99b31e340f98cd89a1f3c8c14e8ee49a1b07cc5e44d019c26389421f8e0499ff33fc4ce82e3135533fe17382f9152d33f6029852d087133ee0a2854299f32dc41728b1099eb4b244df82e5135533c617b82e315f933b621b8bd48e4f1c9c456899c992f02fc32a8c9699cb13445ea4ce18d9604cc8b34cdf86be090266ec4a519b7015421b45cb9e4e172c6c94cd9a4ee471c1ff4cd78ed21ddc35c870297930ffc512ca2510452a9e03e82d8945b10a429149df83be037a32ec447089a425a236c2010819087622890ce831b063432e821d05663c2c14e82b3056a1da4203859f0ee21ddc2eb874d0e0640ec7388f8914ee01f414882d51e8e093c23689df0436335c1bc8aa7062e28b24efc21b158511b613e846c90b708b45e4421d843a175c1598f0a843b0acc10e472b8d961bd210ec21d1e151c9e17e82f9158511b617f83010c4a0bec4d0915b158d0c5632a84cc843b167c19a82b505660a74738908b20da3b047c48a7706520ec4810846d0d0203a483d831508f20872374c17b079519760c6859f2112336442d865d0dd20a6464c8ee900fa0a4416a827c8dd306348448cd910b6197478183f91e521da420387710e9a168c2cf829919323ba403e8a7718da0a4476d865505ae093c4ef8ac28cbb086c83083f90eee1da438190e11a8e352420387710e9a167c31e82b105323a547d5807d18da0a447af8655049e2aec5638ac515861cac39386e915721d8c25c865c99b3175c7934cc98f16329a42dc18d10b6086c7934cb7894a1332653c6cb1947198c37a8877911a21da64bc1f9192313340714ab3817e0b6242dc7710ed21d340c690890b46167c14c885b19323ca4774807d14ee31b41488edb0caa0b5c4ef8c9119460bdc5594c91a35a364c1288c9695672b0c1288d9293bf0a647748c9900fa1dfc3b8877d0ed20bfc18082fb192246b40bd8ab90cf2265c5638abb07963c7c04d81f90e6211440f48f25157e05142b0857b09dd216e14c82b10b3e2acc74a8fab05f632dc53b465d90f2198a10ec85b100506362cf8ca7043a1974159829d13be175c64c8eff1dbe01f4134829105aa09dc0c649df843a329c14e82b30cba167c3b887690eee1d3438189df19323c3c77f8edf00fa1bb4134829115ca32ce16a827693bf086c3bb87690e060a74159865d080e277c1348ac315ca0de41c286ed154e27a47c6813f18da0dba4efc29d056619747bd8c6d1e76094c656421d843a175c65d421d8ed2329c20387770e0608747868f031e520a6413483f90dda3ba45628b7704ee0b5466c421d8436336c14c87710ed21d34203821d194609a46648c6d1f0108763bb87690e061dc43a684070b461dfc3be82ff06020ba417d8cb31922265c5478ac502f649840fc80bf07960a1c0f4821d062e04ec4ef904b089a378266dc7770ed21c0c203908d207a1bb4134821b19ad336617f82e915fd335e57282ff1589333616a86569993094c1348f42994f167c6538cc905660a7466b8c99199a3b7a66bc21b194d335605f8cd183f2038a664cca70b3e33242eb8f0d19320a647748ccd80fa0a4416a82789993329c10d85d8998f01f40504cc5839a076406f4cc1879a49840c180a4994f329c660865d031a094c159829d1daa31b476f418d8b3e2b3464c82b3053a3c1476f8479090a29dc783818d1e1133066538cbb9e2e11346c9418d8ee212840c68468996b07e40d94ca7994e0acc653865d0ee21da42eb874d053a32b4129826b1b3631b46d24cad959a18a45734ca78ee21da42eb874d0b3e32b4158829915660bec129826b0652329c65a8e3f14ee3cba65ac29918da36ca559c769156632d465bc329194d32d63b88769192205ec63d4ab399662b9c1ec8ab299670bfc64891ad158e0f645564cada0de11346f94ca78ee21da41e581cd02f6102c65182f716f20f8c5364ca395ce0f7c5614c9d8d0203a418a4c9999320acc1588e36993338c415a8f0c98db167c2ce8c6c992f2b9c1f18a4699230bfc1808c8b081608044d083e31309322e56383e3148131ee19483ca98f307e406f4c7781d20c4a236c771031a0f241e58291030e19542364c6d85aa08fc009829088ab140422a4c69842648aa436c03710d9319693a927298c307c492f4c5b83ea475a62cc035042d2ffe1f88bfe978700c45e1449b8172126a62bc17523c5314e3cd840c9807051c601481b8ae6206a5e4c13f179131360f791fc9153104445440b7820a02da625c0c122b931263ca91aa988f164c884494d929a31ea622cfa3058e3d5a621c2ab052e3e22620c2ab052e3e1a61ec43f1bbd285e2808a1684b7) (ReplayFast.packedGroup 6 0x1dc41e583cd04260c7c148801f153909d61218274a19f090c13e50bfa30a42e60a0853aa12b1824319509182f60c5c1e5508d841e084c1b5507b8c261a0a827c7710ed2413a0cec19d02ad41863b887690e9921464288868a09f1d3481ec6090c692c0e3288b02a0770c7c1e54fa78f0a1a6c3784fa58022007c0524fa189d2157209cc13914593e6e0bd917c90bb0e3442e4521911a148434c926c992319546484f93866e1d3242ec22d10b93e363b8877709ce1ac434b4f878be6391a1cbc22d072e35427c0c4e90d2d3dee1d0827c9eb308b41c6827c9eaf00ec0974c9183fa32427aac22d072e09f242ec31b06d51b3e3b4877707461b3a1c9c393246e08b442e4f4f83520292792c31b06d91b3e35587028a431b3c09c87710eee2134405852086470c8c1e54f199e32110478a475989ce151237bc211041e2aca290c521247a136418586968de71bdc3ac86f29e47268431a425b84b6099c9174d0f9e46343a4d0cf251a562682703ce07217211348474f2582ba3c946fd4ee99dd23c0a7a4c7690eee1ae41d287029a570e84695473587aa1c2c34d87349e872a4c33a4f3b819a07a2792c9a115331da48d5499f933e0be417189ac933f2a64173899e907f0204148449b98ae20fc24d4f23855e3c8a24ec0b9027212726fbc78507be07cc6fb8f269e473e9414b8f22969703845a58f251e53002400981f9014937ee3258f12934326846fd815d0c92192c78986750baa167466d4f2787be0e1444b4f2581c602f45a54f1b93e60b945074dfb9e36335c78d815d0cde086c6fd85449e4311447d049e193c20bdc17189f093c3277417289e0893b10a4367849c9e3f142c2b04f1b82ba192c4d08f129e2f3c5c17b82e315fd3c5e54c82e515893c4e78982f705c62bea789ca9505ca2b024d0c9a1244e0572272c54309ca1512788cbc51e9d091e12f82471b393c3e82d904f087e410a786c0eb0f5d3c1e66e82789daf1ddc66e824300a214c2129c2531dad139627280ec9daf3c841238f5699c305c4670425384be094c76b4eff84d6094412e8ed899b72f5466d82789c031e1434d8e008fa3025c1f181070fa1344687f8d10934326840ae864b1dfe3c0e4de82e5135125fe4bd82e512fd3bfe4d0815d0c960bf4774c2e715f5335e1d18cd69a730e3454849a193422a6e3b48eda952719242674a3d899e19d23e8c6290aee06843e8873a9343057432589a1134b28f454982f705c62692549ca3d132a0b944cb4a3d85f20bf41738a8e9343057432592071a7228f44d082e312f6261c4d680650bf2269c05180971add26860ae864b240e028c549819113412a4e90386490c9618bc3378a9a95230c5c8924a3d82ba481c324864b05ce0be44ee8a93147a018425f809101462a42737cfa3089a3e4a6b5c14b06e12a462678d6a9343268417c82e3134e261c73789ae934326845488999130a39be31483e3012e39ca548c2e7152228f404a862907c639ca69cc6b91a712a6e4d0899b05ce2a4c5488a3d097602541f18e6e93432a6c17389a09dc73e9c1638f58939f273c56f49f593ea0b8c4f44edb8736101a73cc2fb05d22772553caa723d534e63b48777073e1c0a4e7c2f9139d325e180899a82bb325c3b48407192e0e6c0ae48af939e0b9c588415d9db622b432a8c9702ba17542ce84d521da2f546c78d391a6a10dc16b8009002622bc88882ad1ad63a342268e789db7057464b8e7ba43e18da420c76903891276420849c9cd32dc417e89ce9ccb15fc3a74e4786f21caa71fc41f0ae639ea71bcf9b087e3e4a70bc31722f9351e0eb83709a4f04cc61b4c979a8e349c32a8e170e4e167464b831501c22f5455380a5001210da716c30b186d385e6a3859d1a6a349c32a8d448a4710a4364852299471e2c6514ca78f16329a6a3c15d1a4e175413c822f0caa307c6a2c4cd17a9349e6788cf50b3a05742e9859f0cae175413f82791a8a349c25286371c2e090c02883a30ee21da43bb8d469c4b11342238f109b1f363c789844d1e41349e0ae85d504fe349c13c4d4581821dfc3b88769072a07f46a291da9c2f1dc43b48777072e0d7c6a3cd2f0e9d35161218d450c6d349e2ce8d269a8b00240098051014a2e740d4874e838b0e6c236418d8072109a0aec1c50b4a06340ae82af052e085413c82d51a89071670b85a502ba0e6c0e28cf89a8b16746d98fab088e351c7cf8cdd1f49071670b85a502ba0e6c0e2466181e205320e2c5a5031a057410a827905fe0ba42d2818d052e0abc0ae82150b3a088457d866105aa351466e81c499932dcc6648b229c330efc0f44e178b4a063410a827f02b9384e17f82e915f53826365837f0de938062b8873a9bf71b0c2ec4df7a25220826f0d0f71cd2398c23c8e649b2749ac2a24d5388f2223a693cd2717a935460a5836e9a9f356c72384471c91353601c82169a973eac7cb843f1f3d352670c90d9088e42fa6a3c44f1f5535166d982d51b3d198613c82d51f4a19847d54ca78be6329a6a1ce23215e11048614d419f5636cc2268f969a7f0e7c2364d3da1a63a5423d90ae9a77133407041bf90a220820aec1bf03460572636c1732476492a0e2cf9f088e3eaa0dfc18d052e0abc1558f8b18da3d241238adf05fe2b020d1c76922b506860d081bf034506463b88769032105760c68d3b1a7905660ae81c102b1)))) (q (q (q (ReplayFast.packedGroup 6 0x6763bb81fd22ba07f41d086470c96067413f827d0432090c009813d02d61f4405e91da8fa31dfc3be80db03d208760d280a4833b46c405e82431ef5041e0ce81070fa2087473c89f48fa30674083821d1012489c4f0421d843a041c0ce8f1a843b21044044107901206743b4821d020e456c67841a3861644f2083c21d020e0b940d18769101207145b846ad839a48d226ac31722fa075c1b6421d843a20240ce84d5043a041c17288090ed207145b94551a4ca090a26ad2271e2d08763b88769043a44bc10e85450ee21da426a866f09cf1b043a644d589aa0674789821d0a8a135408385510a86192417289a10d82203c0ce86ad0432083432387d11f4a029454e80131f1a0c6c194824309cd203e5b384b716bd1546404819d0ed215423e8c0e110111ab6322828f05220214875455184fe0e345a544e9803604ba273cc451dc61bb481b82991efd13666208f0905323b9226ac809243e087608382e509aa2dd426a8545043a041c172819d14d6136427489431e26202409581f9134206dc0eb8551041a2a74358851d09ce150a2a8c64713421ddc78382790a86083c3ac8a9c89b306744d0810705c60b9410e854509aa29ac89383530c8a19242bd863908ca1544556828309b1154608382e509aa20242a289a1043a29ac0ce912709d2250c322863906a607e43bf877d21f645c404d80db035202640f48551041a33ea2a8c647033a09fc13c850b0a860e3476b44e98c8a268489444d995762afc4078ab8843b07ac0c486450c92041c17289a10ee21ab431c854516ea25044a18b5f0f0a15dc54e80970c5222945a0821d09d2061c2b08679079908765af8b670b0e2dbc232821c820f068c0ce8b111012489c0ce8b1309b206744d0810715f615441e887d1224e2bca3e8c7d1112d1546582838503e61e344d083ff104e207c40e881314a6246c48e8a9d0b6e16d43248b070ed2447457986af1d36154458747d1a23a2932083c9a103d62bec3c6838507ba0ffc41387cf020e246c48e8a9d0c8a19243b88b05012e1f44510911d15e51f4658285630ada2c3c27491130fa1041e1c2878d160a041c584489791b2236c54e44d9833a2c4c0ce8b15134213640ce878515f607cc1ef8f271042220c44b8771160a294c48d891d0c522a747d08b0f0ad6492a44bc3df033a2c1458486291c0113660ce81eb13422bec48d8b15123a1e347938a9d1046209c426881d112e2c245828629012e15dc4528df715e61a6418f84d8912f0e1444b4809833a1da4404897f12f60b9c1718edb12f125ee0ce880912f625fc17c8a9b13b925fe4bf82e705fa27c2457c9a905fa2bea404c19d101222bc17e8ee8915f06744048f0290bf004c21b485d90ba26b417e8afe90bb0b9c17289c0901306743b484d51db6267a26ac6ad243e135417382e30ed23b6c4cd46ad89aa067435692271011203e3148f209013192417382e307da26843b4863d0eee274c46088bf139a266c3c28a9d0b2246b41cd90ff131a10344dc81cf101e1c2c792881513661b2c43446ad89aa0b8c0d1819d0ed222bc0e28ade89ab06743b484d5243e101c1cd86ac8fa311a42ac44d58ed2456c26a44d9953a30ac7c684d909d2202442f8b0c89ab068c0ce876909aa1f449038a528fa346b452a44d589aa268431e81eb1622192487f89a9162a2c1c5768af30f0a1c2c2c880b107d63382356c9a905f22a5226ac7690716101a1a9c613051d068e0ce8e130346196467a8a9b11590676325835314660d4c26a82ff141d041e1ee81070ae606721a9c85d0dee0d4c3e8864b134225bc356485d8fa213543258e688a43004c06391ea86a71f4426a864b13422ee44b7896b17762dc43c28e9307be0bdc1c281f315be0ffc411888d1302202c3c2864b0eee217459b86cb02660d4c290830b1f1a2ed24c0cbab1f4e1b2c7ac8b368fa3260437b87d105fe135432589a112861ab62a286ad209d226e325903c90cb268481e47d185fe13544d087d113021bdc32590950c9e19543b8894316ce2dd474986250a8a2d7c25c8fa116de114423284cd21911f4617f82fb09aa26844c086f70fa219543b8877716e629ac4a18ac116ce2dd43c583e31d26164431286b110ba2c8c1bf813310ca1c2c3848b4123122dba432c6cb07d61dc431e877710c6219444d880b0e6e30dc2b7830b1f022dba3e8c2ff09aa1f424e7c37f194d1f465b98a6b16ea2da43c5869b0fa22d7a4c0c30105fe26f426ac02709aa192c51984d50602260226ac64b09aa2ee4013830113a2135626a80270c961da476d89ce89ab009c64b830105f6192c32a899b136643b426a837f0be60e6c82d4c9785f60e4c64b47598eb214c2592c37f070a2c928d4c64b06291ba618f86e89f4315ec7d0518989d20c7c34b494587361032482c905128a0bdc48a490585f60bfc48251838422083c109925099bb179466e515d827e0e548ec816b065e09fa8acc123014945563a48638a2a704540b548518b22315c3868850833b07ac0ce83fea23b19143b8831f2239225e08381f307c215d444b819d9046209c3e187cf0339154622881750e1a44f42a884d9061630aa897c5451ccb1b04732512da29e03820a3c36d06d6051c11f51298c7219d2893c17b21d5447e892853ea23b43ac1e4911183060a42884c1df01c543fe3b490eb21ef073420550eb8c8a) (ReplayFast.packedGroup 6 0x34b432589a120f6005c8a785ca9a5b384c65b80171a5532de65b8d330006487c6964d33996e487c001877f17aa17946a581f91a6536b63608dac9a6733c49328d32996f376c65b8d2a9c271dfc0ae86470c9219bc5ea8d4b1e52307a0aed03d02ba384c2668dda9c2740f40ae8e13094a34aa709c15d1bb538061c7813f1eb537de2858df69bf73dbc7ec829f1df537de1d78de381da150a6edcddb1b833704802844d1fc5376e6ed8449089e36f26edcdc508963fa2217c42f0a8536b635b85449a9727d435680e3173a26a2695cd2b1b8a36fc21f8dbc9a574a44223844d1fbd34362a2853b028214c200bc6490832307c00b81918ee21da43a681910d5e2a7267cd0431bb6113482d4b958bf217dc5ca496d92da369c6d884491b5925b6737844f12d930ae6158df11bca11246f54c2b9856113c2269066985741b4225908097130aa47264695865a1d32080c69502012c463b887691711267e6f98897a11211348374841985629aa001c8971622192c4208002915f3ef47df84411b71225e67c88af19f221061d0884103fa1ddc13e899f22ba26c444b8cc5161933661e98938999333646644cfb9df63dbc151901899f32c440014ce188e612147f04cdb9de20a8c7b344e7a00e3dac1518ef48007000c3b8876909ce1512142c2851fc63fbc21f900499b3438c7b8829f1df9335e7b182a91fb527c615290e51ee1276e4ed89f099933d8c7ed82a31dd9329e1c28a1a8ea31dc43b48750992f0a0c7224c4f8f1e313c8e54c2b87ae2d025e4c20d043200925dad0b902d52a367878449088640fa073c78d01ce100a50fc3d7167927f61ee83d114c12776007801d014921de2f9866a8eb3287c546838513f91afe10d86348ccb1e3c20145bd86f20e144fc43519cb61bb472f419d8d960d42001c19d2352000a0e2c78f0cd1067630480030c9618d432a86530436336a001c003033a07142de8b110a8916f63b887691cc90a162de82848c7b44e475545bd888611247ef42859fd210f47f841c580062c44317866f0c922f244fa80e1041a08640528013183e1d62001c609000634ac31a4003800618243b887690c6a335c35f8aff0e9d000e3048635043609fc00186090c6a057466b84b50ed2071430e82450c7a0e3414289dc80071824001863503f2195c26ac0c101c5000e304800319ae18d2001c003020e1da40e286090c3a18f43bb8665071a135414788768007182431a821b0b7a041c3b481c50c3a000c13f42d185060b42001cbb513b6091431e8373071a1e34201882510f220843f88823111a202c00185f3192d2f2613c827f01c20e34932897896231da43bb83a318c52aee2208e8093bb2dcc1b9838d13b925b62258f948ffb0d543fe82d090ef2dcc5b88afb16be2d0426185f305063e8a332cb73141e2c8c1bf8b7116461e2c2f9872b10ee1992142c61d176a30ac4ed84b50c12187431e86350b7a2ed43c6840310462084412880b111a1fc443c866900071e345c78b37150628cc588896d012e1b2c1ee82bf19b2349c14282c315761bc414185df0d02000a5dac63d0eee2f245da4a5f87ba0f4452f4c978f1e1992648c7690eee318e35b8702988b21fc8e44c41871a42346314a37871a42340a58d511e4a28da615c38506f227f2601cd7d222245f244bc16b112e45625dac9db176a0dcc54684d51ea647245dc4bc9904a21e45dc8b910f1e2f225dac3fb08061e3c5da4bc9898619a25dac3dd1511276e0f981ef13b52d5e5ab83d507c2297a5abcb5707a62a1a2a6c70902e615bc2a64a8d943e2ce2531ca8d07aa0f845314a8d951a0f4c5ad4b6f8c2212842324b4b8a520532073c0e70de52c5628b8544961f0d6413f4b058d5e0d0a406c78d16091ff63fe880c90a31594428499f827e267a586c77f0efa2a6c8da8242960f15ec2a24101820213c24e0cde3088241324dac13f153526c608f918493071b2c1bc8abe92fb260c4be838506fe26c24c1c9c113060ddc4da4057885e015a443c681110d2c163c28b7495ff15fc2a243ff8f1a0ffa579ca6b16820f6c5ba434f82660d3a55fc78d17912aee3c68d0c953701444bc4a9996e2336459b4a9598064a02529cb9d099929362f2843293bf073c4ef46578b3a195a510cb7914da0f6c5a147598eb2150a4fac1cf22111d663bb85310eb2107454e49f1941e07ac53549e18d3642b24eecb710be6332232bc59f0cad27362bb856f1715267e09e8163133d25e63bf87710efa1da44bc44698c2211a24d6c0c10999267e42090ce912f1dfc3be83a780f601e40f44107820e0e9c44b899f0c962a6439349a9809e10da4cfc3a7020e225c3b491ab1349225e1d38897133e192c17b82ff15bd267e1d3889707ee3c4a4c0c07b1e9d225e1d3889705f6041c0fe927d158125ee3098290912f25ec0838769112e2dc24bdc3a7020e1da46fd8897873a11b23e8c08503d10e9e3e88769020e0e9c44b897b05fe39a24bdc769020e0e9c44b897b060226f24bdc769020e0e9c3e88b708b97172c14b82af1a9525e68c38242912f041c3e888af112e0bfc08387d10ed20e9c67c4897912e041c3e88769074e22bc57d48d98276454c01248af817e324244bc769020e0e9c3e882e9058a33e2420c5e704f9203e091811f01491f463b48107074e192c0ce87d1115d202608f83a1231d1f4632582e51dd1)) (q (ReplayFast.packedGroup 6 0x3fbe08080ec82b305640f992329fbf3f7c243848f21b13f7e857848921493efe306846a8cc319840f44f018b66169431c4b4d87be0f445a64e298b92170c2e690e094230e0c5084a3994720e045bb4d878b62168c3184d1784223c02654c6d706d9305e3b883ca8a232a74339422b8a2208aa229c223163d0b362298d1719520ad414e82cd182d1276321849c8413361c71481971c9d01b6104806d0f3d32de226800090c3173c4308cb69f4303ac280867f09c53e4e3cd86729f1f34840658f24914b15dc31488a4830b2a7433b4181830a06027c6c7970f261b12450c379114222347d34f81830e1c7c1e545b78b4a16dc3624f7f8ca210b42584c018836174c600418183020092254c1d9095215827bdc7130ac13dc63b787650e051c6e0c391de8e2f1c5c38d85ba9ecf19248864087810e11aa010c00f004204ba274c00b09d13d7e3c9874c9a2714942858553187616bc2754c018c1a16ea22fd12308bd2fb65f6844b089230025f6cd13089e2fb27a7c07900fe44327a0c795080d3cc61f986d70f0100ce0f8805f006529960448a649e53132c05f91171e4b01547924f278daa1c0a78cd0e7048538967c78f95088e369a6c6cd8d1c4a3c62792c5ed086d36366c88d8b087e3632344c64b222e1a2416d47c583e2017c3e2468d8d221a343c04f218db21e0434885308d13030c14946878d121a1c3c0471da2821c7430c83cc9e370f7c2004f17822e049c8d14f1383ea0bf41e884008ec321dc3b086f49e1f1b4c36885ba951f100c0e488230f862a3a784c799073e45aa783c797234a1b44354870281af07d406b4f038732474a06bc16f01ad216e36b885a952f1e642364a8f83e2493a4cec7930ced0bc62e688570d02319a0bcc179152e26741788ac2938310cc52689978bd21e024cac9c120a905e60bc830905e626520bcca8f05ea265a08ecc0b05be19545264113823a044c1fa91a303d205e48f74f01841e0b82778c04f086921de3c588769dd305bc06a4217827e05aa084d069210611346f64035806a085c88d81089d5b16a44d4415d82ba3f9c80b85091d593b962828fe49dc716749634edb9fce11346e14ed995ae17cc56a4ed7a01a3fa427f8eae944b28942014ed39fce402c27f8eac9da318542324ebb8c1618ca75bc39d22d512f6182863f097a19aa74dc57f0ea53a263b887650ce5162e2c580009d071e5c33b4a3f87aa28fa6c3c19503323a925abca41158e0f6c5564a8b87aa2a2a579cb5715e535fe2fb8666951b3fa472d847b1ff510f67878a8d209210f48294a178b9e285a5fbc61317ed35463ca8eda872f1b5c1cb4d2786fe349a374c7190dd134d63708d509a4317b46904d33899248725b1ceb71a6a34cc5b14d3586ea0e0c5974d3386fa2c7a688c5e71a6933362528c1e99231d241a24b9f87020e0c5154b6f9d06094e1298485091211cc73b4a1d9afe2dbc50e8b6296df0e0c1c38a0a943b0e0450e4751890611c47f0469584de1fac411425384a611d424390a084a739fc2378e88802f094c00b44b7a1de12dc5c742a19e1639c41508f88896f43bc25b8b9e8c7b15b45d2431596ba0f7453842a39a6618f48ca424d8baa029a0aec15d1d66140c753415d8a0e14147f640179dea40141268f3680070a8c00b815d19220d4c3a88d810c92191c001877f0efa041c6c38cc513be0c540fe81e9135234aa18acc910eee151469785430af234d46a88b6f113a3f1c6dc831519990d4e33780e08547057432580171b0e19bc34a83531a220a8c74d4eb5870628d2737ce6f06ea0e0c59c4de18bce08f2696cb2306f6283a123c2471a5933366f08aca94a7038466289df14a507160e2866498cb0c5c6be4bf78bce3332588cdb91f8e0c5612c8f3082bb057418a86951b023ad45888003002e1ddc648810713be3d6c1b6889d1cc90c5618a8c6519220c540838bf698cb0c54648801702ba31940018dfd95be17cc570431582ba361c6fe831506a537f60ae8dfd002e34441514dfd8ee21da40ae8dfd0d6e1d326fecd8702ba005c0838dc72032111c6fe8ff2953f35bc12b8d5893c7278c55c8377153d3ade5678ab906f22a7a6cfceb71c46095c6cf4eb784da09547af4eb58ee21da4198874c854743f415191009d37397477e82a11ee11a563b887691f250d4e3b887690c260d4c34a8c0294bf371c1328efc9083297c4204e8195820f745224e79838a4722731cd61089a398a737cb7306fa2c8a734cac1154a0de45704e659f8e3ef42268db88caf195c81e415b80ca056a6b3cd67087e35ba70ec44d088243125d8c5f90bee2ec26fec4a51a75071643f81c49b0f005c0704d818402102268ac13b1eb5091e77f82471a29092e12583ae9aff278c56783851571098e75a8ebb09fa3ada130c34504970d641a14249849609246c88d8104ae361a124c26104c609246ce42619afe377a125c24b04da09541308ed88497092c76982591e01092e132824b1e8135fe1268d989af735ec28484ff20b935ee82685012089012e025820700ea45a26bccdfd1af235ec27e8d7e9bfb37f428484ff1c3937f670285011bf934b67098dc51a5a3612709ce1322da3b42709c26504963ce25fbd22f17ee352e6e282631b0934ce8ca85010a123f9243dc00d10f534b6132824d1b2d32de33f86a48b97371c6c282a31b41005e7098003196e) (ReplayFast.packedGroup 6 0x4e4378837906d3443c49541399c160f9c449888b109e204c431852302720eec321813112560c2c48e822d06d102d670583e7232a17cc05a425392ea273c4b387090b1a382c3c283e71296094c4b791950c46218c43985f30986198a129c25312861e6c75b4253939e094c4b340b1816223c43148967139f15ec89e46298162273c4b788f12392094e4a5841b04a642e44aa8451129625d42d185b1083618e431483df20f912ee25a83930975094e46080af129625d42d1801f0b62004420d86390142094c90b51c9a40e250a8a9d227118138363cd916a9c17106420e86c90d9647224e7c971232a25d44678419083a252c2618623139e150c703c0ed1255229620c841d1c1a152470540ff8832106c70340b192ea03fc4a540af816202bc8a940ff92e21e1446781eb0312107420d857701fe161c38d8939012e229207fc5a30b6218e47d280fe9213170422a48fd8832107448480ed11f9475e38a874ea39f2474179896e99b3336447851c7899a135c1f6c0c109650f9e1f383ed006624728dac71b127119ae3c782f30cd5465631f864122a725548ae891c923f0c2417a80331286247c4644ff18e36160a7bdc41918962304049894a923f0eac48f438985fa02441c44e1983ba1e026a6c5d11a990dae36b836a94770dd448c496582f60f1a4abc03311f525461d58942925f000c8e2492387f210344a14907862e0dac1b4876f1fe1239e19d81ba91af1dbc3a648c5926603b44b247d5803e16c43e2c29124351ede20d841d1ef51e0e36087528727106420d915280bf46544ba40338066009c4a1403392861f54019805f240e23c202fc05f072623c2206c799080d0e4e4608f09029e0d1c00c85ab083210748b991ad23820dcc1cd87670482386429887c480bf017c8e788ce80bf28ec46240338faa250c46091c700661e548da838b12461032019c419083a017c076839307161edc4b7915d0f06235c4738951120e3c24019895691af1e0c497917311ad24be0f8892e8f071e0c3c3916b11f124be18380b10c7e34ca491c1fb11e11ede1c587fa80bf07c48ae88df124624cc0fd8f09125e1e148b9839b11fa017c3db920512591ede05884c10c7e0c1c2fa87b6a38f250c3ea91c711be232c8e7c39d22e5471e3ea88f1238e250a1b0c361048146d68de88de8fab250c3ea91b4a39716444aa51b5a36a1e6c2d185b1231546d646080910312007c008809d0b4616c4319896f0602397431291b4a35706242c347d58312250c460801f002202743ea80911aa231244b788cf12220c0402f8d5c8fab1fec6a887950816192c1fa81d103aa46ac88b878106c216e20cdc1ed12aa24e4467895d0b2202c41f4817123961f540cd51cb883210740998135239324ac0768962a38f07ec94151c192e21e2c4b747c5922225c44b788cf12c617d43e251bb873645ca8dac627129d10260fd8408806717d401951ab803e16c43b8871505260b725e0c41b083a2f028d4c5a30b6218e225dc4bb12a943de3ca90f722f94656478856f12cd46262678e82a2db04ac28e5169862e0cfa8aec6550832106c06584b2a2b7075c0e781b6a2b3106420d8649096503fe20d80ff1295454e32484aaa27b05f492151398ae215944b4512f85fa0b9445b5129883234aa3aac0cb0ea943c687891aca24f07dc08f81b6a2470c5c654511d8b3a16a4288511b82ee045c0db5113952247b2888c1f724c544267c782dca203183c5488292a1ff15d453950fd959a0bfc55c4a3b873a28ea60fd241183e0b7a87dc7470e821e0252cc5d316b10f160f48a8b078a296465450ef862e0dc2875c5250a391ad63c887030d6a14f2873c6090c161e0279dc3a71e752bf657e840a9c33073c0ef927e93270f744c94b599d2616ec30782dc95170d8c70c4a618c12183c8e24a2194422a2c53083e116b12a2e1e98a8a88d34904234867905b51ace34584f088c7031423146a98d521acc2dd50e583a20b72871d2410cf13f7e148828d0c2e0f2a235c46b07953a367ef8e951fbe3a347ef84851cf943263cb818496cf0b7c88b89a1212926fe30790c8935712ec5b342ef85de26fc4d54afd83a20b7a4dfc2ed05d626fa4d5c9ab06062bf24cec675020e267431c4867986a02921dac867076a072a870c7670eee19da864c837051e020416f446388c64432862c0bf05bd42e606086490996443264cc60f14ed27fe09f8d2893e345c44ff89f0913f227c1558c98913f227c77e82b71cb935ae3708d6aa14b07fc10b5087866e0cc4892506b8bae029a235c6150aae11aa233c49f1e49020e04184a308cd4176004800b255610da82dc2c704554156843850920d53c0e36b8f02838b0ddc17981c4a08705c41ed819e98db15bc636431386ee4882114c7ff040e1a0407487dd0f3e08a4189503b8b2a483281bc7932375403674383268c6316843185005812e0e22511c5d504fd070e7b08faf07663eea06cc1f9036d034e06981c301b11d863c58823104a223443c8760897328cc50d84b914452f465f58bd104a231427f8c1d7079521ae23c886a81ab0b9c05780d48ff71e6c20347f98e3240ea382c201250d0ef604b86290585071e1ec870b05061fe40e381c9077a1c141aa47d1851a02043e847f987b20a0c38582cf0ff61fe440588151d7349341aa44eb8aaa13aa6bdceb909fe412a131cd7b04c5))) (q (q (ReplayFast.packedGroup 6 0xde47de8fc108f235ea183c25302da107420d871b03fe25c402f82a30b0646f47cd894306560de47e58fc309fa3ef2129c16d083a106c38d805f0b0105b60ff85a30b6205b431a837c82db107420d871b02e904e60b885a30b6205b409c8635083a106c38d81ff12e2017c129830705ea13e426d837d12d2249c2c18715212104e620e841b0e3607fc02f85b50b461b1409c871505ea136c493909111da160c2b9837c85eb106c20e8fe51fee11e4807416d883a106c38d817112e21e2c20c82f50e2a24ac0769091062e258447490f702da250a1bec41b06d340544358ff8860f106c7ff901d08f23fb217ac17103fe25c402f85b50b46106420e86c51b0e2314129c69b0c4640720b8c25302e109d63b7874e84a70bfc17483010066250c90f88b682eb15944b3417183fe017c2da85a3083610743628d8702e61c6c89c85810c4e10740b84173809624e20b6c1730ada0f74802404b809607fa049c41b23524352025c94b02da16d42d1805f01261b141d889710046006400f85b1081e16ac20c841b083a1a6c2b88253064e09d401982950486012c4b8816d129615c412982751286017c04985810b1205d43b291ac84eb382c3c28735114224aa025d0d121ba42b4860902d1f523d7434280ef084610942f186070095094e20c841d01da017c29d419b8ac644f489c416d812625d2057c0af0aee15cc4af40af929e15d44a44093815e1074623801f0022029404980af198a1eda049c0af083a311c478894b015e2f042b187b703b20ec402f825302da47048ac809282db02bc3db81cd02da457c4a140939182024c0cd425392e209d43c6825284eb31244a1816d87a602bc5e085630f6e05b426141ff80be25720f6c41b083a427c86584ff1d9504e62d185b10c6902be4b381ed00be10644ae894b0aca07fc13a84b5015e312c4aa845118ae126c20f813910aa247416685830a76151441d80bf03f2124c423808b198902be4a58275096a25c43c688c1015e475213ac9710f1a017c4ae85650762007c2d8839312aa315c13a88590c8620a448e82931e26470c46041ff929625742b28033128624740ff839312aa126c25d915283ff00cc48e801f076216c414a894b0aca004420d84b50936255485c88c1083e028404a8c9683db07b44a5896f03fe25548ae91c107d225c44b3858d0e1a382c48e919511821d8c17a84c710f221da0f6c94b03da25540ffd1c103fe259c13ac3e912e2017c705885112b907fe31f896e83db017c20c841d03fe1ddc6864175883610742b088110ab105c686d90ab09fa437a09cc41b0aca114420f909e80bf017c4b840ff8006431206ac0030ce502e6267843c816b018445c405f81aa017c20c841d12c603b429a892b119e05c405a841900be000c0ff8d44816b02d40f99227128502d620d90b912aa0dfc099813912ce16341f380b5100e49dc1109197123a02e43d5817302ea23c43ea8938816b207c05a893903da03fc47841eda44e250c1e983fe816b02d4478922712860f741ff40b58afe02d20b8c535119e106420e80ed12560dfc099813912ce23040f881710f8231820b8c8c1015e16341f388070f5605c461b817506163e6c49c40d580be04e420c841b04ea259c460836906fa03541c9894b216a255206ac05f04ea23041b4837d0272259c00f85b1060e158c2bf88f11296133c04b817303da45748ac891d0522076406a87b10f961af41eb917912710df61be827509ad0df602f896f232a470413a88c106d20f9c09c89670d92163c20c841b083a17cc85e90c721ae10a42a589551132041c255436986d213244b743698976252a183c05f1a62107436081250a3909d602f81391a62259c0a7872309ea106420d841d0d82049400181ff12aa252c2148451216e42ec763908f09ba137c01b842118d5094e624894283ff106420d83ec82e323c41f388c102e602bc3d541398af22f0207fc57f083a1b048b640b58f26007c008871502f61d3c28c81bb01b20282058c0190b5607f410b827480bf094c47880b10a6a258c4ba8125016a0f8c02f40b591e225c43c28911016a25bc07f88c103fa46542fc8e0b08322f5425a910f12560df46518623129503fe8ca81ed015e0c1c69940b5922217e4478801f002210645ea84b5016a23040318e0f085225547bd809f1add02d620d81fd2172443c4aa892b0b7212748cb891c80bf02c4129897100be02c44b88253016a0e844788125003216ac07f80331286429486740ff83de260c1b4405f816a23c40e881fd03fe23044a1805f12de465418484c9189d017e4a188c1016a23c44ba8785083610748ac895501fe24e438d805f12ce05cc1c440ff9182250c1d0853512c6163c7058785024a1074385817102721bbc34c851d0ac60e2205ac8f112ea1e1429a8963024a17cc4b7911512860eec4aa8629127202d407f81710ac6148a314d11512860e84478801f0022106c20e871b00be259c0b98389118202948f340b592ea1e14478893907b644544a183bb239625541d081710e16106421480b50dda40ca291d115128607f4261c389118103fe478893902e225d438583db0f0a049420c841d0a3a14d434c89630b1e10a405a81cd248603fc02f8967114a113484943bb883245746258f7b0726247446084b518b5094e4b88253016102d605a896f222a250c1d089391c16) (ReplayFast.packedGroup 6 0x83c79943078f1a035a17dc78905ee0ff217ac73b0eae1ce2177d0e315650bae0088d1482af1b2c09987c3101622340ab8d270de2041494742c18a4a302a129c3cb078e085630b868283ff1be437e878083db19bc338868682f31b4c2f7417382e61d447fc846f1fcd05ce7fa900308ee3f8a0b8c209233504e61778178816315842ad87130b11012e91383ae806739547f0848f1ff9006600c8de5088e41b200cc441087e37c2008c011016244a2008c0190022106445783a30095006600c804b05fe07fc01940b180320ba417d82ff12ad00ce00c82e906020bfc01988b68047111c81f401f8f2e46ca00cc01f009600641d18023002202c46ef4023804610fc00f4023803e012c00c83a300221064829844d1bb1007e011801f12de012c2d185b10f2e462a011c0110832012c00c83a3207e41242ee841d208a091437287230d6e413433f85c10a1a1a7a00fc01f0b620a4400c804b074600447be8fbd053240c200cc171004604e4488912912de00642d5824103da22e417b817283db012c3cb80190b5609048cb81ed12860bac48e41ed9a7e012a0b9c011009600cc4a188b704460e7c6cc4171922210640b88d2b00960c0c1cf894282e32444008841905f222ba09cc9110272008c0b883a5009505c600c85ab04821064008817104a222ba0b8c01108323cfc2208f3c827304e400c80230b56090420c8171232e05cc48880651192088c46541739e222f142238f4a82e3234403289148047012c1c88022827305c409c88c682e3019403088b48273018c45940238046012c36b8419083a03b412940b9987a3762058c0110832024e220844d20a5008e4b7802300963c0c058919f073204fc7ad915d0022106405c4023809614e41cc919d027e024c20c80110272448c199899512ba008c00884fd19b240c209cc04b073204c609f89b08163012c8ce83990dae07ec199804b0732467436b809310b607ec0088419066202c489788ae8047004420c841d20a241142208ddc802344a401183730096004401989430f3211b41d588b305ce2322008c0110046012c37281311182247c4b74131826245740088173009504c68978011802224440088131233e012c01181391e060bac51d4139918e0bac46441318046233c1fb801103fa02fc1fa804b003e16c42d58905232e470c32582210b7227fc14986d70b160f12008c171009607f41b9801104fa09fc87a919d065e085a008d15d12aa004417f896e802305c405f91db0116012c42d83731246168c00f85b100221e5c8cb91c3236609fc11082810526187431c80a5042a017c4d88f9b02620c2c09c87f3058104e6363884d10160d5c09c41718046233a049c9510095008e0b8802306e6024c4a18381122207b41b980230126250c025865908323d548e78d2a83db053c1b9804b083210740f680ed0dae094e29e86bb12de07ee3cb870283db053c1b9804b0b4616c4129894306ee24b40fd87970e061ddc33e910303da18e2129c02306e6024a0ffc3a9128507ee0a7804b0832107435d8e070a7907b602585330d6a1b5c49541759e4e14f202fc79118c5008e02f802302ea467c8d08247003e16c414a8901116a23ec030828305ce36820bac023029e457401983f706ee0e0446688fd116a10a4030841905fa36fa011c05f06e6008c01983771256012c00f822d013e077c8f540238096008c36b8373083234ac0ba912f0e061e644a1417580961bf48978407128505b63b8874e816b11347ce4023803e017c2d8829500320dcc2da80230b561064193824302da250c05a81ed117a22dc141817503f60d2479584411e5907ee20c8f7708823dd20f6c37300be05b44a180b5009600642d58243004616d41938011003e07ec784806111b602740f641fb86e6017c0b68943016a00642d58243004616d4193806100961e6400f85b1052a0dcc0ba916b003e004404e828311c607b60488d590692357a0bacda30692365205ac01f0b620a540088921016a22e448c817511be027414180911ab505d62d185b1081207ec4998c530c6624b414186251b6505ce325918880bf017c1bb892b06e6017c1c0891100960c5c1b5822d2246075c00f85b105220f1a0b8c05f02db0ddc495413980961b1c36a8a2d124902be4228702813f1b5c1b74093952e012a02fc37312861034025c94b03fe017c057809f03fe012c4b8805f0b6a168c20d841d02721b140b885810b121c6c49e869b012643348518aa909fe06c4766413983fe027c09c8171083610740b9909d21461404761816d1cee419420d82b11fc105ce20d841d02e643342848ec902da3a147fb82b120ed05ce20d84fd09fe3b340b68e8b1ffe0ac483f41718836107484f90cb09fa434209cc09f03fe106c09c81ed06763c7483c82ab1ff104e604f841b0e9204e4850906508360acc7f0416d83623e9209cc41f03fd027e0ff805f013e02be2b18175178202ba04fc04b083610748da813902e245740b681ff0096017c00f85b11272107c129809f0f8a160a04fc4191896007c008817311e2027c7bd8e3e84a707fc4b8805f0b6a168c362858113c225d20cdc6cb06f21bc20b9c17b224d05c64b3845112a905b602f8544827304e44b740af815e15c40cd88f8827305cc0b881ff12e2017c20d841d0e3604e40b68253060e1d2417a8583237a3e6c4a1832d0666)) (q (ReplayFast.packedGroup 6 0x2fd45e191650921159e19a9191069630c4085456383aa07740d98001005e03dc67381930696042c2c98c310b0e145428587231a3a242468542278696042c2c981d503ba06cc3b58773044d12462e1886c8907006c149402f890600dc0178bce890730fc0158bee88bb173c22e44718be617dc5244225a24200dc112418d9a9a17448f4818c86970d2c241856303aa07742388491036d11c62b181d503ba28bc23844838ac60774893834b89060d2c2b18c5e88e311c42c98b8b1726159c5c144918ac61dcc3b5812b0e9e1adc8c6448388e2164c5c98b8b0ade29ca23fc5af0b4218d2238c49108fe165c241847108ee23aa2b2c597099912466138490890711fc2cb8d070906222223fc47f0b2e164c2b284651a0e11fc2cb85930aca1194351800088770114023843a88ff11dc23f84710ac61df43b586730002165c60c8d09099e2fbc3318c5d016e077406c85950b2e499421a86588cc732ac5f78297191e495c7948659888e34122b2c5650c1a169c32c87a30cc6347a335c0091799198e2b2860d0cb2000421f8d068cb300042d384770b2a165c21988008b6719fc3408d0b1852330a2b2c76b0b3e16cc2d784fe8923164c2cb914d0aca34642488c188acb122c2468c248697164c1a58a7914e61594540434b8b26206c1a58b828c871ae435583e88c7f3a0c367841c8c7b0fbc3cd868c8c531734281848b0e5a1e9c447462398360c9a303c4911fd5179e21c8bd48bcb014c60e45e385fe39e22ddc4df036902260448619052116e60bd80d88b6f07dc59381b28b6b032401245b182fa15f489345ab813632d22d2d26501bd168e0fb81d7036615ee04c809b02750c262bd817d0611164601d821c8b1f1c4c3a6421d80f608722c6c7770ed21c0a2c5c5e5132d004600890c88ab300445ac454b80222962291c0110d511466008911c8a230044922450d80221c5a27fc0110a2106060088180830b00440c244eb8022489226fc011244513760088f0689b7004478744c980223c5a089c0110225131e00891e0832300440c844c380223102260c011146d12ee0088bc8893b004454a449b80222362249c011160511b60088a2688c700444f5445180224a0221ec01123dd10a6008913e884b00447494423802231a2210c011234910760088a9c8837004488c44198022392a207c01122ad10360089148881300448a343ff8022442a09dc011027505160088144804b004401243e9802216ea1f3c213041e0e3c4fb43c583b6386217dc3df05f50eee320866a87531a44275439997662f421c9c64d08c50e2600882c5002e468a1becb2515310dae3c68f86869715cc31e43339dfe384a0abc5e7161900763c68e46801f005c108801d06660a0c7b18017001e055c17291bd12810cce109821102ae35f449b409d81824432010ce41053e38ba00ec00f02ae46f404e801d0042240a04ec2130422055c6be801d00420f4447f4021841a083c123401d841a083c13c400f86660084109821102ae35f400b828311c2083400e800f06960f7414f82a5126a487c04e8e2e869727741b5433380420a6414b83a885c735ac2a14021842608440ab8d7d00420b8c199893485c7084c10881571afa005c00e800f05c6027445d834b05ce3902010c211041a00841eb8edf071227741be4389842200841eb8f6285c7487c0ab40218712055c00b82e311e61904174839307a2239462480211b020e6c1c588c311ea0dcc46a88dd044604cc36587fc8727005c17188f305d208447b142e3842608440ab8d7d002e489c17188e487130074007809d11de0f5c1b54333842608440ab8d7d002e0b8e17283991ec5055e00b82e30506055c1088f0107123e2a171c33305c6005c1068211126a0b947808cc8871308441068157002e0a0c76f82af0c3a3322199c333042608441e3817b13b90cce1b5815782ae0b8c109821107be0f8c1c9896511c9055e17182130422251c0ab83d107ba24ec4b288f682af005c171894705ca08440ab89170666088c4988389242224ea199c01705c6251c172833282af0b8c4a3820d181e0dcc1c683a10746055a1d4c017041a083c1088eed1dbe0b1c76a41579262234c4bb81f30f1a0ffc0ab8822869b2fb4677433d82fa15ec3e3430983ee04840db42e385c616942d98309244e18cc19e42e3869a16942d98309244e18cc00b820d0422244c1718cc88713084c107821107920f1c3b78d46869b49e4184433d802e083410882e919910c26184820d04260cfc19e80210a3216da184c39b06110d2e470809111750c264b98309042608441f183d9126e25944774309921a005c45f82ed12e60c244b5801d001e481c04e836a861316942d986590c4a18cc7ed40179236083c1088ab3002d00867848213041a0e7c1d5833d067e1aec0104017802e246c1c483bb09a5005e48d838912a6005c48683bb12d618fc2c88213041e084437b914305b222fc1d487770ed21dc405481d903a2460c1e78929126e0c244a2894086130fac109820f04220c243c781f51f663dac79b83b707720d2c1a691668777083c1089134802f246c1078211226a246c37b820d041e25ac00b83a9917e246c1c484c112a50e661e883dd11c10e4e4a383d912690e2606586551a2d0dae106821106d60df4718829b1dbd0df614b82ad1c850dae106821124b10d5e29584388667) (ReplayFast.packedGroup 6 0x8742f2402d855e0aac4cf802d0de21dcc084818e84bb174c8aa418fa482465c2674109801e1bc41fa82970c1e00b43b982ad0a960b4c155807d04ba0d8c83685c520e200648318f290bda33f416080a3031e04240c48ebd0a023c322a5c5d304be18e21b1c2970de20b4c15582ad0ee6097401683f5001e00642e88f290bda0d8c0f6854a8ba341d42268de686c700642e880a3198e062401d86b5089a422c760836320e91ad600c85d11aee37d46f383638a121ebc16080eb0211097e317879303da1cf435a402d852e183c37886f7017e1d8c156829719321bc437b80bf0c1e0aac1fa87730c6e037431a825d0e4616742e9825f045e165c1b1906d1bca41c475e802d088e418c605852520d21404430477999fa170a1b1c7230556097401c801906c6113484590751d8214244308c0b0a4a420a1b1c019007235dc6fa8de70a12218460585250211097e12f81d71a520d8c8be4773855630aa3b5c44d1cd51d8e79182de84bf01f437883f503c6019c05283bf00760d0a12ec25f04ba37c237bc2ab09ae30aa26cc4051e8207445b34297852e0aac378916f09b244d47928f85188610fc7c144d98de21bdc15582971f061bc48b784d109b21124621475794c218d237bca611e464712378c6f10dee1d5c1598cba8eaf1bc4384473b84f22b3239cc59d0b4e16a4008899c8e1714b421a46f78de21bdc92b873b0e160a64773844d1b051bde37887390dee0ac43a8cd57089a38ca37bc6f10ded1cee78282991dc11ce678582b11c691cd64dd82e5134d1bc615682af0556267c14b82ab24ae1bc2156c2ab05591c5e1c692a28e1b0434121435986b24a8a385cd89089a3c2a156c2ad1cd6358c2268e7086431a0c03e85a706420a32384cf0b0def3c142268d888de33e247c1844d1b491bbe321858c8dab042c12146c7874e028235ec7970e2a18bc26d80b70c8e137235ac10b07d10c8e00787711342107419189788d57078c0524321801e0094121817f0642094a354c7930ce51a8e26f80668d3f3bd472b82b71fa51a7607c814c8d37336c7f945cf8b9e3162273cd0f09cd0fe61fc8b288d2314342af418383061a360bf80248d0f0ddc1c28b2e8d0b096c93244759ca23f8c23a8fe08cc7086c31c46619d1e19666708ffd08de3faa0a1c1430205010e0fc80bf0086037a31ec1d123c90b4632082d0822b045409183888c7707f405f80668c570e3c4d845fb850e060c8fd82dc8bcb014402680668b870efc03345b39a224424690449d871a12722cbc0dd03b90006000863c8b2b00042f2458b8002162a0f6c00103d907fe00081fe8b27000479d45858002439a2b3c0012221159600090fa8ac70004545451b80021982271c0011161124600087d088b30004806445780023c82089c00102250e9e00083a688ab0004346443b80021a1a214c0011381103e0008f1886970004798425b80022fc2102c00117fd07a60008a0683cf000474341e38002498a0eec001085103ee00080fa83ab0004905418f8002441a088c001114d042e000918681ef000420740f1800244ea067c00101e102de000878080cf00040f4404986e62ff412d8d4a8087000404d8099027607dc1fa80bf03d2444426f822f154d00be3c986b700be1dbc36984dd0e99001600085e5086d0006033800106e60d2c08581e30ed616540ea8779000a00bc28b816b009100be2ca853d00020dcc1a5810b03c6164c4d88582800b00bc08280b7196e0012017c00106e603da000c043005e2f4c0f38000805f00bc65b80ce800b001460c402f805e1a72067c02f17960ab45ee402f805e019e0218bd317d20aac5ee402f83ba0004017844d1a1100be0218111000210ec41a859500ce02dc017845703ce08142e2863b089a1f7c3f187e5108614f420a834b021613d428a850b1a3a342c2d980eb09c61f6c22c87a8816f0d2c0c7810a80cf000421d80b70086165c0a78167005e079c132863b0fc61eb4067806683cf113462e411182222fd465b8d0683bb12d43be876b0b2e077433b90ec83bb12d428d40b797c200042268cd2808702dc021876b0ef21c0c63781dd00860d2c0858517142507761a5810b0b2a164c0f381dd0a79079e02181e30b2a07540b5853c83bb047c2c140b7808602dc07bc1d503c605ac429404381ee010c2ca853d075a35b2021c1dd01ee0004139894d048a17ec2488037106a11340f3877d05be0d2c085876b0b2a165c2858bfb01d621bc3158bf30aca10d463a86730086004c5fa925508aa2f62248c001089a2f72113c7f907d1077607b8001106a09cc4a685fb048a0cd43be877303ba164c2cb802f17de32ac21d832919860f2c07482271846341c22a89bf191d115620a820700ea416a113cce719560acc68c40f7844e03dc2fd8001066a1dcc3b58337005e3464673874d1a3a16fc397834b0216164c2c385810312142c22a8d0a844f03dc00085930b2e089c248914d089a301423c8bf4892300042fd80f7066e1dac3b9874d09220d2c085850b0ac603ac3e945638002170c2fd80370ed61dcc19b874d092213d421388330f7e0d2c08585932356043a248c34b1462042a113c0f7044e0cd419b834b02161dcc3b581d503ba164c2c24227866a03dc1a5810b0a2a089a07bc5fb00020cd41a5810b0b26165c611919101ee158c2b385150a1611345f48c0917f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x380c21f8e10860300b40218bd504e6086c9518c0b1e4a015489286e1098219347a78319097502761108beb005a09cc14c80430432086c0079257013a33fc1748cf5016a4a8c60585ed1e4a01543c591250c9207441b286710f6d0ba68dd8d510ff60ba204ec04324ae00b414c821b001e0c0404e84cb1e4a02d67128469016a36a2234c43f088236c204ec63f0e72041c4ce860d01390c06016827304422fac0218219001e219435f85a70c1a027406d80dd099a12cc14bd2a3181601543c5409d8f6e2f5404e89a8808700b410d800f0d9e0a5c0219241218a28f401680430ed6003c10d86cf218a1de416f82db0102490414b84d1060211a45b747798736101a3b5c00f04361b3c862821917f21442021c297008620d415ac779112e0ad43b58e70906b0a5c021880185660ac440047518ea23a52400ce951ae21d462268e7e808708bc0168273052e003c10d86cf043230d40219103100230d43a84801801e0b4c050867507ea037424d80a509d6150a021c02d001e086c3678c350432010c3a8d1c5014117462e88df1106a37aa2e8c5d120ea111484045d1906a2002021c02d001e086c3678c350432219c0508cd503f2010c2664297852e003c016821b0d9e0b7c16d81d9137e0864288831d0c1e1f1a14bc5d1005a1d441188297230245bc4d4801910770a641588d4e852f00b42e8823104e6003c10d860f0f820a5a41ac443089e379a3e0c7970c86115e26d8702852f003c016821b04620b4c2ac822f052e174422b86cf07ea183c4ce867122ea183c0078639081240ec60584b3099d1eae0b0816500cd115e13982310ea2003c10d86cf07ea02fc53080e113be476c2ac8f290ce218e422b802f0a851746007802d04361b3c10c85d10f81101620287ab21c91746007802d04e60abc40d91c522de3c94672401980321744831481b805a086c5a34801888e41ca3dbd10d0ec73c945ea47579cc6399a3a8c219001e1d5c61a87630ea202823b1cc35046208bc3b184bb238a2fe2203c405080e074490144d989b20ca41cf810705be0b6c57e81d90f6e26fa3fec00f017e0b7c4d08425014e002c8f58cc50ff10a7614e8f888fe7045c23147e5801e1eb416f9117055d1f8e4db83d913850bf62c285650c710b9e17e82e715de0f6458047df8dc615923edccc519690a2e145822685d30ba43ed82e7162e0f8c52a47db931e0f8c4ea47d59be60a746d247d39f060a7483747799be60ad46b145978ef21dbc02f43018b2e0bf41808b608fa301f4129828c8f9735f407986628f8f45f431c47c5a2fa04323e0c2df0a22076416d87ab137e0c748be42af8ca60aba378cda50536358a17fc6f105fe27f23dbc76507951ec62c691028f5f2d141ec8b7a8f5b003c0ec81d1099206ca3d5c5d516a5102e126800900160ca41cf838b020e0904771879521ee102c41b90e48473192c1108beb001e18b481b87930a960d040f383e90bd608e4102845886c317ac1b04191801e1e4c0c8867286474954307828f0026021431c83230c5a49541478013010a081470b85eb04850a5e2fd829709750d8e1b182fd05ce2c041f18a4e8ec71eac25d43638ec60d8a3d5c837052f05fc14b47a78ce208845f5800f0486169c086810b0a961c3c1a0478199ea19c4337873504422fac00782430b4e17ac086854b0e06159442e91270f0225fc4be838506fe0b9c57547a39b5636bc23b8da686cb08845f581e706ca16141f447358e6a0bf41738af685d30c04174898707c626ba3ccc5870b12143478f478b8dc2052c1d384508f0340c481a847720711df60168709037a1df415a8e711cd639b46b1826b08f243f23becdf3211241bc739907d04d611ec87e46f18de20ba43be46f18de229b23becaef07ae293a3bcc6b70f221d32028c03d017e08845f5914f0b3a167c4d08c35238a0294149846b00a2078a3abc9a10d9d1c262ea87568de30f8c1eb8b7922f22d0a367c1070d9e109214bc289044f003c10d8226805b00b414b82b30e110a5e0168297197511ae12084df07fe019a021c3f5017e08bc0ee822d05aa01f400780a50086137c2758067036e302c34e84b308d645d214bc6f1052e49043a884cf0ef91d468cb87508abb07640e881b6852f1df4378802d0ef21e0414b916f099d0a5e14b877d014619c4378864b001e32640bd81d50aba08142f584208abb0a5c64c877d0ce21bc432580a302f6075400783f50c1e152c1698c35014200ec004810d068609841a283c104820e8c05b86e30aba06bc3c5455d8efa0a5c37883f50c9619c40518c35014200ec1698c99001e183c2a58343078202dc0bd81d5021a09840048241068a0e8c37184cf074214ac259929f1b2615723c5c52f03c51e067948d8c8ef31df426b82970de221943be802d07ea02fc53091c501ba042431a8c990b3a174c6c6877906851df60168d8f0efa362c2278f148efb11242258d9085f306bc0d4806685ef0ab417b82f906c51dce10291370b011ad635a83df07ba29fa3b1c3df13251d4605f8a610ec5042606e81088def02fc1fa809b02f63e6c0f184230bca051409d869c8d6b2db41f18a688b2f272417f89ba86c726241f189c2855f1ddc3b489a1020e182484a85230e050ab664583dd07be292a155c43b03ce0d0a14bc297056200b43a88e34852f00b4384418fa06e18e2084c03b0b2e) (ReplayFast.packedGroup 6 0x17545a343638dbe1b6c1f442f78a1a06042af42e9852616bc19342e78c2a02da15ac59f14ed0ace284850721550ac6321860b03fd0abe37180b6853b26fc16d42398c1e0fa210ec01b0299054e297854280a3021441b40438df61c0405b402d80a2054c0168043047208740a182b4847301440a9802d00860b9c40081438d06167c8a740518286054c15a802d008601449208143229e16744d082df13520062028c14302a60ad401680430472054c3258675001e00f461a8051014108e60a18153005a010c0078239043a006402a909b18161b8415a803d00fa0e2c2284239828600b4021800f0e4e30ac00c84670efa014606e80508287050c92082b302a600b4021880108d2453c2ce89a113520b7a0a1c2b302a600b4021800f100211a401e914f05d2015484d8c0b0b3e01f453b84231522009419a817f0582050a0a9c02d008609340059191047249540a9829905620a7211cc2af005a010c126800b001208e426c87fb240a0ca41c581d10482460441b90f7021908e6157864b07ea00b4021824d001600241da8239003230ac33882f724820b6c4df84370b161c5408642f78b66426c8808c0a84730ed4157864b07ea00b4021824d007e464400782b10eae08e43f282db0ffa445c4df860f05ee18f448386bd113908e61da82af005a010c126803f001a17548c8823906c617545308638876b0abc325802d0086093400580090baa003c19483b5003230ac338840505b6445c4df860f03b21f1a202c3f506c216cc7c785ed016e20dc38c8558876b00b402182af06520c8c3259191076a0b6c88b89bf03b21eb48be82f6876b00b402182af06520c8c126800923220d841da836385ee0d8c3d6860f23010ed6157864b07ea00b4021824d001646442ea8793040a02dc41b8b9710750d8e01682ff8baa18e2157c02d008609340059191055e49544568cf113be3314100921f07de037c5ce8ee31352006414c80b4855f00b4021800f06c60abc17f87090e4d0d8e0168043049a002c2ea919106520d8c393840b09b10d8e530829b064218ca191c64b049a002c8c885d514c218e4190d1c5198a45f441b42ff9e821012174c21d05cf0a641598d4085cb0dfc507411583a2077c08a816a8597193c21286e905250a6e0019094852f074c0f280e2851734d42a1409d8b0a18e202ec1f70365010e02e829b00ba010c165815324aa02141658297008600b492a860f00260a3c14582e5003233342f6827d0736027467a42e5805a010c92a860f051e0a2c3fc82cb052e086c00785d10bda09f41cd832919ea0f2c3b2818485970174021829905620a7492a8085052e010c1748cf5005a086c007860f051e1fe420e809c852f017414b829b90020ad214bc05d198a010c016829b00320b2c0a9c6f102a6113414b42cba4aa183c147828b0bda09f419487c48537017414c82b105360a766ad8e45089a392214dc05d198a010c016881b06a6027214bce6b05363e0a0a9ce7105363e2204ec21b064626fc307827d0c720ca48be407b8eda1dfc339405d80f6054c02e802d0432331c10e407b82a60174021802d0432027403d821d05fe0a3210ec7d50fa6225c226829c82a3127c8a5409d80ba027406d80dd003205440338cfd0a5a17b413e83a30742150a0a9c1530086087467a805d005a086400c8c2b0cde028c050801300f6054414b83a7246233f42f6810d04fa15945df4297805a08640a9805d0086087461580a100262fe40518cf50ce219bc10d800f039e06ac14b83a3005e09f43d3810d06ca32a214bc15300ba010c10e8c2b014607dc0d5802d0432028403d8013003233fc14b8543066e421c3c0827c852f06bc14b421da376028a0a9c05d005a086410d800f013a036c06e801902a2054c03383a7043a2604052880909be015413e833705930e8c14bc54321d615120a9ccfd0a5a169c61084cb0c6905461668be5089a33da04ecc2b00bb010c01682190436003c14b82e919ea01740c88363013a1ba427f8765198e498204ec2e70fc60b941e889a280bb00b410c8297014201e403d806900860ba439a80a319fe495c04e8299048a09f419a833706520e8c1d087cb10ba25fc1908c8d1e563e647ba8c891b4e3e5474f8f91040e177c02285c10dd61b9c074868100ba01840a88153082a08ac3d482e505960b243ec89b70c0a0ed2190c0b50312107c1908fad1ef236c475082f100c21c8c1ef87e2864311343d181af08610ba61cd82e8852f02741598299008600b410c829704fa0ca46a0807d051a1f4417fc17b01490a5e93c809d0532010c01682190436003c92b832101b6037413e80b5066a0cdc19483a307421f2c17f8671099610bc04c864d0c7e076c0d4829709bd1976633810e852f02d414b810d0c7210cc29585848c7f02d431f82cd00cd19360a28c208c7f10c464a80670c7e3082218c44d0862150a217c0b5014a499403d8435086218fc22682cd085d18fe64a842e88632f5c217c52d00cd0bfe14c9257016a003c31b82ff0862137c21784cc88632bfc06c42ff814a01ec17f43218086495c14c896c860338dc7d14297801e1d3c20484310a8502761598043005a086410d8273013a0a5c1748cf50cea11a495184671816015466e86e109820c8433987650c350a5e04e802d04e60acc0218219001e0c041108beb01ba0a5c234cd430cba)) (q (ReplayFast.packedGroup 6 0x141069191049a17541a98009001600fc89681e513be132c338831502460c8c69587b7052614946d687410a3a1562191c02d021a22d218ac0050d56012c126803f232221643ed92270016175489684cb15f233140f2800906a608340168329066e0c8c92a83c715e634ac3db82930a4a1d0418a4433967e0f5c534400590b2012c002862f0c5a1e4c36c800f0d56214c33780dd01b610cc8e18a7710da1c5400486bc886700b492b8dfb030300b40c0829f078b3d942268da083033bbc2268d84800b1b64016800510a6193469540058db2012c007802d10aa212442984cb0ce219bc06e80db021a1d2c6958433000a10dc67e852b078a49940f185850302143439046d9805a34ac452804b01c219c41a988350042003c794885f24aa081438a80130db1229602580e109960084016810d1a563ca44528436887f10fc7e748c5878247d228dc4df0a35230e1e883dd070a275a45cc3d107ba296a219c04b0e7210e42199265217205f494f43c3878603f4193418180a61a1493281e31171021e0c0808691830d0c8d78326917f2b1c1bd8b2880231e5c87080110ba61c0a45ecabd06ee2a8245dc0cf025d22e60be9162916f211c39c48b5886e34aa024c049245d22960099254913315dc52246dd87d217be36e85ee8ac3157c2b0850b127d012e02586748d8b003c291874c8247083409144458b3a16a436244439a92110c861844f1c21110e22184451c4521be30b828e8e17185c05b40d59d6a283a025c70b01ba012c3cb84cb0d564a1c44c820d229e00f428c86430b3e3a2403d91b301aa0ca48828683079200b4695886f13020012385c83b0e160ca4447804b0f2e1aac6628e8923660f2c0a3470b9076083402586438f2e146454286730e06191432145bd8b2a1c2c03344299ee23c9c214436f8dc2052c1b783291ad50b8e059905d014d0a4e2198435051b16749504147851e0a342cf800b014d050e1f9814b0b864492025c4cb0d5600b444c814323860a4c06e92270096051c194838f0b7a0b8a0a3ca85229e16740168147065e443c2de828a8097050c35588990526453c2ce84cb0b3e441406a80dd007a01ec7448cc1114a012c0b18701130221be0168855110e21bc459cfeb203222c62268dc6915f3f646dd82591e65229601688a5113a34ac67e88a793621e02452c02d08d73d847e482a71f750a4e447814380f6226410686ab114a453c01e80dd01b601f40a1859d0b3e0a4c05291b3232e05ec874846a914b489c45289df150a2264265802d114e0ca42de8370914f277c01685bd06dd22964ef8cc500f63a2444c820d114a476c0fe863b010202f42488c7b02452296355802d113a012c450ce4d1f920af47dd48999132227a2e5c02d0b95227e0168cc8913320ec428864d80fa084406d80dd09963ca432682910012169c21b48979dd63f2415c8fba9127052c37090ee824707f40918f5a911f27c40168cd722e1217e2658f2910bd221e5a68b3d07b22d92355c6ab10a700b46ed46ab8d56132c4288f25074609f2355c85309961aac338866f10a23c9413e802d110e22261668bdb089a32c218ac2a31826147418a48878baa0e8419b83350a8a150c292852b05fa1472436cc990c1e495c03e863910ce1bdc8cb46ab90a62144436803d09963c9413e807b07420cd419b85430a8a1494296851d13021c02326c07d24e21934355486f805a0a9c4358f6890db132c7928f2910b2214c66289f11d1209f463d885f851e0a342d3885e90cb3fac1538f6488db047c236485d805a396c1528f6e90b700b472d82bd2031216601688559f9a3f642268dba90a700b46ed8279005a132c2de4851805a34aa427cfd31fb211247e64849805a31fc14f8c50908b00b477a829f1ed51a7e016869e804300b44228021056e0a9476e4021805a008241ad293106921160169258907700b444f8eed1c9e0aec7ed41858f2618bc0c24835805a31fc92d8c1088df11d4243846f1ca9206e10683a10432126a400c46318f11ff67b08b891f911f167da90170f8a402a2decf251a55102e956840b0b7a282a205c40b255110ee29584aa80030fbc000843b0a390896284822489ff10ec27f41e183a607840b547e5810a0a4a3f1c52d09651f6603f84b28fab05843c041238246126a3e9c5850c69177e2c8870081e30fc405b80f10bbd1f1e08d80248f8b221c42492468f6f1e4c36c80b68c67161431947ada34e1c0c36b82428f4f03ec27944eb813213aa3d1cc7d0a391e2e38f8d248f030e9c052421d802608723bfc52b0a850d5e1ab85848db3162c21c86d908411df622a893e8ef305142a140d58f2603520f2c1d303ca037a3b5c3ef0402294a3abc52d0e011ce62ca84388e6b179411d45c59a4607442e2470181ba036c03345c5907e169c20740358b8a00d2378c363016d0b6e1fa82db05ba013430a46eb809a0902302c6051ace113455d46e78b2a10d236fc5890b0e142c38d46db8dae0e4402f46cf8f220d2a35ec2c5002e0fd405b82df06c617ac12046878dc2150a31fc3771555185608582408c0b39d473e84471ac9177e38c83e88b6740ec36e83e88ab305d42a2454f8cfa1474293854285cb2c8c1728b7289ff115428e44d98742153a228c03d198d10c629e87911e4d10be07d893e88171a1c20544238cfa02da205c37f163d10162c58436876b) (ReplayFast.packedGroup 6 0x9f448c8a8523a6132c734494b938e0244539494992922dd41f18a6a92930f7c1ee8a868997367c48482bd0995251e87f8b92928b1e8c057468f8d1e24424a1c683113d02062ca80670102009249ec36323a502e649481b6812714ac48840238046024c05c493996660ddc5b5437f86fe0e14590426384c635e412a8e9889131e5c1ecc00506eb3d0c33940af805a24e43cb83750dae34d40574315801e0c521bac7fb127209f47328005001e0a4c32187970cee34ac267849f091200bc42a8375021a0f7c1ec893d1e4e156448a8439182600241268928927b003c017827d05261e5c35c86f901e224f45564941885a14f21e4d10d0792032421c48f988a223e4663493d848a132c1ba83df1a591c861e0872092773e042c0491b816a0a9c23441499236290c048899880af052402b44ff8a6613fc9244939926609f42a18d350ff6227249bce5b089a35723ecc0790fb124d67268f61054a3eea499c02d1cc9015e06480568e1731cc3858a76926319d45498f92804741240118dd6925b09148c882489257498460d8ed090bf145c2c4469d96be329c5c844bb868203e425d45c38d3a170a23ec92b08fa122c42f492ba096417c23b90589253145c28a83449227244c50a83d9140511f6823847d208122d645a8b9f14520e1c5b548f980760d1231fc8f916bd0f8601f824c83ab464c0ea917486eb18fc1ba83e0924f249c04b80951315249e53880911389249623b8ffc8e43185c39049238362028a490c12b0689228601688a088670f74219491f800a133a48ec6d12325246e04b80951309245e32a8916922b10e4009891492330014051491781960b8248ac005256a10e2484c909153e09b412a8e3c92270f7c1e88a08922302dc2c586e2921b00b47f58fcd057a3942484ce671ac2096471d46a783b20b82350c0f9064d166635385990d4124160168f1a91f707cc33248f7807e029a3e3c12d0f8d225e05f883e8f4f00b444b468d95a232b21e4c49309550a1e1e483cb050e1a322c3c5870f4e14721edc3d3144223ec2fa88f7168a0f6c5bd4903a2ea12ba480c1971c5523fe387874e91fb2bec1118ac091f70f4c51085f514c523e64d589bc91ef298c53748f586362c12479ca65095d20d60eb883481fb3fbc29f40f981f203f2478c0050c6d1f4e3e9863691df001446e863691cb1c9c88b89a4918f1dec3b6870288cb231c47242e785ce119246dcea709ee3aaa303cb95159a17cc567448d891a39443038fe6891b236c245848d1cb9236e80a848f1cb100ce46d80328c231e4438142e78c220b9a476c55309d90d2e1a5861481ef003c07b48eb968e1062474c3f30dae1612468c8d10111231e2fc88c716ed23964638ac285df0bbc044888e91c71d7c8f948e18f221d3a378c3f30de10dd61c083751401237e7c08a6491b7236c9078e5c91b711e446d41c594ae29a44ec8a7b038a294246ec0030ac9236e2408e5091b315f40dd43e187c218fa46ac3bf1a060c9a469d16f22ea1d52464c8d313d2232456148d3942228e2468d25d0cf1233e72d8eaf20363edc7f481930e5e0bc214ac17b05291ec626684b30ddf29947c092b286f71ec43778b2106f628a221fcfd9087e3f321eacaaf157a0f5456c44898912278a0e9c1d3036511c62388a890bf2291a466c42505bd232e72d8efb056e3f62464c38515c9231e2fb85f315891f4e2e987430fa518c62d78630917f3fb47ff847b1cbd20d60e781b28e130014384469b805a1a6a38cc3a3005d07160f981c4822707dc08945c5805a33ea210c3a108410b4e16985c48537001414d42d1805a0b420cdc78d0335168e00785a28a23450c28843bd87c60ef225ec78f09790bc628482f089831b8426045fb805a2ad220cc00f08310afe01682be858700b41614251906a0942291c7190a45030e06185fa8c770fd431d462b827e18aa349c79523ad0f0e34983c2917b18bc316800f07d1042e110810a8457081c11541c7805a071a0e2c641038922960028d3a8ac70fcc2b143bd805a0ef225ec5f7097915ce0168dfa88a72bdc2298ab888eb15cc53c446f88de11d47fa847b1cad033606680668f471e6c8bd4489a2661e8a06ac0d51149121e2438e5d2332395a243c4871fc6123c80344878912121c7f548b595ae2af41c289e481ab03541c0838716e522965608ae1070a279a3accdef1fae09ac84244c7a11a131a172c75905c915c62b98a870ae229e2436c3771661217e23c9056810f021c03340fd81fa019a41acbeb04aa093c5ed425197d632841288bde8f6322f44f247a394160dd44fc46ef87020dd44fd46d99a362c421e9c3d30db118fe45f8a1487c318fc4f641ef83de260c55f86c915450f4e5ab83e107a62ada36cca4b147e29022b9c5730aee2eba291c31f079114663d1834288db11b46b484791ae111b6247847b1c290a5604282948843303c23641118c5e1e4c2108409207501ee6078315181e1e4c03d8a850a321ec408885228b6716cc05b428d847a0a3411d46bd8c963782355c68b0685193604c809b0049191e1b785428aab15542c044eb829213aa286c117024e009226ec00b1f7d132e2658df104aa3d1a265c26d04ae366a1a9c78d07f90c8e39e8638862b1374369805e8527191432386ee8247088411e810b97d6042a076cd6b1a4203b2025c58b0e71001601686ab0096))) (q (q (ReplayFast.packedGroup 6 0x21ec59381e10c7a14e429a81fd000a4a2c496881b03de00f450680a709360d042d0807d064e306c8bc858683df4a2c494804903de1e0c156481b800a13347ad81fd04fe206c03e807f22de18c44da827c92e70e741d08973000a263c1fa8cf11111263e4bc803d02c607f43c04973874214d429c8373073a25cc4c5d09b10a125ce0028972930f33346954449930e37442248dcc930f113c2259024930b003c1754631800a066408e827c83df0014024863103dd1b9e3738bd4930700f4052492d855e0d141a085d512590abe2e986c1055d25fe67e84b292fb3e8c86c82a72101181e019860706e125ee60582e1122e29324b9c24712e525e60fe8977800a25dc070476b800a1daa3b0c5f30ec11e8e31b92c30f4525de4d680de8a47148c1f44975800a087c67849739d0207ba4b8c5f90bee2ee20f7cae1148a2b0456f85f303dd24b631b847f168e24b21edc3f1194a0f6c65848d580ce03e446a42afa12a3b8c15748cf83be040c06247599fae40541538f6c832b06543ac4371a032233c7ec40cd801e0ffc066837092df00cc443496b9b420a9c6dd49699c4e122c71044819c0637e42408d6492cf255c01046c7814606bc3634849909232924aec22d248125168f690ec8173028c01d80b889ef140c27b901089e713cc28e40938c16024c2c2492b9aba096471c4799821a18e43069205240e07343cc40c9819212ca2b6c10b048515ae2b68a73150e15ac54042ed84422fac338866f125611620b7c1f502de0342104c30305da2bea0cac195041124ae11a821289fb402c27e9016920b2e945c1856b175d097e316825e8597084416546858d0a19aa480c6791255235604288d4919b003c4664719801e1c622f7c6510bdd1bde3c4890485a7076416946138c26251211cc2110471152e107854a8213348c084442981321bda1b2c8c708510046008867485c7127c17140018f36000212fc20f04bd0b2e165897a8427084c1b246c58f221b12318ce6f1cd106160c28674805f003c01742af8c623aec3ce82ae850f0c7c143435f92ba3bba135c35f0b4245fa0cacd5504d606544808e7092c70f4452e496182da425249ac02d1269257e16f829d03b245f24aecfcd056e3942279c1b702ee05f427949578c1e300c8fa441b8e1e106a460c9091f02234a455c8ab118125565fc80a324360c9a4a9c263016d25463a3874101261592422c8451fa525368718088928b0b5c41f493d872a085a49bc22d1a690f363b383cc925b45e419344c3827e0d8e1b184c28adb27342b6435d87e60d742c24927a21a12b432884389237285c800423ba1361d5411d45698ad22e321afcc2d02fa0d7a2f4c50f1bc505e62f492288103021404040f782f203da3bec52d0a851b9e5ce86e6871324dc728405780ae150a08ed2a3019745bc3be40c7823a031c0658434864b1064192838891f33b6c809477d91f23c942ce8d368adb2e4c2b68bb68333036c9334195832a0664760438987120b623acc7591aaa05c4135877c8a37049c28d44f99fca3fb427c8fe6921345bc532875491f73b4c27d8ee48233331408c8cb48e2f13bc22a83428193032412146918e2e34821afd17f185a16a434840cd8bca0d7c06648f9a2de3c9420c8ead05b104a60ec81d10365046608c8129100122fe1c482dc8477348411d8de10b6b013425940c5818a16d20b6c76902d9137607c8458810f1374043487f97360d0a13ac76704e917be21685ee90231624408816700b9069e0d681a700cd1e8e204874e8efb3b3c0c98e908ef71d8447d445588aa45fa355cae915cd132e26586648b271d9c2c946a7a0aa3afa347c17d0ab50f1e0078523078e1094353447588ea2e0a2c9c76f0eee16ca265c87f0ccd0f363b787770ef616ca1d5d25d2136245a043c60d0946021a18ac1010d5613c2124c47b091e434a089c237027e044c8c240b983561b1a057c1af0352164a04ec09d0172132c18a80af049200140078293075609f414e89a510aa0f4c4d881df0d1d027605780b90756132c18a8249013a047c1e6802d12990f3613d832f0cc6183c3e5409d899602e43cb80af001e2c9c04e87031ee20d1436983cd0baa183c3e0409d81720fc426583150f2e174c04e4617801e0a4c74144839a02387484c84472161098e30b83c109061162124c249048a02bc265892d07c216dc05c80af0a6e09141288005001e0a4c3cb85390492132c126800d0efa24b448483e10f46098c49347a3817209443cb82490996175418a809d8df20272265c0b906af003c32140b981720d5c057811f231e16dc3d1862f099632423d1c191017302bc1ab811f01711a3e05787a30d1d02e605783570c7a46143d1868f0172463a347c005021a33f413e88e51a5502e6057835703ee2ed42db8357015e07dc5939185000a145405c88f904fa453c2ce8cfd12360062265c27d229d0d5e002800f015e0d5c265862f0c5a24f44a289190d1e214c267827d248226947328d2b16c6127c609468f800a003c0578357099618bc316893d128a1e4c48c87490e82214c33784cf04fa49044d28e651a5621545b1849f151a22fc3768f5307e2081460185b30d1d22e645c8a1f14cd253e009883686af214c13e80af0f46001426584cf0ce249044d28d2b06ae2536156885486af043412482510baa093431c800906ad132e05787a31266) (ReplayFast.packedGroup 6 0xc8417184a111821ec44474321800a00b430342eb800a00f401680a5077e01f41d58fd885370a6c013838b0686001426680c1040201dc016889f1a561df446a429b808201dc1d780050686098418b8247005a0f4c3468fda843b02f42d2415d9fda3724226901a821337d4838844d2115033e4588fea8083010400780cf0212045c09388008213042402083350656033c03b80050c6e0574274896700060c820aec005021218dc1cd8041066a0cac0678967000a18dc00191c5198a45f48ba8517005a046660988b910a9042602083351076033e0678041001e04640fc81088233010401d838d0232001431b8003066a0014961827910ce154208cc041019e0cd4007803b021207e4052807d113d042601d89f501c61fcc3c040cf8082036c06e80cf066a0e34007803b000a09e42c881090e021794012807f099a04748b78a9b0965010608c8041043a0574002847f043a000c1d1838d00820a6c4a88bd4853701dc0a9415d8ea613642bc838d00ee09e44fa815d1e4a1a44479811c843b010408c821d000a18dc1c6827901c21ab44fa86850486169c4a1421d87360e8c1c6800504f21ab466a822104621e7431b82eb1292001431b821d0cbe0a6a175c4af22de19542ec81d4853701dc00284b906fa2ee210ec02d1fa505de1418b5482a70b245ea414d8892408a029c053029901060bb8005258611fc08c8279043a000c1a1838d099a0104348824307da004c00a8fbf0112188a020c177000a11fc08c8279043a000c1a1838d045e47140a980410836078600d831d106d054e10e8003238a046413c822f000a1334060817706860e8c1c6807701ba32640f085c30e020a6c0a988ee853749a426c421d91e205de08c827902ee0e3442886910686037406d811d018e07843ab41d7888e1a6a0bbc119107505761d184d90ea6148c697411984e604641ed838d07460e6c19488530baa0a6c8629257007a08343e5815d000a18dc06e807702ee1e04052887b043a14bc2b282eb0a3905762ea80050c6a1834305847f0536431430e803d041a05740bbc177038b015c26f41778132001431b870101b20514236415d81ba12d403b80050f0221ec016885902ba10cc0e2415d83ae05dc0ae43db90a60ca410d8119007a09cc06d8421005a0f6c42a442f80ee1de417c442180fa30e4052817b0596431412943db90ca0eac226849a80af01dc002805709990bbe03b854285d749945a58780852f14a421741778b0602c42948560823304640028637023205dc14b851d0baa00144b080e100ee4b0c31a82150c1a25dc266854303a214942594297800a04642ea87410e8e18d481e860d016e0014070807712ee13340e884b303fb010c3bf41e783ce1c8405b41ef83de3a9a08cc177041a04640fe8753005a05c442a848d0ed629d41ef8a6683fb05dc016876b04e621541068119198a0ca41778033117245f436f4177874605862a2807780ee0546016888880ef058403b811f090207f41ce83a107b601de0b081fd0a62026c04c80db10a2047c0a8853100ee058404d842120d62144315909b0132036c00283a502c6159c61c889f0c6e11fc2e987430c6a0a6c049415185d62c9c2d688b680ef161c03b853101b6058404c809b000a058c0b384e310a2159c17c817705d2054455383a50c560e841ce802d02ba0a5c47c88551fd23fec79c847708a60f445a4458782c2047c2d189b08af73e6c49d453182c200144d68c78890318f48d8446d88fe4b0c3ef40519076014401044398b1610e2232c59d229d107e2368480877f25c46fe43ab9ede0a9c80c429797623b620b5c903075505860fe8979077e0584071829713ea0e9420f4161877e25e40fe84650a6205ac106803d141a453c7a488c70b3a15ec0b088a68af700147ad82eb19fa01fc0cc416b88ca25e41df853703fa001401688891a56031c2bd8cfd0e7216440b5457b8b3a169c3418635113d14c62328c0f12f207f413f827d007a08845f5857b127a14c22bdc03d0fa914c60028f5b05d601f403f84cd0c6245bc4da4465874a0efa20fc63d00761e021dfc02d00ee25e41df81fd176a00ec0b088890f010f6e4ba8dda877f058c1df897903fa001420f803d232228341ce87810eda1dd4016874d07b5107e1ce8077000a0efc016838f02ce34ac29d802d0a4a426c1238ad315963b5c20f847108ca0f747e644f380761f52207cfd51fae3f3433d8fd0877f07f44bc83a104fe00f413e822117d601dc29d81410f010c265958b8506f22d72174c20f00aa0092157c22117d6085c593840e842b003c20488e0824b049400c41e1810a03e41df82e8824b02d4152860482430f342984103818e242203bc12512f2026404d81fd024214d40028077041a15ec17581e1014e0cdc2d0839d065213cc0d4850b0c76040c678846311120be20f0c12512f2026c090809900ee08341d082ea80ef04944bc8099013604844c2897901160494090807703fa14d40b181e10d5a1b9a0f0c39d12f20494045812100ee058c06d82f9000a1334184800f0a7214d41c7887f055e1b0c35886c1005a124c3ce8d2b1222031c10a889e824b04940f045238ece1dbc50c921883c338040f0449b92d6371a156ce29055a42c42e390ae855b16fc2e090b281e703cc29141ef9d5e11346ba41e1824a25cc7ad89f512f2003c092897324ca)) (q (ReplayFast.packedGroup 6 0x164c063867122de4904081814711a608c40c381d4815f19ac05780a2850f00ac132886082cb059427942638dae1842000c00b0002495212fc55314c908de0168fb884131e543c987268407135c33041fda0c21aa20f8c12b0a89076e3b388d683a7076c0e941ed83ea034200ac00f001a00545fc85ba83c313e427b84fc82cf17cc0b341cd801e13ac87c417f8f3646ca0b8cb5f012e29aa053c17102fe1754053800b17aa032c0639101213505fe0b88093000245bc3b141718baa05c444d829c82e305fc01f85d5001e078404e8171078e0d045a986af084a257a0b8c17f0432078404e84070e4e071401f85d5039a07b40b881bb120e0cc418f841916a60f04470889d08e23f1a0f6c1ed063e23aa0f6c3c706821d245a941e18baa0ca400083c6839b18f459387f9119905fe2ea83250c1e05fc325863482ff1754192860f049a14440bf81e122fa198a0e2c5d5001e464401e81cd038a3264307807d0e2a07b407f80a083db08bc118828707d1073601e85d5039a30d431b8005014107363259094838b00f42ea892f17f2226c45f41a78c5a18bc1b1418f87ea1e4c05b8205081208c434441698d0203a432e415b860a0e042014135826a056a0b3c3850ef5046e0f880610f1a0e1454780d681bf0e7c428816700ee151408d800f08c605a410080df004e348403b877d001e151410083ef074e015c3e3416982ce080403b839f0a8a046c007846301c5059e01d876a82c70bcc62283ba82bf00b40194147818e1d52093c91f0999000630783b50baa0fd40028001031d0446049885281ef26746ed409382a20002043cc13110e103a040c8ff0685000604080a30002174c19b84d7099e07b490380870dfe024c360825f117a17bc29d4093821a08e4093408789ae19bc00081ed0ce20cdc1c6827904be024a040c001066e02041d0838d09b236b4358827909ae19c407b408180021bfc2e98339066e003c0438dad0d821d243a1873d073a14ec040866f0c5a16ca043c00109ae07b42e98337010d03de33780938ba6003c0868639099e08e4600860b22de04742da86d4810f043411c8020810306ec393817108e2232a000c0010146020426b92070cde19c4043838f071a0e448c8854306860984370831706ba1a243858110810f0004051808109ae481c3378671099e024c8c8832907420e8c139808681270d0c155814707420e8c13c84d90a86024c07b925704c630cc48441478cd6049c92b82630c2a4902093d16f0223269442a81810ae5024e335916f12aa1c32000c0810002135c338866f01260e3413983a10746150c1a1885101ef0d64065852b12a5024e00084d7099e19bc33880930baa0ca4126800906c2161405b8639172e23041468d2b07162692049c00101020d0c8a888508003020426b800107420e341d182790652021e2a182190cde19c400784cf0bde0444331874b0c1a161404984b30a4e076446740018102135c0b385d50002057c0dd824d001600243378671001e133c9208147134a495445780f702d2058c093885d0e9e1c54389892b1172021c90040f7849a00342ea81a70df6010c2c28639042a1c4c07b84ff1281069e32383ae82bf093400485d50cde19c400784cf05fa49043b786fb134a057c0d38811032a14ea0d3c535087234aa0afc6fb0ede057c0fe8df6800319bc338800f073a0e7c2a28543034e153c000851d0b0a149436e41a78cde003c2678799032b17bc08841678102135c337867102ce06520a3d241134a051a0cac247099e49044d28acb1a560e2442a835f08f6127c15b8ef282cf0d0c007839d07160e7c9038afd0a86008430788c5137e254c04485b30a9e149c38d912a82bf0ebc1b78540828f05241c44127832a049c104898c824f22bc47c815d0e622a1a040c081007602e449180a319fe077c0af812b024e19bc26787e30a79049e0ef84d10c6e4b0c0b6897e8103135c19a832b01020084267862d0c5e19bc0078957028e490402a8b970f6d02063378167001e020428b84cf10be14f42c081e9022e049c2ab80c50fc6069a040c33500420cac040839f07460e44337860f099e051c84d929b094e239442a815d18262e4c39888f8828f133c0a388c1107d02060b3832b001e15142a1812b023604b40e281cd071617a46b58203010107360b385430a3e1514287812b09ea19bc19583af240a07340e8814721364a6c4df855b076215ac01687c4838b059c2a2812d023604ac2a1866f066a0cac007838d073609e410182d30102051e0a384ce81030ba42968080828f12cc46086ee80a7051c3ed800f028e07e404d80db0132014c1ff870103c6137c0cc8057000a0e2c0208cf10d2234aa0ccc237154d014e0a3809901b6026c00781f9008201dc00283af235a009c3b28769038a498487881e3063a02240a28053033107160a3804100ee0ebc013809901b6026c0079271113e0a34217809b001e071406c414780820a6c175832105de331470b837d0686051c44742ef85d60c841778329062e49c444f42ef81ba0bac1a1803d0f02052c177432185d60a6c001832106e20df6194883a86e300b414d800305d60c841df800506e20df45ca43bf808200b414d800305d60c84565837d80064714662803322fa45d2190d0c510ce00f413042eb8536010403b921f075d0a6e020829b0652001426680c105d6) (ReplayFast.packedGroup 6 0x2409480a70126074c31b810d1ece33b20e9c3350baa00040798297049a002c0a980090252029c04981d3207a4b0c8868cec83a7000419a80f303761d1c3a085d5052e093400581530012074c09480a701263d9c2028bd482a718347df88d90c7103ce0538001066e0cd48c883a30742151404980f30742054a079c57f042618da053c337014e0a748c840a780020cd43ed400184260aac14b820d0652175400080f304f640f431a86370c16183405381e5005a487c42a83891172064c02184711519029e04982ab052e029c4568dda852f0cdc14b81108557464419b80a3053b0544020429783ca0102079cd7d021a03ca14ac5c70d4a3a74454429188a231cc020914e851b186446f8a7684f70cd401681ee84d737941538da684a317ec312878722c1027e1c8809e84870b0400c421fa43e1a3210ac21f042908fe2bf857d0201087e23c821d805a3fa210ac02d1ff5081610285890b0615143c8858e840b145494b87450e7e108a0f4c1af052e0be20c1c21f236d05960078182807300e40b241dd87ce130a05cc039017106f66638013800a004a0dcc4bb0689063624983c8828719dc0498672816700145bf400180020932009c02d002602cc384818d002502ce6ed8637028607740098cc5037a06e40598b46823314ac06340b385aa0fd469580b3018e426c3708e170aca04620eec013248222940a1cddb0c6e004c0dc81dd01ba087496181432482049a0a1c1c507ea0aac64c871501ba02fc03b82d504821b3c2b190f70a860a740a1418d87ea077415540859dea06347f140138c6e02140ee81e923ea1a4c3078291002602249499257168e4b0c2ea8243040a33c4609824715950816020827a810b183c14880851c2e47d20f4c1b923ea02244ab81e9040a13bc7f84205a526077403b8517168e150c2ea88ef0df60d120f4d2930c1e20fc0449257168e175447780030a5612cc26684b70d3d06e603b860f042207e431b92930372495c14a829123ea20fc65a80670016004c7cd91770a2e23bc18b852f051906e60f480bf0c6e07e40ee860f042206e40b68c9908520b7a0f4c0770c6e4a4c2bf867d11b907762e98b4681f738d477382a50541020e94c85530b5e020c2788c2f01f505e624f8126823b00b475940f78c9207a2064c10d0e9618e411c860d023a45bc0644071805a00140ee87190f2618b431780f70126003c3a0866f099e040c0bc91f5040a1bc403842059aa215fc42041798f26003c378871907e2081460185b302f234aa0eec1dd042700140884195801e06520eec1dd001e18bc204809d0bda21420eec6c10f261d3a09dd125042634d2097cc0b122e3bc44bd40f1814600ec050812b023e03c4784854481e300e419d8335065e06c40d281ab023e04ac097813b074e01fc03c82530fa233d4078827d232223dc3a985a1052e1a3c0f0840f07aa0eac24d826d0db103c6097803906760cd419781b1034a06ac08f812b027633d41d3807f00f21f440ee85a925860a5c3a9868f01e107760978013027a0cec19a832f0362069408f812b027633d403f87d1001e00ec17b8243224a09ac2a082150c6e03c20d9c48b124904f62ce821b047d04ee009809d0a8a1e5c3d6412f801e06ac01c81a50992019c08b812b023e06c41978335067600ec8b981c50ea604bc0ee802512ca22fc03f87770ee200b4329864f0b1a157c09d8529185904ee34b83e90436103c44381e1116a11f2097c5e50a42305c28840f183c224143ac407383621d4a038c27d023a006201cc039036200ec05280a3003601dc28b812e8073022c03982cd01e204ec09e8071007200b465c8c9f195e140c95387e110e211743988ca4827b04f4639808b00e603c45f5877507e21db41fa83350e9e06cc6508ce3199e320c65e8731058e0ecc57a41b398e62fac1f883f3036632e464f8c7f194a0d241d98731163906ce6398beb07e60fbc128834903660b1c64d8c850e620fe2128ccbf053232020d9c3f307ea2bb209ecc73192632bc14c8cf282770e6419a825081e30cec639802d109102be0cb8505009700dc0879165084d005608f83a5002a01dc26b809d230a04f400a812700ee135c32481f707e205ec29b8539009618f42598217001e02bc1578241003e46045118797123a03c2057c7970da61dcc91f404b9816129c271809c802b14e416b81f7015e012c09d85810e3e01dc29b80150e362344930413b82f615f490d81b30e3a06d2025c2d70a7214dc0bd83f103ee04ec2c087910e2a012a09dc0af0a6e05ec0fb83f10e72194403b8539002a003c38f871b095207fc021846103c604ec8d782ef807a0d1216bc1f7247d00560bd83f109de3e6c16b801509da24fc38f878b23a216a439c88d085af13bc1f885550b02154c1e784af036a1ce42ca85a7107e249a0dac4ab0c2612b2057c5390a6e07dc03b80af09de15ec277817b036a005433584ed086a1c7c3c588d123a102be0bd83f103ee02bc2de8bd4815f077c29c817b07e207dc03b81b703662404057871b0b0218f438a921b05ae010a175d0a92166140476242ab808209fa14ec077075e0fcc66f85df04950a6e2e686a4851b146c45d4183830645e212ec78d07060c0c51241d58bf200720adc06503e61e3c2fb869502b5063e3a4851504ba1d2c086860905624af2081c3f50c5a18bc007866f031e)))) (q (q (q (ReplayFast.packedGroup 6 0xa5c05a817912d9006e025803d0032053413d801b008a01a40238c9d10061ef44f78856808f012c0a68007006200041d883b3046e11347d54045803209ec00380310056053407480010882011c022805b0ffe31dc64e8347076601ac1d8823680d73e7c1268f2e80b7142401587b909c1011e20880e904161e7c3d287b911021f9c053401b80020cdc156804b029a0064340820b04f60cd4857806d193a200c3f3805b05660bac035804700fe006c61d90970bfa1774209859a808f09ec018802b029a03a41058001214210543d48045008e3d44160909680d70cd419b800105d6006413d82b309ea00c40348983035201ac223909680d70004194801b0a4a42841d48075079601aa02dc27b00320534025806d193a1ffc0008337055a001c02d803080db001c0a6800107620ecc035c2371f2d016e340802b01d21ee4440810f07c61a92025c00100b609ec0a68031000e006419b82ad009642bc1668751066a11a422790a700d613d415982eb024e149425283a9008614ea035c27b000e064c00c803100560534074820b000203cc0e9810f1f2e0d1c3dd929b049a42847a8841500de01143d2404b8ea2064c0748509009603cc234844d1d1a092494d8faa8037149400d405b800e00640008337055a053413d803100b61424000890c80b71cbc340802b006f08340b44019805a0cdc0ae4007800e0cdc0844007803209ec0a68031006e00040a9808300b61a0401580e9041601ac833906d02f2049c8328499082a1804037845b247220e47a28273000d016e340802b01d2142424788a9052a0894025882d105e1ca43ff887118ee32749048411089a016c704806d24a5020e000899e806f00044cf80370b8e053413d803100020dcc00c80831856113410981790429020e01b81890032020c61586030b8e062a041ce6b052e3e0a01bcc2b0b8e00dc3018281010600640c5c18b02f241920c5c01920da0534340827b006200ac074820b082a01d40c58f4504e6090c605800720d2147c4258501248d062e20a80752471020e2e3814d04f600c407480010a12012c226844b0882085483a817912f900de2e3814d0d0209ec018802b01d20dcc04185092372012c22083eb08f200dc1a68c8719d64a6c674408384f600c4015814d01d2020c08787b90ffe32741d88e6b046e3e0a041c27b066e0cd427a85070a021a9c1668e6b1f0641a41488451052e167c2d082c680d700c4227906c806f171c340802b01d2082c208850905e2215c8dc804b0e521c943dc87bb0f7a113431087ff0b36221464e86cd24120f9437a85e11116201c4098eb8806309ec0a680e900020ca419b837304be00c46fa8be717c6054c6f2850901060a0401b8d63051a0a5c6f4818908f2012a01bc509006e104434080e9091e0a54454822500961ca4392882d105e07ac0c587ff10e231dc64e9209026647dc36588171032205440581cb10d20d5403585ff0451020e0188de504be0cdc6fa827b006e053434086290a121044000815317c62f9c074820b06e63694301808322420894025882d105e07ac3ff87dd10e231dc64e86a502660ee41db872903ca0aa40cf41e58d9a1f343e4880b10c617841aa408384be00c46d286031bca0cdc6fa827b006e053434086291bde00040a98485091e11e46f58d631bd200f40418ded237e37d46f2850908221a045f2820b031206bc0d488570f72210c3ee92470bb6147c21587391bcd020e0188de504be0cdc6fa827b006e053434086291bde2f94041403184be09ec0a6833703ca00c41538db480631a042e3872f04d600dc28482f1054e00c414d81891ab6221401e88311aa646fc6d541e584be09ec0a680e900020cdc19a82ab055e1cbc15a82f103c90ad60c482971aa90abe7028e2112d2172405742ab84be0cdc15582af057a35ca157c337180e0a4422882970b3a167c44b82f919fa120a155c25f029a09ec19b83350d02171c39782af11021a9427a85091af20b3415a82ab046e0a4422886e90b3e0b1e44b81e8855f097c0a6827b0ffe32741d88237055e0ad615e8d64855f1cbc1eb82f084bf0534000827b066e389c6f98e03056a36cc15782f110ae1cc43dc87bb1c3e1ffc421882f193a44841d88237083e299412f85471f42386a15ac3370002389c13d8e030a1205343408df30766327440187ff0f7a220442b83e305350abe0c48193052e35c2155c29704d5079639785c7029a09ec6ff850703c90a5e01e8b3a846f0cdc11b40318062064c0b44237856a0a420a6c3290002053481782ab1ba505361948337046e0abc397814d000209ec19a82971ba2332c16386e500a60b5415e8e6085ab11441538f78858f4094284859908822214814883102f20854890429786520a5c0168db68107142c04142978652113414b42af865240846e5844d203d0aae2269026852f00b47d8414d86520534224902b089a11246e7401b8a1623b400d8d12849b09cc84d4213a24220bc43888330f7e20b43ff850901d21a0463b8c9d014e4824112829b21121e140f5872d0e560c4482140a78a12029a106c6a511021ffc1eb8c9c800f03a41058805000e31dc02383472136418a0f2c2f102d200ac0168dbc83a71a048dc41538b8e173483740f3832600c4074868107662f1c08740a78b9a03a4340851280030cd42ea800101e60a5c126800b02a6) (ReplayFast.packedGroup 6 0xec177402b801e00ac02b84df00de019c0a580bd036215fc02d853f06ce017a05ec14b22b604ac29e40678422019c3a981ab18a901be09f806e80af0e441c781f10002005c02d88f504c20d6c18b8aa7005a084493887530126005c0078185181a2112015c66b002f46f400281f9005602f404d809901b6051488d800f0c9a03842dc80d922b605f402b802d002e1d4c02d8275068a11fc11b849d2321005e03b86af0d6e1b0435980ed002e0b14079819902c241ac0248ad2833308dc01881c3169d0586119827c80af051407081f9223606d402b829d0d820582076c8fb11b63b4a02bc14503f2446c07081b501b205f42dc80bd001e193401580db00ee46f41d7819900ae1b0419686b301da14fa02bc0bd237a00ac0a280e1001e07e488d864d00ee06d4000824b00ad06d600087910d6e0e4404040e1817a00ac0d281b503f2051406d81cd025603820a2c02b017a15fc04d800f0132036c108814501c301dc29e40bd83f225da015c0e119a202f40e2800517aa10dc2f692c3005507160fc84d4818718dc33e80c30a8906560a6863882a706540a98616832b1bfc0ca41538cde06542e981530c160c8a0dcc7d9024d065600288530cd619bc0ca80931ee21e5c13f81e9013906563cb8005038a464400087031ee21b5c335856d04f9056e03b8dac826b00ec67f4133812a2e4207cc62f0c9204d43b7873d0e2a03e4081886f026607ec13983ad032a14f209ac62f0c5a1924007807d03a6136c29d4133a43618bc00287410e7a03e40998bf901e2024c02d82ed04f904ce94e81ba81f300041f0914f0b6e1562061c1e50c2101d60fa8ee8806f07d401b4017802e2b4c0028bab00ee09240618075070228a2061c1f3145101d603b8a29049200b4332882510f2208c44687c300ca056c25e813504422c245cc8ba3122e02fc00980f9018601d45d740f9896a35fc3138b828187245c7bf84af22ea18644498715049a1b145d640758bee1894711401784922c2400b802d00ea399403b830e80eb3d6403b824e802f005c1248b09005a01d4427807501860a741fb807713b612d400280f9005a256c4ac8a2917563f2c1fd88230ec2151429e880b072e2cc42c68133005a4714862801304423f241a783550b8e187c90486810d9a451207cc077049e01dc49b853c8187030c03a80bf01f208bc0dc40f9817e00b42908c1f087d030e05f817b045a08bc06180f8845b02fc16c90c50c9e194c0bd829d044e32ca03ac3f7045a431412986530c9e1ad4118817b044e0a7403a423187ee02fc16c8013005a2a9c8ba896e845b02fc1108231045a08bc12a81b98372026463c41b983f2143414e81b881f307e428685ab00b603e4012425587ba0fdc35a82550e2a01dc0028a7b13b2295c3c781f3005a0ddc201892f1046004c144880b0d8a49dc53e425587ba258a129c0bf218a0b64009906080eb02fc862807505b1093e4368a28849b0dac59841ff80fa1c4c0ff4249849a09243828b68849b1b940b0424996d6009c58542478ada09e2085c10b0ada0fa4212861a848740646e38eb1201e3bf4143901c840b0e8c02f411d823a1bb4757415182a2081211bc1510d4103de0a880f6832b05440ca418f82a2063a0e6c1510399014e0a8805283cf05440f3422982a21b1a066c151019908960a88454843b054438b421382a21372108c15105f106e60a881b881f3054407c420d82a218ca105c15111b907fe0a882e683d305441a541e582a21f4a0e9c1510b65072e0a88780836b0544380419f82a21eaa0c9c1510f6d062e0a886148307054439a416982a2152a0a9c15103fd05360a88584821f05442b2410982a2138a079c151092103a60a884588177054442340b782a2096a05ac151081901f60a880b680cf0544033401580fa01dc05180b5002a1bf437c86b905961c2a05ac15100ee01f43358211014610f40fb8217088a114413f8241013a2c9c31e884709ae179a059c1f30625029e0168efb05724062044c0b3096d020e0a882b103f501d6002865517ee09da021c151008501be0a881f70d4501b63a187451b8e370c6dd806d1aea36f4898848b0572361419880af01d236da036cdbb0e86371c19d82b91b09006e13e86ff003501ae2338d2a80d301ac123806d04d201a2036c06d00d6091c6ce824f00d101b6035824704ce01a2035c24700d601a413682551e7101ae1238d971b8a095c034c0010db1016e1a180010681012e92e80890369011e0168ea4808b0dcc3fd40418d76248201bc5f904b900ae00c803d005641ac000827c806300c41bf8a28806324e4515402b803200c4016802a806303044d4801b08c900ae06d828480370544020827c8033006444b85a7017e022401680bd01b602ec0e881d9003600ac77a8efd1de63bec32d84731fbe00c40c18b0f05a500c6002873a8057006444b85a70182036c4d484430572174200dc24515e2091a00cc0db09ce172c22785c4800f01bc30092388003053400c8681000e09ec018802b0036171c3978037008a00c4003801b00021134153802d1ec9011613d80190a0213d4018801b00021134166804b06520cdc19a829708a208dc1488005008207e40bd8f9b0dd2094c2ce868d247e02fc12c82f903d2337c7a64001843a001c00c801b0e5e171c025808b029a000413d837305e2084c1538189042a)) (q (ReplayFast.packedGroup 6 0x9fc00890870a8501061ef83d1070a2d6a017c00f0d621b0c20e40118022003c1b985a10b5e16a43e0401180220104004810c802301040078373002219bc04186f90dae014400483450baa00bc093405182560dcc00480210082054c3cb8e0d001e01440fd8f271ee2163436986d1044a09fc2ea84570472498430687a10fae00b4043405186e6008419d827e8083003c1b9864280430dcc00780510c8601443cb800f06e6015c149804111d20534305860f24c20082020c051001e0dcc14980570f2e383402e81fb1e4e3dc422b91a70dae17543758d29004200b40f18345008208740d681e106f5017602883730c2e05a402bc373013901461b98e0d01a9013e3c68158809b3fac4358fe08097004c8e2403f82a60d5a01dc79702a60f6201ac7031ee21b5c0914031800a1af41d7879b028500be064809c8057203437a4025800a00240514017940a242c7ab400d9f8a3ef47e48faf1f863a8c7dd848b0b9203bc057400b801e1072004c02f001a1b0435b81f7023e2ed408f800b001a00ac00b91bd065a3e6c0048749012632642ae80251bb50026006832d1f3616c408f81f7029e1b0435b80090056005c0c480310f261d14104911b062a227c8ba806d007600d474b8ef91de63bec27d854915a62ea42fa8ba6806b00fc15c80a71d62297c01a403f9fb2011c132803581d600d201dcef71faa0ae48074031805a005c1ba80728017002401781f7023e01748d78050801300ac006800f237a0cec19b8a0d20d61adc36083310b6e239c0948009001614fc7cd818f0e8a1cfc892818b113a00b461c87fc805700ac017cdad001900ae006802b0e922022015c00d0d82003435b85451012047c01583a10b6d00ae1d0927b002e248c0fb8217001a19ac39f8745001e331c050807f04fe175c357810b04f9003601f802b0afe003408f802f0e8e05d401f857f253a0036026802b001a0d1410d904f002e012c8de804d19ea00fc2bf802b068a016c11f82a3001a086401887471706135c3308cff090d00c601580310b2e005c006802b007e0134018805b0db6135c02591bd19ea15fc1a2823f0546086435f80670c1a11bc5c140318062003401583450436013401f857f00761d3438884c103ba14fa01dd2c3027614ea018c017009646f40268cf5007e15fc015834500b608fc151800d043200c435f80670c1a135c606846f061233e2018c017009646f40268cf5007e15fc015805b047e0a8c01d874d01d221bc1e18bf900ba00c43fe404d807e15fc0158793068a07f4027804d0ced013e006802b03fa01ec083804e807f00ac01f83450ea600fc02b804b00e2005c0b681bb007a016c033879317f203a202bc02d00ad01c690d92570375015e3a9803f001a005c007915b034e01ca01fc75302da01c402b802b001a005c0408085007e0e4c5118634810b12c4255813521e500fe13f803f022e0ba413e4081802e015c26b40718256015c00b804b237a33d426990ed0cae0034122800f101219b413a900920063f8c28187a303fe17540b9808480af00ac006879302da19dc339807104fe013607c81268097005c429800d09ae049c08181fc8057012c01581bb0afe027a025c0010056003400b838d0096020402b404b801a0134025857f01e9012e006838d07420004026802b002e1d4c04985450a321c5493082c9009643b40168dc0813f013407a800c810307f400680170cd618b431787930002003c2be87412282020433b81d30de2133c0a38246810300b4027c66f1bb501361d1800c80771c543a6402b801a04ac26c40258e4e46044d24021824617ac120894f05b50036010800d004a047c2db4025804a04ac01084310a890096010800d001e06ec41a805b11b215fc0808025005600be2cb8544805715fc06140258f2600bc0fe809d0a7e18b43178741079a048403e864b1a4100860108025002e024c1958001001a1a7c015903712cd00ae0008021004a005c049800d06563e6c4a2896680430004006883b005600340008017012618b40078185206e1ba414780208057016c00681bb047e000400b91bd0e46062401280930e4e30340274025801a000441d400d802e46f4012802b007600f402d8345001a01343a9823f002e46f439382a31d361c8c0c48243113e2d440408659170502060278b8309a6189c11d806915a901ce26b8dda809b1c9c0498dda801b0094015800d0076016c387803d068a005c0888f5e8057009400b91bd0056013402d8073010207f404981bd02a62554114866b075e16a40a085e68103013402d802b0002009400b8067198e227a039c04d00b600ac0008025002e1d4c02b8067837a11fc4aa40578f262fe4040404f9dea3aa448d9008809b00ac00b811100e500ae0128017005603c40d881170256047c19f870f11c21512015c025002e46f402d834523221d4c74d906108a206a42be81af047e486c015821305ba08dc3c98183027216bc03482a32282080c564402b868a46443a9801703be08a2012c017001e00ac0ec81d103be015c012804d045206da026c0790362143413a804d098d009602b802b00f207440ec8017001e00940d881170656132413a80c5019900961c8838f00ae00ac03c81d103b2003c02d81b7063215f42bf8025009e03f202bc02b03be07440ec803b007a18ac13081b7013e2bfa015c0570056) (ReplayFast.packedGroup 6 0x2d7c3c38c6d0aee00dc334825110fa21d438387cf107a1fc4441808d0342125416182f508be173a01bc7870ebe190439b8afb114645bc3fa8281057d00be0028637096a1e3c200882510f2033c3334009801223c4004800501ca00b4459401b805a006c01b802e80bf0014072403783f225dc0fc820f01b6026c04c8d2b1816015405a402f805e006c021805f00ee49946958067181614cc0a8803711f1017e017801b0086331403b8d2b058233742338c0b006614cc058806d02a223e2017c04311e1006e021800500d2006c016802f0c6e22ca021c6b70006023c07f805f00de0004021871510de227a047c08f0a66302c428408f80ee1b6c33e82051315022e494878280bf016402f40878be617dc5704081842a34f203cc06f00a500e61a98823111a066a00bc039002d01d672e806f010101c6037827e805700ac2a68549182901be0168ddb012600040098573005a060442a404d86d206cc026402b8056313202cc275006a076a01bc57100e100be002868c805706fc8e6401d8256007408f853c803b003c0d881a5003a021c04c80b70a19007605c852d10a100361ce8077003a26f400e811f03ee00348d7808b07420e3c1d2839d16e62c8c365802b098a2d7a015cac100c617e4016837301a61ecc446806e803b047c0fb800d235e022c0bd83a1005a0e3c1d2837300ee00ac00e8ae100c600bc054816f0f1200245de402f801a05ec084401d83ea047c0fb91af011605ec58c88270f6a00745528063006e034436480a901762cd200ec1f51632209c3da8823111a202c3c6819b003a1a6402d830b186e07240f6844f00e900ae4e8899b13661e342fc801d11162254403882905f6100c4e981c11c5a45f2006c3a1005a0e3c1b98077005e00ac3c6800d00b2208c446899b03aa26ca02cc3fd07a226e2006c02b005e0e84016838f06e6003425a8852801b07d458c881f1026208c446880b109a1e3408f805900f21b2c0cd801d006e1a642f88ab1121e0f44006808f088e477456d853515a63e9c57185b100b6068c56e408f8d9607d458c88270f6a208c40583071056034c0e480ab011e08ac1aa407983ea2c6440f8813104e1ed441187eb16362a941e885f900c600dc183827101a61d743ad402b805e0e3c1d0839d06e601dc03c802b00ee26f40318ac080f312d431f816b00122c8c36588fd16822bec0e38b74805700bc1d0802d071e00041ce8373023e07dc03b8ac1137a2c8c2fc86cb00f209bc3f787e90fda1ed4403889101a60674379802b01160c2c34c8b05115501e61ce83a115820884034406f801200aa017c3a1071e0e941ce807716e62b84017806313a100be1b9802f096a2b8401689d116722d5425f81f507a22e841fd816b103e2c4c5be87f704460a0c167402f805a0dcc4e88b5503ea0f441fd88270f6a04cc069400d861a04dc61b400b800a028c000802d001a001401e80a100f2003c33584df0016214c0fb80bb005e16a448a81b8805f00f4002800f0cd6028403c806f005e3a24663926117f203c4193805b141a086c017800b0ce63e3428a8808805f0024429803b007a00140078671232204343a586630cd602840a684df00f200bc0fb80bb00de1b8a017c001005a0032005c6451232002400582ff0ce9002e002866f1232192c83d802d01e20004005918f002211aa006c0111cc9002e00280010c9619ac005813d0139002e002803d123206bc4c080f1001a016c000864b229e002c18d815704f9003648c8009005a19143b8803d000a03c42eb833100160004017868b013e33fc3eb918f0022003204fc0090c7102266d6829c810f073c0ef81cc810b083c089408186a2393203fc095012e264203dc8e31cf101b6539806d0ad22e1a02cc059015a035a038c94708e901b62ba856f1701019e4c38dda80bb3bbc6c2844d1df5012e5658a1b07022d7a013d28b0033000402e8013005a080403b80050736019c00c80e3073e0e2c90f804b004e1a0c2d3823d00d2037c355805310aa033c638873311f1019e02e8013107501761cd805d000a019c10f85c5005a033a033c05d0b8a172c19980271a42075a02ec0051cf5014615080fb053e0adc724404b805a029c7ec4029805a3f62003c0290b7e001a023c52b0a4a147436085d30f3a083201ac0470e8e24cc6c0874900ee012c10580030012004c44e8f270da600d405f812f05c209049328124806b00b444e803500d23a0442a404b8e8e00144998d8100261d2402e804700ae012c02883650112174418082990509012e4998d810006012c02e804700ae001431a860d238e4a8c00d40478006043c03b8005008e1a1a02ec5d50e8e01dc3a489290ab1015e03b82e480a311fc961800f207a18d4087860d08760632023c6370dae0794131404189ca2272010c02d1b7100460108051005a3f740108011005a1bb47ec402180a200b4008802100ae00241b98e0d00ce3d64002891304fe010402e82a506a203c408e81551b921bb46e24041805a47d4938835110b60af4376901c8023019c00883731c1a0024023891300821eba023c02106e609fc016806d0022011c6dd8155146901b61b9801100ae04ac197911e80cf015c0338e892121019e0bd805700a200841b99091120e45a43058235044d01767b786ed1ee5015e1b98e0d00220b92028c01106e63834172802106e6))) (q (q (ReplayFast.packedGroup 5 0x126001894a808f000c4e340438006272a01ec003014500de00481fc806b01fc0a48095012e0e0c4c4402f80120f62001c02d0006376a00fc009003d00ae0048190804f002441d4005800a0024498401b80121e9c00588a08033049c429401380121222007c675001300b4695806f001201bc00d827d0036009c2ea8c0b0a561924009800f0056175431c80c907260062015c6710329009e038801b80de006c690809c803719240098005001e01bc30e81190196031c920860f0a5a1494216909b06da006c338817900fa04ec0f383c10baa174c3f2870b005a020c024855b15c201d40a48085160d006e03791128033086424e4013801e01bc31780130c92027402a8b970325004e03780099e4a0272001c01902b601dc001801900de1d4c00d8b1500a5000e00180191b0200ac03b80050086150c2a28009002600d48c883e1008e0492004c02b0032360402c800300861d4c03b85450a86009c0938009005a01dc4ef8d2f05c600cc0174009818200ac00c800901ba453c14b9265007a45bc2d08165027a34d411b402f943a2282001c345003200ac0218d810006002403b8545025a022c0098127005e03740e580a50efa1f62017c00500ee24d4464808700a100ae027801b005600bc00d8077005600dc7ac82e4806f012c02b91750036004c004802b24e200b403b89db096a210402d805f006e020434e405f8c8212d403b85e30c4e1a7202dcb1315f6059c4f94057803600ac03b85431a72015a025c0190086012c027c02d003201dc0448e64809700ac025802f800a00bc5b8404b8032000c8e2802b00ee012c57d89f3070a2c4a025c019001201dc01584b50096319402b404b80962dcc3208373005a21dc43982e516821fdc16882210515012e4ed804b0be6230c0b1404b805a3d4c0b18177078900de2f98b72805f01dc0028bb9070a28ca015cd510031009e3a9851700b5006600280271776002454183e300ee28cc0f5801916e21e24015802d0802208c3e18adf0702019401780b3166e0e446ea402f80ee00145198adf00ca0e040048a8303d62ee42fc80e7009e377c34c810500f1006603b8005004e28cc0158adf005a08049438bb9070e0064732402780560024013894900ee276c01684b5000a18dc072802f006e2b0450780651b8d00de016878f0802209443c8d7f15c6226403d402f93b6012c5658b5f0bee132a015d279005a0914004807713b6017c4a4802f000a2eec5418b71024e1bdc413881d005620843f8883d0f9e12d40028499171e025c2bb83bd23e6023424a84971a9a1c1c22f402f8012252402f807713b6091425a8127093200bc5358b7502e2) (ReplayFast.packedGroup 4 0x7c015800f096a00a4004920700320074006804d019e23e442a8a1b0e6600da015c02d000e00940148009019e07bc47c8855032e1ccc543401f800e002c13f4007805a00ac003801f0072002400c83891a56490400e895d018e14b413980331cca102c0298048805700b401480090712033c15d805c800f00b40038019003b003c24f8d2a800f0024016803300b2003c25a8029019e00ac00388f9005e1e5c3cd8b5f008e2e4c5c887330e5a046c00e8a1b072a2cb2003c02d001200a4067838900b2016c0ae80550a16145c0f78007089a0aec0008d84800f36f47f28fe1082e19fc075800705763cd4139805c80ab015402f80f70031017e02c802b001a162202dc51507420c3a02cc05904fe09f40168029001221449518c0b09124494198815d1cca00cc3768b9080b309f4016806b001d00de5af8047172600dc08d8b9080a700344d8402980520e84029802d14363714030804680a700a4000800f00a6085413c846710a1014e004802d203100a6004827f0016216c0144005805a001400140378d6e00dc029405780220274098909a80ab00247444007840e001a028c05114e602440214053805a000a01cc00902fd00761bc8038802f007400b4003800601ca01ac0030069005e001801680a3000c03f404f80062812025c0030291)) (q (ReplayFast.packedGroup 3 0x3c00680090016223a006c00d0cf245d453284a3253625340118187000e0024244810909ca00c2006c00d0cf245d4532818709464a6c0228013000e0dcc0058041033e004419e90be8023012c01a805107062d7a006c02d2536002c6ae8e53088e396a005c00b00020024016885500ba029c15c80ce801700fc008800b009e2c9c00a800d00790056008800b0a6a00b40638d2a802300b473280111231002e2a28007001602746908850801b001c09881f703060272005c025022a460400a800d00160d12006c64b186a203a003c007002e001c016801f003a00f400780070076003400c8d2b094e1df4108401d805a) (q (ReplayFast.packedGroup 1 0x9a002c02d000e00140068d2b0042002c0048d5d0912015c008400d800e003400d800516be00242448acb00c60e0c021400d801a002c004815e801b) (ReplayFast.packedGroup 0 0x5a000c00580050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28036 : (runProg 6 (evenMask 217) (s28036,get4 s28036 0) p28036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h48 h68 h86 h88 h90 h94 h98 h100 h102 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R Z7546 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z4990,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1630,(R (R Z6019 u68 68) u116 116),Z1630,Z1630⟩,⟨(R u49 Z2706 49),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R (R Z7715 u94 94) u116 116),(R u65 Z232 65)⟩,⟨Z1023,(R (R Z5183 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1934,Z6298,Z1934,Z1934⟩,⟨(R u49 Z2921 49),(R Z7006 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4208,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1198 22),Z5463,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2146,(R Z6532 u94 94),Z2146,Z2146⟩,⟨(R u108 Z3116 108),(R Z7235 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4747 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1411,(R Z5797 u102 102),Z1411,Z1411⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6748 u68 68),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3263 127),Z7432,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R (R Z7585 u94 94) u116 116),(R u65 Z31 65)⟩,⟨Z917,Z5029,Z917,Z917⟩,⟨(R u36 Z1724 36),(R Z6092 u116 116),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2761,(R Z6880 u68 68),Z2761,Z2761⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3876,(R Z7746 u98 98),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1082 22),Z5240,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2006,(R Z6354 u88 88),Z2006,Z2006⟩,⟨(R Z2988 u26 26),(R Z7079 u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z498,Z4424,Z498,Z498⟩,⟨Z1273,Z5601,Z1273,Z1273⟩,⟨(R Z2212 u44 44),Z6588,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,(R Z7275 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z696,Z4783,Z696,Z696⟩,⟨(R u90 Z1434 90),(R (R Z5833 u48 48) u112 112),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2527 113),(R (R Z6779 u68 68) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,Z7466,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3683,(R Z7644 u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z967,Z5062,Z967,Z967⟩,⟨(R u36 Z1822 36),Z6136,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2815 63),(R Z6932 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4036 u48 48) u112 112),Z7793,(R u79 Z335 79)⟩,⟨(R u22 Z1101 22),(R (R Z5264 u48 48) u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2040,(R Z6410 u98 98),Z2040,Z2040⟩,⟨(R u90 Z3010 90),(R (R Z7125 u94 94) u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4538 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R Z5659 u48 48) u112 112),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6696,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3211,(R Z7340 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z727 15),Z4857,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1491,Z5887,Z1491,Z1491⟩,⟨(R u49 Z2543 49),(R (R Z6799 u68 68) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,(R Z7504 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3767,(R Z7685 u116 116),(R u36 Z159 36)⟩,⟨Z984,Z5135,Z984,Z984⟩,⟨Z1912,Z6210,Z1912,Z1912⟩,⟨Z2878,(R Z6968 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4142,(R Z7852 u116 116),(R (R Z402 u68 68) u88 88)⟩,⟨Z1181,(R (R Z5308 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2107,Z6488,Z2107,Z2107⟩,⟨(R u127 Z3063 127),(R Z7192 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4676,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1376,(R Z5722 u102 102),Z1376,Z1376⟩,⟨Z2347,(R Z6719 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R Z7399 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4926,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1516,(R Z5984 u68 68),Z1516,Z1516⟩,⟨(R u49 Z2607 49),(R Z6827 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3493,(R (R Z7523 u88 88) u98 98),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R Z7551 u88 88),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5001,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1655 u94 94),(R Z6028 u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2727 113),(R Z6849 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R (R Z7730 u94 94) u116 116),(R u65 Z239 65)⟩,⟨Z1064,Z5190,Z1064,Z1064⟩,⟨Z1940,(R Z6309 u98 98),Z1940,Z1940⟩,⟨(R u113 Z2943 113),Z7014,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z480 u26 26),Z4232,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1202,(R (R Z5490 u48 48) u112 112),Z1202,Z1202⟩,⟨Z2156,(R Z6544 u98 98),Z2156,Z2156⟩,⟨(R u63 Z3127 63),(R Z7241 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,Z4757,Z671,Z671⟩,⟨(R Z1420 u26 26),(R (R (R Z5803 u48 48) u102 102) u112 112),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6753 u68 68) u94 94),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3268 63),(R (R Z7441 u94 94) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R Z7602 u116 116),(R u1 Z36 1)⟩,⟨Z937,(R (R Z5038 u48 48) u112 112),Z937,Z937⟩,⟨(R u36 Z1770 36),Z6102,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u22 Z2773 22),(R Z6887 u88 88),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z300,Z3881,(R Z7757 u98 98),Z300⟩,⟨(R u22 Z1086 22),Z5245,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2016,(R (R Z6362 u88 88) u98 98),Z2016,Z2016⟩,⟨Z2992,(R Z7088 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z503,(R (R Z4454 u48 48) u112 112),Z503,Z503⟩,⟨(R u90 Z1316 90),Z5607,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2219 108),Z6604,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3188,Z7292,Z3188,Z3188⟩⟩,⟨⟨Z706,(R (R Z4809 u48 48) u112 112),Z706,Z706⟩,⟨Z1438,Z5845,Z1438,Z1438⟩,⟨(R u113 Z2531 113),(R Z6784 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,Z7485,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3704,(R (R Z7649 u98 98) u116 116),(R u1 Z100 1)⟩,⟨Z972,Z5071,Z972,Z972⟩,⟨(R u36 Z1830 36),(R Z6160 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2840 127),(R Z6943 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4064,Z7801,(R u79 Z344 79)⟩,⟨Z1135,(R Z5278 u102 102),Z1135,Z1135⟩,⟨(R u36 Z2049 36),Z6436,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3024 63),Z7146,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4596 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1343,(R Z5673 u102 102),Z1343,Z1343⟩,⟨Z2300,(R Z6703 u116 116),Z2300,Z2300⟩,⟨Z3220,(R Z7351 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z735 15),(R Z4873 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1495 u94 94),(R Z5954 u68 68),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2547 49),(R (R Z6805 u68 68) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R Z7510 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z194,Z3774,(R (R Z7691 u94 94) u98 98),Z194⟩,⟨Z988,Z5141,Z988,Z988⟩,⟨(R Z1920 u102 102),(R Z6224 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2883,Z6980,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z414 1),Z4168,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u22 Z1186 22),Z5312,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2115,(R Z6499 u94 94),Z2115,Z2115⟩,⟨Z3075,Z7200,Z3075,Z3075⟩⟩,⟨⟨(R u108 Z610 108),Z4708,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1388,(R (R Z5734 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2355,(R Z6723 u68 68),Z2355,Z2355⟩,⟨(R u127 Z3250 127),(R Z7403 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4934,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5988 u68 68) u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z6831 u68 68) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3508,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z7556 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5009,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6046 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6854 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3862,(R Z7734 u98 98),(R u22 Z261 22)⟩,⟨(R Z1072 u86 86),(R Z5213 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1944,Z6326,Z1944,Z1944⟩,⟨(R u113 Z2955 113),(R Z7031 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4240 u48 48) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1257 u26 26),(R (R Z5503 u48 48) u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2168,(R (R Z6558 u98 98) u116 116),Z2168,Z2168⟩,⟨(R u127 Z3152 127),(R Z7248 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z683,Z4766,Z683,Z683⟩,⟨(R u90 Z1424 90),(R (R (R Z5812 u48 48) u102 102) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6761 u68 68) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7445 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R (R Z7633 u94 94) u98 98),(R u1 Z40 1)⟩,⟨Z950,Z5050,Z950,Z950⟩,⟨Z1811,(R Z6114 u88 88),Z1811,Z1811⟩,⟨(R Z2800 u102 102),(R Z6906 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R (R Z7767 u98 98) u116 116),(R u15 Z309 15)⟩,⟨(R u22 Z1090 22),(R (R Z5254 u48 48) u112 112),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2028,(R (R Z6390 u88 88) u116 116),Z2028,Z2028⟩,⟨(R u90 Z3001 90),(R Z7093 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z512,Z4466,Z512,Z512⟩,⟨(R u90 Z1323 90),(R (R Z5634 u48 48) u112 112),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2241,Z6628,Z2241,Z2241⟩,⟨Z3196,(R Z7308 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z715,Z4827,Z715,Z715⟩,⟨Z1447,Z5850,Z1447,Z1447⟩,⟨(R u113 Z2535 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,(R (R Z7491 u88 88) u98 98),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7654,(R u65 Z128 65)⟩,⟨Z976,Z5095,Z976,Z976⟩,⟨Z1873,(R Z6178 u88 88),Z1873,Z1873⟩,⟨(R u127 Z2849 127),(R (R Z6949 u88 88) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z374,Z4112,Z7814,Z374⟩,⟨Z1151,(R Z5284 u102 102),Z1151,Z1151⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6452 u94 94),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3045 127),(R Z7174 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z567,Z4628,Z567,Z567⟩,⟨Z1363,Z5692,Z1363,Z1363⟩,⟨Z2321,Z6710,Z2321,Z2321⟩,⟨(R Z3227 u94 94),(R Z7360 u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4899 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u22 Z1502 22),(R Z5962 u68 68),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2551 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R (R Z7514 u88 88) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3823,(R (R Z7696 u94 94) u98 98),(R u1 Z206 1)⟩,⟨Z996,(R Z5158 u102 102),Z996,Z996⟩,⟨Z1926,Z6234,Z1926,Z1926⟩,⟨Z2899,(R (R Z6989 u94 94) u116 116),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4176 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1190,Z5447,Z1190,Z1190⟩,⟨Z2134,(R Z6510 u94 94),Z2134,Z2134⟩,⟨(R Z3094 u44 44),(R Z7206 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4716 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1393,(R (R Z5747 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2365,(R Z6729 u68 68),Z2365,Z2365⟩,⟨(R u127 Z3254 127),(R Z7409 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4955,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5994 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2655 36),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3528,(R (R Z7536 u88 88) u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R (R Z7564 u88 88) u116 116),(R u65 Z27 65)⟩,⟨(R u90 Z904 90),(R Z5024 u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6064 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6867 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z275,Z3868,(R Z7740 u98 98),Z275⟩,⟨(R u22 Z1078 22),Z5220,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1977,Z6342,Z1977,Z1977⟩,⟨Z2965,(R Z7058 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z492,Z4320,Z492,Z492⟩,⟨(R u90 Z1264 90),Z5587,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2178 108),(R Z6564 u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3163 127),(R Z7262 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,(R Z4775 u102 102),Z691,Z691⟩,⟨Z1430,(R (R Z5819 u48 48) u112 112),Z1430,Z1430⟩,⟨(R u49 Z2511 49),(R Z6767 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3297 127),(R Z7452 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R Z7639 u94 94),(R u1 Z45 1)⟩,⟨Z961,Z5054,Z961,Z961⟩,⟨(R Z1815 u100 100),(R Z6126 u94 94),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6918 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z4000,(R Z7773 u116 116),(R u15 Z320 15)⟩,⟨(R u22 Z1094 22),(R Z5259 u102 102),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2033,(R Z6398 u88 88),Z2033,Z2033⟩,⟨(R u90 Z3006 90),Z7116,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4500 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1330 90),(R (R Z5648 u48 48) u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2284 108),(R Z6664 u116 116),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3202,(R (R Z7317 u88 88) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4845 u48 48) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1465,(R (R Z5869 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u113 Z2539 113),(R (R Z6794 u68 68) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3412,(R Z7500 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3741,Z7665,(R u36 Z148 36)⟩,⟨Z980,Z5127,Z980,Z980⟩,⟨Z1891,(R Z6192 u94 94),Z1891,Z1891⟩,⟨Z2859,(R Z6955 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z379,Z4130,(R Z7830 u116 116),Z379⟩,⟨(R Z1176 u88 88),Z5297,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R Z7185 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4657 u48 48) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1369,Z5706,Z1369,Z1369⟩,⟨Z2342,(R Z6715 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3233 63),Z7382,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4914,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u22 Z1509 22),(R Z5972 u68 68),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6820 u68 68),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3464,(R (R (R Z7519 u88 88) u94 94) u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3829,(R Z7708 u94 94),(R u65 Z221 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R Z5174 u48 48) u112 112),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z1930,Z6280,Z1930,Z1930⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6994 u98 98),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4188,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u22 Z1194 22),Z5457,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2142,(R (R Z6524 u94 94) u116 116),Z2142,Z2142⟩,⟨(R u108 Z3100 108),(R Z7211 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4734,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1401,Z5751,Z1401,Z1401⟩,⟨Z2380,(R (R Z6738 u68 68) u98 98),Z2380,Z2380⟩,⟨(R u127 Z3258 127),(R Z7420 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4982 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1617,(R Z6006 u68 68),Z1617,Z1617⟩,⟨(R u36 Z2667 36),(R (R Z6840 u68 68) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3538,(R Z7542 u88 88),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R Z7548 u88 88),(R u1 Z5 1)⟩,⟨(R Z810 u112 112),Z4991,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1631,(R (R Z6020 u68 68) u116 116),Z1631,Z1631⟩,⟨(R u49 Z2707 49),(R (R Z6846 u68 68) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R (R Z7720 u94 94) u116 116),(R u65 Z233 65)⟩,⟨(R u22 Z1025 22),(R (R Z5187 u48 48) u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1935,Z6302,Z1935,Z1935⟩,⟨(R u49 Z2930 49),Z7009,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z455,Z4210,Z455,Z455⟩,⟨Z1199,(R Z5475 u102 102),Z1199,Z1199⟩,⟨Z2153,(R Z6534 u98 98),Z2153,Z2153⟩,⟨(R Z3119 u116 116),Z7236,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z658 79),Z4749,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1412,(R (R (R Z5798 u48 48) u102 102) u112 112),Z1412,Z1412⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6749 u68 68),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3264,(R (R Z7434 u94 94) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R Z7590 u98 98),(R u65 Z32 65)⟩,⟨Z922,(R (R Z5032 u48 48) u112 112),Z922,Z922⟩,⟨Z1729,Z6094,Z1729,Z1729⟩,⟨Z2767,(R (R Z6881 u68 68) u116 116),Z2767,Z2767⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3877,(R Z7747 u98 98),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1083 22),Z5241,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2007,(R Z6356 u88 88),Z2007,Z2007⟩,⟨(R Z2989 u26 26),(R Z7083 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z499 90),Z4440,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1274,(R (R Z5604 u48 48) u112 112),Z1274,Z1274⟩,⟨(R Z2214 u44 44),(R Z6590 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,Z7276,Z3177,Z3177⟩⟩,⟨⟨Z697,Z4801,Z697,Z697⟩,⟨(R u90 Z1435 90),(R (R Z5839 u48 48) u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2528 113),(R Z6780 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z7471 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3697,(R Z7645 u98 98),Z88⟩,⟨Z969,(R Z5064 u102 102),Z969,Z969⟩,⟨(R u36 Z1824 36),Z6140,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2826 63),(R Z6935 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4050,(R Z7794 u116 116),(R u79 Z340 79)⟩,⟨(R u22 Z1102 22),Z5265,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u36 Z2042 36),(R Z6412 u98 98),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u90 Z3011 90),(R Z7129 u98 98),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4540 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5660,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6698,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3214,Z7341,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z728 15),Z4858,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1492,Z5895,Z1492,Z1492⟩,⟨(R u49 Z2544 49),(R (R Z6802 u68 68) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,(R Z7506 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3769,(R (R Z7688 u94 94) u98 98),(R u36 Z160 36)⟩,⟨Z985,Z5136,Z985,Z985⟩,⟨Z1913,Z6218,Z1913,Z1913⟩,⟨Z2880,(R Z6972 u98 98),Z2880,Z2880⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4144,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u22 Z1183 22),(R (R Z5309 u48 48) u112 112),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2108,Z6490,Z2108,Z2108⟩,⟨Z3068,Z7193,Z3068,Z3068⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4680 u48 48) u112 112),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1381,(R Z5723 u102 102),Z1381,Z1381⟩,⟨Z2348,(R (R Z6720 u68 68) u94 94),Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R (R Z7400 u88 88) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4928 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u22 Z1520 22),(R (R Z5985 u68 68) u94 94),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2610 49),(R Z6828 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,(R (R Z7524 u88 88) u98 98),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z7553 u88 88),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5003 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1656 u88 88) u94 94),Z6030,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2731 113),(R Z6850 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,Z3858,(R (R Z7731 u94 94) u116 116),Z247⟩,⟨Z1069,Z5191,Z1069,Z1069⟩,⟨Z1941,(R Z6310 u98 98),Z1941,Z1941⟩,⟨(R u113 Z2946 113),Z7015,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z481,(R (R Z4237 u48 48) u112 112),Z481,Z481⟩,⟨Z1235,Z5492,Z1235,Z1235⟩,⟨(R u108 Z2163 108),(R Z6548 u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3128 63),(R (R Z7245 u94 94) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z676,Z4761,Z676,Z676⟩,⟨(R u90 Z1421 90),(R (R (R Z5807 u48 48) u102 102) u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2401,(R (R Z6754 u68 68) u98 98),Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z7442 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R Z7615 u116 116),(R u1 Z37 1)⟩,⟨Z940,Z5040,Z940,Z940⟩,⟨(R u36 Z1773 36),Z6108,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2774,(R Z6898 u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u15 Z302 15),Z3882,(R Z7764 u98 98),(R u15 Z302 15)⟩,⟨(R u22 Z1087 22),Z5246,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2024,(R (R Z6364 u88 88) u98 98),Z2024,Z2024⟩,⟨(R u90 Z2995 90),(R Z7089 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4456 u48 48) u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1317 90),(R Z5618 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2223 108),Z6608,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3190,(R Z7297 u98 98),Z3190,Z3190⟩⟩,⟨⟨Z708,Z4810,Z708,Z708⟩,⟨Z1439,(R (R Z5847 u48 48) u112 112),Z1439,Z1439⟩,⟨(R u113 Z2532 113),(R Z6785 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,(R Z7486 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,(R Z7650 u98 98),(R u1 Z104 1)⟩,⟨Z973,Z5072,Z973,Z973⟩,⟨(R u36 Z1831 36),Z6164,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2841 127),Z6944,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4072,Z7804,(R u79 Z346 79)⟩,⟨Z1136,(R (R (R Z5281 u48 48) u102 102) u112 112),Z1136,Z1136⟩,⟨Z2066,(R Z6438 u116 116),Z2066,Z2066⟩,⟨(R u63 Z3025 63),Z7148,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4608 u48 48) u102 102) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1355,(R Z5678 u102 102),Z1355,Z1355⟩,⟨Z2312,(R Z6704 u116 116),Z2312,Z2312⟩,⟨Z3224,(R Z7353 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z741 15),(R Z4874 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1496 u94 94),(R Z5956 u68 68),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2548 49),(R (R Z6807 u68 68) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R Z7511 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3794,(R (R Z7693 u94 94) u98 98),(R u1 Z195 1)⟩,⟨Z989,(R (R Z5144 u48 48) u112 112),Z989,Z989⟩,⟨(R Z1922 u102 102),Z6226,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2884,(R (R Z6982 u94 94) u98 98),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z415 1),Z4169,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1187,Z5432,Z1187,Z1187⟩,⟨Z2130,(R Z6503 u94 94),Z2130,Z2130⟩,⟨Z3082,(R Z7203 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4710 u48 48) u112 112),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1389,Z5736,Z1389,Z1389⟩,⟨Z2356,(R Z6724 u68 68),Z2356,Z2356⟩,⟨(R u127 Z3251 127),(R Z7404 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4935,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5990 u68 68) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6832 u68 68) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3510,(R (R Z7529 u88 88) u98 98),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R (R Z7561 u88 88) u116 116),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5010,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6054,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6855 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z262,Z3863,(R Z7737 u98 98),Z262⟩,⟨(R Z1074 u86 86),Z5214,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1946,Z6334,Z1946,Z1946⟩,⟨(R u113 Z2956 113),Z7032,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z486,Z4242,Z486,Z486⟩,⟨(R Z1259 u26 26),(R (R Z5504 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2169,(R (R Z6559 u98 98) u116 116),Z2169,Z2169⟩,⟨(R u127 Z3153 127),(R Z7250 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,Z4767,Z688,Z688⟩,⟨Z1425,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6762 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7446 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7634 u94 94),(R u1 Z42 1)⟩,⟨Z951,(R (R Z5051 u48 48) u112 112),Z951,Z951⟩,⟨(R Z1812 u100 100),(R Z6116 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2801 u86 86),(R Z6907 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z314 15),Z3976,(R Z7768 u98 98),(R u15 Z314 15)⟩,⟨(R u22 Z1091 22),Z5255,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2029,(R (R Z6392 u88 88) u116 116),Z2029,Z2029⟩,⟨Z3002,(R Z7094 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z518 15),Z4468,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1324 90),Z5636,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2271 108),(R Z6644 u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3197,(R (R Z7309 u88 88) u94 94),Z3197,Z3197⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4834 u48 48) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1452,(R (R Z5853 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2536 113),(R Z6791 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,(R Z7494 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,(R Z7657 u116 116),(R u65 Z129 65)⟩,⟨Z977,(R (R Z5098 u48 48) u112 112),Z977,Z977⟩,⟨Z1879,Z6182,Z1879,Z1879⟩,⟨(R u127 Z2850 127),(R Z6950 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z376,Z4118,(R Z7815 u116 116),Z376⟩,⟨Z1167,(R (R Z5294 u48 48) u112 112),Z1167,Z1167⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6456 u98 98),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3049 127),Z7176,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z576,(R (R Z4634 u48 48) u112 112),Z576,Z576⟩,⟨Z1364,(R (R Z5702 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2326,Z6712,Z2326,Z2326⟩,⟨(R Z3228 u94 94),(R Z7361 u98 98),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4900 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1503,(R Z5964 u68 68),Z1503,Z1503⟩,⟨(R u113 Z2572 113),(R Z6816 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,(R (R Z7515 u88 88) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3826,(R Z7698 u94 94),(R u1 Z207 1)⟩,⟨Z998,(R (R (R Z5161 u48 48) u102 102) u112 112),Z998,Z998⟩,⟨Z1927,(R Z6238 u88 88),Z1927,Z1927⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6990 u94 94),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4178,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1191,(R (R Z5450 u48 48) u112 112),Z1191,Z1191⟩,⟨Z2135,(R Z6518 u94 94),Z2135,Z2135⟩,⟨(R Z3095 u44 44),(R Z7207 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4718 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1394,(R (R Z5748 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2366,(R Z6730 u68 68),Z2366,Z2366⟩,⟨(R u127 Z3255 127),(R Z7410 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4962 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5996 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2664 36),(R (R Z6837 u68 68) u94 94),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3530,(R Z7537 u88 88),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R (R Z7565 u88 88) u116 116),(R u65 Z28 65)⟩,⟨(R u90 Z905 90),(R (R (R Z5025 u48 48) u102 102) u112 112),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6078,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,(R Z6872 u68 68),Z2750,Z2750⟩⟩,⟨⟨Z284,Z3873,(R Z7741 u98 98),Z284⟩,⟨(R u22 Z1079 22),Z5221,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2001,Z6346,Z2001,Z2001⟩,⟨Z2977,Z7062,Z2977,Z2977⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4354 u48 48) u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1265 90),(R (R Z5594 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2181,(R Z6566 u98 98),Z2181,Z2181⟩,⟨(R u127 Z3164 127),Z7263,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,(R (R Z4780 u48 48) u112 112),Z693,Z693⟩,⟨(R u90 Z1431 90),(R (R Z5824 u48 48) u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2524 49),(R (R Z6768 u68 68) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),Z7454,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R (R Z7640 u94 94) u116 116),(R u65 Z66 65)⟩,⟨Z964,Z5056,Z964,Z964⟩,⟨Z1817,(R Z6128 u94 94),Z1817,Z1817⟩,⟨(R (R Z2805 u86 86) u102 102),Z6920,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z328 79),Z4002,Z7775,(R u79 Z328 79)⟩,⟨(R u22 Z1095 22),Z5260,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2034,(R Z6400 u88 88),Z2034,Z2034⟩,⟨(R u90 Z3007 90),Z7117,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4510,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1334 90),(R (R Z5649 u48 48) u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6670,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3203,(R Z7332 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R Z722 u94 94),(R Z4850 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1470,(R (R Z5870 u48 48) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2540 113),(R (R (R Z6795 u68 68) u88 88) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R (R Z7501 u88 88) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3756,(R Z7670 u116 116),(R u36 Z150 36)⟩,⟨Z981,(R Z5129 u102 102),Z981,Z981⟩,⟨Z1894,(R Z6194 u98 98),Z1894,Z1894⟩,⟨Z2871,(R (R Z6956 u88 88) u116 116),Z2871,Z2871⟩⟩,⟨⟨Z383,Z4132,Z7838,Z383⟩,⟨(R Z1177 u88 88),(R (R Z5299 u48 48) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2084,Z6480,Z2084,Z2084⟩,⟨(R u127 Z3057 127),Z7186,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4659 u48 48) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1370,Z5707,Z1370,Z1370⟩,⟨Z2343,(R Z6716 u68 68),Z2343,Z2343⟩,⟨(R u63 Z3234 63),Z7387,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4917 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1510,(R (R Z5974 u68 68) u88 88),Z1510,Z1510⟩,⟨Z2594,(R Z6822 u68 68),Z2594,Z2594⟩,⟨Z3465,(R (R Z7520 u88 88) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3830,(R (R Z7709 u94 94) u116 116),(R u65 Z225 65)⟩,⟨(R (R Z1020 u68 68) u116 116),Z5175,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z1931,(R Z6284 u116 116),Z1931,Z1931⟩,⟨Z2912,(R Z6997 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),Z4196,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u22 Z1195 22),(R (R Z5460 u48 48) u112 112),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2143,(R Z6526 u94 94),Z2143,Z2143⟩,⟨(R u108 Z3107 108),(R (R Z7212 u88 88) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4736,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1402,Z5752,Z1402,Z1402⟩,⟨Z2381,(R Z6742 u68 68),Z2381,Z2381⟩,⟨(R u127 Z3259 127),(R Z7423 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4984,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1627,(R Z6008 u68 68),Z1627,Z1627⟩,⟨Z2669,(R (R Z6841 u68 68) u98 98),Z2669,Z2669⟩,⟨Z3539,(R (R Z7543 u88 88) u116 116),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3561,(R (R Z7549 u88 88) u116 116),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4997,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6024 u68 68),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2717 49),(R (R Z6847 u68 68) u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3848,(R (R Z7727 u94 94) u116 116),(R u65 Z237 65)⟩,⟨(R u22 Z1027 22),(R (R Z5188 u48 48) u112 112),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1936,(R Z6306 u94 94),Z1936,Z1936⟩,⟨(R u49 Z2932 49),Z7010,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,Z4212,Z459,Z459⟩,⟨Z1200,(R (R (R Z5477 u48 48) u102 102) u112 112),Z1200,Z1200⟩,⟨Z2154,(R Z6536 u98 98),Z2154,Z2154⟩,⟨(R u63 Z3125 63),(R (R Z7238 u94 94) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4751,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1413,(R Z5800 u102 102),Z1413,Z1413⟩,⟨(R Z2397 u112 112),(R (R Z6750 u68 68) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3265 63),(R Z7435 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R (R Z7594 u98 98) u116 116),(R u65 Z34 65)⟩,⟨Z934,Z5035,Z934,Z934⟩,⟨Z1730,Z6096,Z1730,Z1730⟩,⟨(R u22 Z2768 22),(R (R Z6882 u68 68) u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3879,(R (R Z7751 u98 98) u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1084 22),(R (R Z5243 u48 48) u112 112),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2009,(R (R Z6358 u88 88) u94 94),Z2009,Z2009⟩,⟨(R Z2990 u26 26),(R (R Z7084 u88 88) u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z501 90),Z4448,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1280,Z5605,Z1280,Z1280⟩,⟨(R u108 Z2217 108),(R Z6592 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3182,Z7288,Z3182,Z3182⟩⟩,⟨⟨Z702,Z4802,Z702,Z702⟩,⟨(R u90 Z1436 90),(R (R Z5843 u48 48) u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2529 113),(R (R Z6782 u68 68) u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,Z7472,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,(R Z7646 u98 98),(R u1 Z91 1)⟩,⟨Z970,(R (R Z5069 u48 48) u112 112),Z970,Z970⟩,⟨(R u36 Z1825 36),Z6148,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2834 127),(R Z6936 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4052,(R Z7795 u116 116),(R u79 Z341 79)⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨(R u36 Z2043 36),Z6426,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z3012,(R Z7135 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z551 79),Z4544,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R u90 Z1340 90) u94 94),Z5661,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6700,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3215,(R (R Z7343 u94 94) u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z731 15),(R Z4869 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1493,(R Z5942 u116 116),Z1493,Z1493⟩,⟨(R u49 Z2545 49),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,(R Z7508 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3771,(R (R Z7689 u94 94) u98 98),(R u36 Z161 36)⟩,⟨Z986,Z5137,Z986,Z986⟩,⟨(R Z1918 u102 102),Z6220,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2881,Z6974,Z2881,Z2881⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4146,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u22 Z1184 22),Z5310,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2110,(R (R Z6494 u94 94) u98 98),Z2110,Z2110⟩,⟨Z3071,Z7195,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z604 108),Z4692,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1382,(R Z5724 u102 102),Z1382,Z1382⟩,⟨Z2353,(R (R Z6721 u68 68) u98 98),Z2353,Z2353⟩,⟨(R u127 Z3248 127),(R (R Z7401 u88 88) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4930,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1553,(R (R Z5986 u68 68) u94 94),Z1553,Z1553⟩,⟨(R u113 Z2632 113),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R (R Z7525 u88 88) u98 98),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R (R Z7554 u88 88) u116 116),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5007,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1657 u88 88),Z6032,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2732 113),(R Z6852 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z256,Z3860,(R Z7732 u94 94),Z256⟩,⟨(R Z1070 u86 86),Z5192,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1942,(R Z6311 u98 98),Z1942,Z1942⟩,⟨(R u113 Z2952 113),(R Z7019 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4238 u48 48) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1247,Z5494,Z1247,Z1247⟩,⟨(R u108 Z2165 108),(R Z6554 u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3140 63),(R Z7246 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z677,(R (R Z4764 u48 48) u112 112),Z677,Z677⟩,⟨(R u90 Z1422 90),(R Z5810 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6755 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7443 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,Z7629,(R u1 Z38 1)⟩,⟨Z948,Z5041,Z948,Z948⟩,⟨Z1808,Z6110,Z1808,Z1808⟩,⟨Z2781,Z6902,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z305 15),Z3883,(R Z7765 u98 98),(R u15 Z305 15)⟩,⟨(R u22 Z1088 22),Z5247,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2025,(R Z6378 u88 88),Z2025,Z2025⟩,⟨Z2997,(R Z7091 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u90 Z505 90),Z4460,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1318 90),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2224 108),Z6616,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3194,Z7298,Z3194,Z3194⟩⟩,⟨⟨Z710,Z4811,Z710,Z710⟩,⟨Z1440,(R (R Z5848 u48 48) u112 112),Z1440,Z1440⟩,⟨(R u113 Z2533 113),(R Z6786 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,(R Z7487 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R Z7651 u98 98),(R u65 Z126 65)⟩,⟨Z974,Z5090,Z974,Z974⟩,⟨(R u36 Z1834 36),Z6168,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2846 127),(R Z6947 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z349,Z4092,Z7807,Z349⟩,⟨Z1141,(R Z5282 u102 102),Z1141,Z1141⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6440 u116 116),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3036 63),Z7151,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z562,(R Z4617 u102 102),Z562,Z562⟩,⟨Z1356,(R Z5679 u102 102),Z1356,Z1356⟩,⟨Z2318,(R Z6706 u116 116),Z2318,Z2318⟩,⟨(R Z3225 u94 94),(R Z7356 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4879 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1497 u94 94),(R Z5958 u68 68),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2549 49),(R (R Z6808 u68 68) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,(R (R (R Z7512 u88 88) u94 94) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3797,(R (R (R Z7694 u94 94) u98 98) u116 116),(R u1 Z200 1)⟩,⟨Z990,Z5145,Z990,Z990⟩,⟨Z1923,Z6228,Z1923,Z1923⟩,⟨Z2885,(R Z6984 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z423 1),Z4172,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1188,(R (R Z5439 u48 48) u112 112),Z1188,Z1188⟩,⟨Z2131,(R Z6504 u94 94),Z2131,Z2131⟩,⟨Z3086,(R (R Z7204 u88 88) u94 94),Z3086,Z3086⟩⟩,⟨⟨Z618,(R (R Z4711 u48 48) u112 112),Z618,Z618⟩,⟨Z1390,Z5737,Z1390,Z1390⟩,⟨Z2357,(R Z6727 u68 68),Z2357,Z2357⟩,⟨(R u127 Z3252 127),(R Z7407 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4936,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5991 u68 68) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z6833 u68 68) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3512,(R (R Z7530 u88 88) u98 98),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7562 u88 88),(R u65 Z25 65)⟩,⟨Z864,Z5011,Z864,Z864⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6058 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6861 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3864,(R (R Z7738 u98 98) u116 116),(R u22 Z263 22)⟩,⟨Z1075,(R (R Z5218 u48 48) u112 112),Z1075,Z1075⟩,⟨Z1948,(R Z6338 u116 116),Z1948,Z1948⟩,⟨(R u113 Z2958 113),(R Z7034 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4244,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1260 u26 26),(R (R Z5505 u48 48) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2174 108),(R (R Z6560 u98 98) u116 116),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3154 127),(R (R Z7254 u98 98) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,Z4769,Z689,Z689⟩,⟨Z1428,(R Z5814 u102 102),Z1428,Z1428⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6764 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),(R (R Z7450 u98 98) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R Z7635 u94 94),(R u1 Z43 1)⟩,⟨Z952,(R (R Z5052 u48 48) u112 112),Z952,Z952⟩,⟨(R Z1813 u100 100),Z6118,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6914 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3984,Z7769,(R u15 Z315 15)⟩,⟨(R u22 Z1092 22),Z5256,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2030,(R Z6394 u88 88),Z2030,Z2030⟩,⟨Z3003,(R Z7108 u98 98),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z519 15),Z4470,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1328 90),(R (R Z5639 u48 48) u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2272 108),Z6658,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3200,(R (R Z7310 u88 88) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z719,Z4836,Z719,Z719⟩,⟨Z1453,(R (R Z5857 u48 48) u112 112),Z1453,Z1453⟩,⟨(R u113 Z2537 113),(R Z6792 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R Z7497 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,Z7659,(R u65 Z130 65)⟩,⟨Z978,Z5099,Z978,Z978⟩,⟨Z1880,Z6186,Z1880,Z1880⟩,⟨(R u127 Z2852 127),(R Z6951 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z377,Z4122,Z7817,Z377⟩,⟨Z1168,Z5295,Z1168,Z1168⟩,⟨(R (R Z2081 u100 100) u112 112),Z6464,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3050 127),(R Z7177 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z579,(R (R Z4636 u48 48) u112 112),Z579,Z579⟩,⟨Z1366,(R (R Z5703 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2327,(R Z6713 u68 68),Z2327,Z2327⟩,⟨(R Z3229 u94 94),(R Z7367 u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z746 79),Z4902,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1504,(R Z5968 u68 68),Z1504,Z1504⟩,⟨(R u113 Z2574 113),(R (R Z6818 u68 68) u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3462,(R (R Z7516 u88 88) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3827,(R (R Z7702 u94 94) u116 116),(R u1 Z213 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z5164 u102 102),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1928,(R Z6250 u94 94),Z1928,Z1928⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6992 u98 98),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4182,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1192,Z5453,Z1192,Z1192⟩,⟨Z2136,(R Z6520 u94 94),Z2136,Z2136⟩,⟨(R Z3096 u44 44),(R Z7208 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4720 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1399,(R (R Z5749 u48 48) u112 112),Z1399,Z1399⟩,⟨Z2367,(R (R Z6734 u68 68) u88 88),Z2367,Z2367⟩,⟨(R u127 Z3256 127),(R Z7413 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4963,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6000 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,(R (R Z6838 u68 68) u94 94),Z2665,Z2665⟩,⟨Z3531,(R Z7539 u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7566 u88 88),(R u65 Z29 65)⟩,⟨(R u90 Z910 90),(R Z5027 u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6086,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,(R Z6873 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R Z294 u86 86),Z3874,(R Z7742 u98 98),(R Z294 u86 86)⟩,⟨(R u22 Z1080 22),Z5236,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2002,Z6348,Z2002,Z2002⟩,⟨Z2986,Z7067,Z2986,Z2986⟩⟩,⟨⟨Z496,(R (R Z4356 u48 48) u112 112),Z496,Z496⟩,⟨(R u90 Z1267 90),Z5597,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2187 u98 98),(R Z6568 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3165 127),Z7268,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,Z4781,Z694,Z694⟩,⟨(R u90 Z1432 90),(R (R Z5828 u48 48) u112 112),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2525 113),(R (R Z6776 u68 68) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u112 112),(R Z7458 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R Z7641 u94 94),(R u65 Z67 65)⟩,⟨Z965,Z5058,Z965,Z965⟩,⟨(R u36 Z1819 36),(R Z6130 u98 98),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2806,(R Z6929 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),Z4004,(R Z7779 u116 116),(R u79 Z331 79)⟩,⟨(R u22 Z1096 22),Z5261,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u36 Z2036 36),Z6402,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3008,(R (R Z7118 u94 94) u98 98),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z543 79),Z4512,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5654 u102 102),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6672,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3208,(R Z7333 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4855 u48 48) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1471,(R (R Z5871 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2541,(R (R (R Z6796 u68 68) u88 88) u98 98),Z2541,Z2541⟩,⟨Z3418,(R (R Z7502 u88 88) u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3763,Z7677,(R u36 Z156 36)⟩,⟨Z982,Z5131,Z982,Z982⟩,⟨Z1896,(R Z6196 u98 98),Z1896,Z1896⟩,⟨Z2872,(R Z6957 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z394,Z4138,Z7839,Z394⟩,⟨(R Z1179 u88 88),(R (R Z5303 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2095,(R Z6482 u116 116),Z2095,Z2095⟩,⟨(R u127 Z3061 127),(R Z7188 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4660 u48 48) u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1371,(R Z5718 u102 102),Z1371,Z1371⟩,⟨Z2344,(R (R Z6717 u68 68) u88 88),Z2344,Z2344⟩,⟨(R u63 Z3237 63),Z7394,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4922,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u22 Z1514 22),(R (R Z5976 u68 68) u88 88),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2597 49),(R Z6823 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,(R (R Z7521 u88 88) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3831,(R Z7710 u94 94),(R u65 Z226 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5176,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z1932,Z6286,Z1932,Z1932⟩,⟨(R u49 Z2917 49),(R (R Z6998 u98 98) u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4204,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1196 22),Z5461,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2144,(R Z6528 u94 94),Z2144,Z2144⟩,⟨(R u108 Z3109 108),(R Z7213 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4738,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1403,(R Z5789 u102 102),Z1403,Z1403⟩,⟨Z2384,(R Z6744 u68 68),Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R Z7424 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z4987 u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1628,(R Z6016 u68 68),Z1628,Z1628⟩,⟨Z2700,(R (R Z6842 u68 68) u98 98),Z2700,Z2700⟩,⟨Z3540,(R Z7544 u88 88),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R Z7550 u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5000,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6026 u68 68),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2719 49),(R Z6848 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3849,(R Z7729 u94 94),(R u65 Z238 65)⟩,⟨Z1063,(R (R Z5189 u48 48) u112 112),Z1063,Z1063⟩,⟨Z1937,(R Z6307 u94 94),Z1937,Z1937⟩,⟨(R u113 Z2940 113),Z7012,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z472,Z4224,Z472,Z472⟩,⟨Z1201,(R (R Z5484 u48 48) u112 112),Z1201,Z1201⟩,⟨Z2155,(R Z6540 u98 98),Z2155,Z2155⟩,⟨(R u63 Z3126 63),(R Z7240 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4753,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1414,(R Z5801 u102 102),Z1414,Z1414⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6752 u68 68),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3266 63),(R Z7437 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3618,(R Z7595 u98 98),Z35⟩,⟨Z935,Z5037,Z935,Z935⟩,⟨Z1737,Z6098,Z1737,Z1737⟩,⟨(R u22 Z2769 22),(R Z6883 u68 68),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3880,(R Z7752 u98 98),(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1085 22),Z5244,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2010,(R (R Z6360 u88 88) u94 94),Z2010,Z2010⟩,⟨(R Z2991 u26 26),(R (R Z7085 u88 88) u98 98),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),Z4452,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1287,Z5606,Z1287,Z1287⟩,⟨(R u108 Z2218 108),Z6596,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3184,(R Z7290 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z704,(R Z4804 u102 102),Z704,Z704⟩,⟨Z1437,Z5844,Z1437,Z1437⟩,⟨(R u113 Z2530 113),(R (R Z6783 u68 68) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z7473,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,(R Z7648 u98 98),(R u1 Z92 1)⟩,⟨Z971,Z5070,Z971,Z971⟩,⟨(R u36 Z1828 36),Z6156,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2837 127),Z6937,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4056,(R Z7800 u116 116),(R u79 Z343 79)⟩,⟨Z1130,Z5267,Z1130,Z1130⟩,⟨Z2046,Z6434,Z2046,Z2046⟩,⟨Z3018,Z7137,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),Z4550,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1341,Z5662,Z1341,Z1341⟩,⟨Z2295,(R Z6701 u116 116),Z2295,Z2295⟩,⟨Z3217,(R (R Z7350 u94 94) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4872 u48 48) u102 102) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1494 u94 94),(R Z5943 u116 116),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2546 49),(R (R Z6804 u68 68) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,(R (R Z7509 u88 88) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z162,Z3773,(R (R Z7690 u94 94) u98 98),Z162⟩,⟨Z987,(R Z5139 u102 102),Z987,Z987⟩,⟨(R Z1919 u102 102),(R Z6222 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2882,(R Z6979 u116 116),Z2882,Z2882⟩⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,⟨(R u22 Z1185 22),Z5311,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2112,(R (R Z6496 u94 94) u98 98),Z2112,Z2112⟩,⟨Z3073,(R Z7199 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4696 u48 48) u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1383,(R (R Z5728 u48 48) u112 112),Z1383,Z1383⟩,⟨Z2354,(R Z6722 u68 68),Z2354,Z2354⟩,⟨(R u127 Z3249 127),(R Z7402 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4933 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5987 u68 68) u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6830 u68 68) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,(R (R Z7527 u88 88) u98 98),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R Z7555 u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5008 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1659,Z6034,Z1659,Z1659⟩,⟨(R u113 Z2733 113),(R (R Z6853 u68 68) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3861,(R Z7733 u98 98),(R u22 Z259 22)⟩,⟨(R Z1071 u86 86),Z5211,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1943,(R Z6312 u98 98),Z1943,Z1943⟩,⟨(R u113 Z2953 113),Z7020,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4239 u48 48) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1248,(R (R Z5499 u48 48) u112 112),Z1248,Z1248⟩,⟨(R u108 Z2166 108),(R Z6556 u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3151 127),(R Z7247 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z678,Z4765,Z678,Z678⟩,⟨(R u90 Z1423 90),(R (R (R Z5811 u48 48) u102 102) u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6757 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7444 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R Z7630 u116 116),(R u1 Z39 1)⟩,⟨Z949,(R (R Z5047 u48 48) u112 112),Z949,Z949⟩,⟨Z1809,Z6112,Z1809,Z1809⟩,⟨Z2790,(R Z6903 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z308 15),Z3884,(R (R Z7766 u98 98) u116 116),(R u15 Z308 15)⟩,⟨(R u22 Z1089 22),Z5251,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2027,(R Z6386 u88 88),Z2027,Z2027⟩,⟨(R u90 Z2998 90),(R (R Z7092 u88 88) u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z507,Z4464,Z507,Z507⟩,⟨(R u90 Z1322 90),(R Z5623 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2225 108),(R Z6620 u116 116),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3195,Z7305,Z3195,Z3195⟩⟩,⟨⟨Z712,Z4812,Z712,Z712⟩,⟨Z1445,(R (R Z5849 u48 48) u112 112),Z1445,Z1445⟩,⟨(R u113 Z2534 113),(R Z6789 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3366,(R Z7489 u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,Z7653,(R u65 Z127 65)⟩,⟨Z975,Z5091,Z975,Z975⟩,⟨(R u36 Z1837 36),Z6174,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2847 127),(R (R Z6948 u88 88) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z353,(R (R Z4108 u48 48) u112 112),Z7813,Z353⟩,⟨Z1150,(R Z5283 u102 102),Z1150,Z1150⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6450 u94 94),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3037 63),(R Z7167 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z565,(R Z4620 u102 102),Z565,Z565⟩,⟨Z1362,(R (R Z5689 u48 48) u112 112),Z1362,Z1362⟩,⟨Z2319,(R Z6708 u116 116),Z2319,Z2319⟩,⟨(R Z3226 u94 94),(R (R Z7359 u98 98) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4898 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1499,(R Z5960 u68 68),Z1499,Z1499⟩,⟨(R u49 Z2550 49),(R Z6811 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R (R Z7513 u88 88) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3813,(R (R Z7695 u94 94) u98 98),(R u1 Z201 1)⟩,⟨Z995,Z5146,Z995,Z995⟩,⟨Z1925,Z6230,Z1925,Z1925⟩,⟨Z2888,(R Z6985 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4174 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1189,Z5443,Z1189,Z1189⟩,⟨Z2133,(R Z6507 u94 94),Z2133,Z2133⟩,⟨(R Z3092 u44 44),(R (R Z7205 u88 88) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4712 u48 48) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1392,(R (R Z5743 u48 48) u112 112),Z1392,Z1392⟩,⟨Z2358,(R (R Z6728 u68 68) u116 116),Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4953,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5992 u68 68) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2645 u116 116),(R (R Z6835 u68 68) u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3514,(R Z7532 u88 88),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7563 u88 88),(R u65 Z26 65)⟩,⟨(R Z888 u26 26),(R Z5022 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6062 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z6866 u68 68) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3866,(R Z7739 u98 98),(R u22 Z267 22)⟩,⟨(R u22 Z1077 22),Z5219,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1950,(R Z6340 u116 116),Z1950,Z1950⟩,⟨Z2961,(R Z7039 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u90 Z491 90),Z4250,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1262 90),Z5507,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2175 108),(R Z6562 u98 98),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3162 127),(R Z7255 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,Z4773,Z690,Z690⟩,⟨Z1429,(R Z5816 u102 102),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6765 u68 68) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7451 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R Z7636 u94 94),(R u1 Z44 1)⟩,⟨Z960,(R (R Z5053 u48 48) u112 112),Z960,Z960⟩,⟨(R Z1814 u100 100),Z6120,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6915,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3992,Z7770,(R u15 Z318 15)⟩,⟨(R u22 Z1093 22),Z5257,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u36 Z2031 36),(R Z6396 u88 88),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u90 Z3004 90),Z7112,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4498 u48 48) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1329 90),(R (R Z5647 u48 48) u112 112),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u108 Z2278 108),(R Z6662 u116 116),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3201,(R Z7313 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z720 u94 94),Z4838,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1464,(R (R Z5865 u48 48) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2538 113),(R (R Z6793 u68 68) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,(R (R Z7498 u88 88) u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3739,Z7663,(R Z139 u68 68)⟩,⟨Z979,Z5120,Z979,Z979⟩,⟨Z1881,(R Z6190 u94 94),Z1881,Z1881⟩,⟨Z2855,(R Z6952 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z378,Z4124,(R Z7820 u116 116),Z378⟩,⟨Z1171,Z5296,Z1171,Z1171⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6470,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3051 127),Z7181,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4644,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1367,(R (R Z5704 u48 48) u112 112),Z1367,Z1367⟩,⟨Z2329,(R Z6714 u68 68),Z2329,Z2329⟩,⟨(R u63 Z3232 63),(R Z7380 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4909,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u22 Z1508 22),(R Z5970 u68 68),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2576 113),(R (R Z6819 u68 68) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3463,(R (R Z7518 u88 88) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z218,Z3828,(R Z7706 u94 94),Z218⟩,⟨(R (R Z1018 u88 88) u116 116),Z5167,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1929,(R Z6256 u98 98),Z1929,Z1929⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6993 u98 98),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4186,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u22 Z1193 22),(R Z5455 u102 102),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2141,(R (R Z6522 u94 94) u116 116),Z2141,Z2141⟩,⟨(R Z3097 u44 44),(R Z7209 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),Z4730,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1400,Z5750,Z1400,Z1400⟩,⟨Z2368,(R (R Z6737 u68 68) u94 94),Z2368,Z2368⟩,⟨(R u127 Z3257 127),Z7414,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z785 79),Z4980,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1606,(R Z6004 u68 68),Z1606,Z1606⟩,⟨(R u36 Z2666 36),(R (R Z6839 u68 68) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3536,(R Z7540 u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3614,(R (R Z7578 u94 94) u98 98),(R u65 Z30 65)⟩,⟨(R Z913 u86 86),(R Z5028 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u36 Z1723 36),Z6088,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u22 Z2757 22),(R Z6879 u68 68),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R Z295 u102 102),Z3875,(R Z7744 u98 98),(R Z295 u102 102)⟩,⟨(R u22 Z1081 22),(R Z5238 u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2004,(R Z6350 u88 88),Z2004,Z2004⟩,⟨(R Z2987 u26 26),(R Z7072 u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z497 90),Z4364,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1268 90),(R Z5599 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2189,Z6572,Z2189,Z2189⟩,⟨(R u127 Z3166 127),Z7270,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,Z4782,Z695,Z695⟩,⟨(R u90 Z1433 90),(R (R Z5832 u48 48) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2526 113),(R Z6777 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,Z7459,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R Z7643 u98 98),(R u65 Z69 65)⟩,⟨Z966,Z5061,Z966,Z966⟩,⟨(R u36 Z1821 36),(R Z6132 u98 98),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2814 63),Z6930,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4034 u48 48) u112 112),Z7780,(R u79 Z334 79)⟩,⟨(R u22 Z1100 22),Z5263,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u36 Z2037 36),(R Z6406 u94 94),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u90 Z3009 90),(R Z7124 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z544 79),Z4524,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R u90 Z1336 90) u94 94),Z5656,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z6692 u116 116),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3209,Z7334,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z726 15),Z4856,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1490,Z5879,Z1490,Z1490⟩,⟨(R u49 Z2542 49),(R (R Z6797 u68 68) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R Z7503 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z158,Z3765,Z7683,Z158⟩,⟨Z983,(R (R Z5134 u48 48) u112 112),Z983,Z983⟩,⟨Z1897,Z6202,Z1897,Z1897⟩,⟨Z2875,(R Z6958 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4140,Z7851,(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1180 u88 88),(R (R Z5307 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2096,(R Z6484 u116 116),Z2096,Z2096⟩,⟨(R u127 Z3062 127),(R Z7191 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z594,Z4672,Z594,Z594⟩,⟨Z1375,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1375,Z1375⟩,⟨Z2345,(R Z6718 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R Z7395 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4924,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u22 Z1515 22),(R Z5982 u68 68),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2598 49),(R (R Z6826 u68 68) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R (R Z7522 u88 88) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3832,(R Z7711 u94 94),(R u65 Z227 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z5177,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z1933,(R Z6294 u88 88),Z1933,Z1933⟩,⟨(R u49 Z2920 49),(R Z6999 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4206,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1197 22),Z5462,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2145,(R Z6530 u94 94),Z2145,Z2145⟩,⟨(R u108 Z3113 108),(R Z7227 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4740,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1404,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1404,Z1404⟩,⟨Z2393,(R Z6747 u68 68),Z2393,Z2393⟩,⟨(R u127 Z3261 127),Z7427,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z790 79),Z4989,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1629,(R (R Z6018 u68 68) u116 116),Z1629,Z1629⟩,⟨(R u49 Z2701 49),(R (R Z6844 u68 68) u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3553,(R Z7545 u88 88),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28036 ok28036)

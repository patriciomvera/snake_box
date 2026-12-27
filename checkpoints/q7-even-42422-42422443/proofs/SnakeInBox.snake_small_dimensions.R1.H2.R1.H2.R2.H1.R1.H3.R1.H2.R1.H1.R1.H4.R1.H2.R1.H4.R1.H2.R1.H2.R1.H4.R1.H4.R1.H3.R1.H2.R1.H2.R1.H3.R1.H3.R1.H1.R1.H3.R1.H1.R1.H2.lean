import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s33113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 909808493555646484) (lf 57349)) (node (lf 1319063) (lf 131948911951907) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 8855301932278463594524) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 860285395295158292) (lf 7047274567) (lf 7047274567))) (node (node (lf 92918464454791) (lf 3244369) (lf 134148203610148) (lf 92918464454791)) (node (lf 101716168335497) (lf 1117015863829921888) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028197556239) (lf 1135043456814514296) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722499121) (lf 1004418176765280294) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398537) (lf 3473791) (lf 1062947375842476080) (lf 44533509398537)) (node (lf 92487031301390908245950482) (lf 7896026197850478526480) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777753) (lf 1135043453861691444) (lf 1777753) (lf 1777753)) (node (lf 70926621122665) (lf 1004418177973239864) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 31337759285257) (lf 92369916755996) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107875993) (lf 8855256894083166552088) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810589) (lf 9150593986731289870426) (lf 1810589) (lf 1810589)) (node (lf 1056879) (lf 630578717038575624) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597575) (lf 3211559) (lf 891794094777827348) (lf 1597575)) (node (lf 4362346525) (lf 1080971125167358006) (lf 4362346525) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 9298239962830412316700) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 122606955348004) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3277145) (lf 118753162035236) (lf 2885787659)) (node (lf 1053944578863022218) (lf 7600743184681767469072) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513262256791076880) (lf 8855301942174068244526) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8255332435) (lf 122606955659306) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570207763) (lf 89619861766160) (lf 6979878960) (lf 5570207763)) (node (lf 3557187621) (lf 9150512881256066826256) (lf 3557187621) (lf 3557187621)) (node (lf 2040025) (lf 9298239977124063477814) (lf 2040025) (lf 2040025)) (node (lf 141303956283577) (lf 118753631862852) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 119309428007061) (lf 1134992876326117404) (lf 119309428007061) (lf 119309428007061)) (node (lf 67623924949035) (lf 9150548914451132366872) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095537184) (lf 1004393985495842824) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023647) (lf 7969660049559096819724) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 1062930883168305172) (lf 4630683653)) (node (lf 15100813457) (lf 963877535526600768) (lf 15100813457) (lf 15100813457)) (node (lf 50033081278475) (lf 136350717116468) (lf 50033081278475) (lf 50033081278475)) (node (lf 1941613) (lf 111057050353700) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 1098969576328527910) (lf 7453250302387237781643)) (node (lf 892977) (lf 9297861653864642740240) (lf 892977) (lf 892977)) (node (lf 133605092909203) (lf 1080963973643681844) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306044981) (lf 111057050353712) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 15944596496389) (lf 1008895936393117712) (lf 1062968266563715120) (lf 15944596496389)) (node (lf 93091568007182266614972436) (lf 8264843990133075312664) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 138003542139083) (lf 8855401031261475225664) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 122608834707526) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 131952670957680) (lf 14698127515) (lf 14698127515)) (node (lf 483357) (lf 927833892684677148) (lf 483357) (lf 483357)) (node (lf 942115) (lf 105012755988492) (lf 942115) (lf 942115)) (node (lf 17249050865) (lf 8707610877302113878028) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 972870983906312228) (lf 11208302727)) (node (lf 10846928735012479320070) (lf 1080977173353726030) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 1008919577503727694) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 129749620613156) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723143) (lf 3178869) (lf 9002812842170206535722) (lf 5301723143)) (node (lf 1071961176664260750) (lf 8264925050528321617936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134155184308372) (lf 1080977167783411764) (lf 134155184308372) (lf 134155184308372)) (node (lf 8121147479) (lf 134153237332016) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 819744752580083736) (lf 1062950674377605176) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 8264925054926368129048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 9298140911126400680014) (lf 15101305051) (lf 15101305051)) (node (lf 8389566573) (lf 14966128720) (lf 8389566573) (lf 8389566573))) (node (node (lf 121506840682645) (lf 1116988376039227438) (lf 121506840682645) (lf 121506840682645)) (node (lf 516151) (lf 864776894657495068) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 1004418175020449804) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 8707691942095406694412) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548869) (lf 3391773) (lf 81370840072212) (lf 548869)) (node (lf 1269911) (lf 136350381572148) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 8265069172313467502620) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 81370236354580) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342520455) (lf 3162451) (lf 1098976173398310948) (lf 11342520455)) (node (lf 101166412513416) (lf 1117024659922944112) (lf 101166412513416) (lf 101166412513416)) (node (lf 113813078204559) (lf 927837185984856110) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991998988336) (lf 122606687420454) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072140) (lf 107215269134371) (lf 909828284765110320) (lf 82209907429036952849072140)) (node (lf 133603213631667) (lf 7600896307069098344464) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769369) (lf 8265006136212335362102) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926621024313) (lf 1062972119954849848) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 84628054252196339615170568) (lf 89620667072540) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136902151184553) (lf 8265006119719660945432) (lf 136902151184553) (lf 136902151184553)) (node (lf 794719) (lf 9298240000213807661152) (lf 794719) (lf 794719)) (node (lf 909407) (lf 765686706665242632) (lf 909407) (lf 909407)))) (node (node (node (lf 1335443) (lf 3408175) (lf 990873288056373268) (lf 1335443)) (node (lf 6509830169) (lf 1135014320695902262) (lf 6509830169) (lf 6509830169)) (node (lf 13893165191) (lf 927837192024866862) (lf 13893165191) (lf 13893165191)) (node (lf 8255266891) (lf 14965669924) (lf 8255266891) (lf 8255266891))) (node (node (lf 2885902347) (lf 3178845) (lf 1062964968028782628) (lf 2885902347)) (node (lf 3288686605) (lf 9150269686876188377104) (lf 3288686605) (lf 3288686605)) (node (lf 63228026216531) (lf 9298086850338686091310) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846332147) (lf 1004423674591936554) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 878301992559493136) (lf 1062958370958917680) (lf 10134659219)) (node (lf 64324987412517) (lf 9150548910053085855760) (lf 64324987412517) (lf 64324987412517)) (node (lf 136904298930329) (lf 9298140900131284402234) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153058410315284664) (lf 122610311200836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7969714099905612644488) (lf 11275624500) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855786745484361882) (lf 9150566928849641881624) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1013431976714764448) (lf 1004400582565707784) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 9445859000902036996286) (lf 76969035464716) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 765703198936973348) (lf 10000375941)) (node (lf 319523) (lf 1080969474624847936) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 1008906383364194358) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 115461539381284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321394720907) (lf 3178857) (lf 8117540261217354580006) (lf 86321394720907)) (node (lf 7315169293) (lf 864783497096069136) (lf 7315169293) (lf 7315169293)) (node (lf 14564352149) (lf 1008908577555300404) (lf 14564352149) (lf 14564352149)) (node (lf 13724936103172250566708) (lf 14965932080) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182728842672787832836) (lf 1080971122617221136) (lf 129749620686896) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 92369177706520) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 9150593972437638709312) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 122608834904134) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 136352529449080) (lf 14698111115) (lf 14698111115)) (node (lf 4362510365) (lf 1116985077034582044) (lf 4362510365) (lf 4362510365)) (node (lf 1990885) (lf 1004396184787566604) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 7969759128750899150860) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 1098971775351734308) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 981902377450422358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906611341) (lf 1008923975550238806) (lf 15906611341) (lf 15906611341)) (node (lf 16040943823) (lf 134155384815652) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 3375481) (lf 972870983906623530) (lf 11745239183)) (node (lf 3288719377) (lf 819734300642934800) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003847) (lf 1008923970718318644) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 105015306387506) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 927831143637172248) (lf 1062950674377801784) (lf 10268893319)) (node (lf 66524279136309) (lf 837753097467363352) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810651) (lf 9150666037728258162766) (lf 1810651) (lf 1810651)) (node (lf 139105067245805) (lf 1062964968028889170) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117288054694580748428) (lf 100066497314868) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564855) (lf 1008892084880834588) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 122604942589964) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 972854491232206860) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 765693303735009300) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 837769597188259894) (lf 1237135) (lf 1237135)) (node (lf 1459221259480481796) (lf 8265105201110486532124) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 122605479264276) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268778629) (lf 3342675) (lf 990893079265738788) (lf 10268778629)) (node (lf 7181033515) (lf 1135043456478969976) (lf 7181033515) (lf 7181033515)) (node (lf 1071978770998050958) (lf 1135002771930906670) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175186156) (lf 105014769352746) (lf 16175186156) (lf 16175186156))) (node (node (lf 88520417976457) (lf 878287698908119056) (lf 990893079265738800) (lf 88520417976457)) (node (lf 1089973376620322978) (lf 7600923328666862616592) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777879) (lf 8855364996966898057270) (lf 1777879) (lf 1777879)) (node (lf 113643749955258445950812216) (lf 111063492804676) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 101715094462613) (lf 837759151358033948) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116998273120780456) (lf 7896134288639582126104) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1843423) (lf 14965792804) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 972852292208689160) (lf 2105583) (lf 2105583)))) (node (node (node (lf 872488965) (lf 3326257) (lf 801722102901522452) (lf 872488965)) (node (lf 10805813401) (lf 1008908582051905594) (lf 10805813401) (lf 10805813401)) (node (lf 14564253833) (lf 1116988376374771758) (lf 14564253833) (lf 14564253833)) (node (lf 15906726091) (lf 122607894986788) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3375457) (lf 134148204068900) (lf 10403029131)) (node (lf 7315218469) (lf 6715317483540607893520) (lf 7315218469) (lf 7315218469)) (node (lf 12470512451469747699730) (lf 8855446057362144362542) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880243) (lf 1099000916034355242) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 864780748316999696) (lf 118753162035248) (lf 12013723795)) (node (lf 7852204085) (lf 9298167898639304491024) (lf 7852204085) (lf 7852204085)) (node (lf 67626206978131) (lf 9150666026733141884986) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153058410180837560) (lf 129755190755396) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7969822190145161560200) (lf 105564391891008) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9224227823600260169882) (lf 9298167903037351002136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 909801897895477256) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 891789696731217932) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 93461709930532) (lf 2617319431)) (node (lf 1400995) (lf 1135014321366990912) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 1080966176425508922) (lf 15772278987) (lf 15772278987)) (node (lf 16175177957) (lf 118753631862820) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940485) (lf 3342697) (lf 93463857463338) (lf 9731940485)) (node (lf 25841409253391) (lf 1080956279210246160) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443482329) (lf 963875879145439284) (lf 16443482329) (lf 16443482329)) (node (lf 139104933028069) (lf 118753631862832) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268876947) (lf 1135014318145765392) (lf 9002839868166017318962) (lf 10268876947)) (node (lf 101717107957927) (lf 963862689435271192) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 9298276011418640646208) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 945866978798223434) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946329101) (lf 107214061076526) (lf 1946329101) (lf 1946329101)) (node (lf 8389140509) (lf 7084333436405832597532) (lf 8389140509) (lf 8389140509)) (node (lf 1990887) (lf 1004400582834143244) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 76971183046668) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1122313) (lf 3195211) (lf 108856349163556) (lf 1122313)) (node (lf 100616656707719) (lf 1080981571400237142) (lf 100616656707719) (lf 100616656707719)) (node (lf 129757137682572) (lf 1008926174573494362) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040714415) (lf 1004400584578973734) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 3539321) (lf 972870984980430890) (lf 11745222791)) (node (lf 62125695688721) (lf 963849490866274320) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441748167) (lf 1008926169741606964) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 1004421476105519154) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 1008913529116033048) (lf 134148203872324) (lf 14429642899)) (node (lf 35737953542169) (lf 981868287690702872) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832853149) (lf 9150566962934502342742) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527069) (lf 1062968266563772504) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489035404) (lf 105564055535668) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 96718788228421268019740704) (lf 7084369465202851627036) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564549) (lf 122605478903828) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 8707836057283482812428) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 9002776801278559600660) (lf 1335429)) (node (lf 8191210140627507527822) (lf 963870386754863158) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630687948871) (lf 8855419025868775440412) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621357445551800420) (lf 1099000914557960212) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11342585993) (lf 3539287) (lf 129749620391972) (lf 11342585993)) (node (lf 129205167022219) (lf 6420151563962208682000) (lf 129205167022219) (lf 129205167022219)) (node (lf 53331750412305) (lf 8855274920576303972398) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 93464864260138) (lf 1990771) (lf 1990771))) (node (node (lf 87970662170760) (lf 107213659176976) (lf 108856349327408) (lf 87970662170760)) (node (lf 3825639475) (lf 9150449830861283524624) (lf 3825639475) (lf 3825639475)) (node (lf 16711885015) (lf 9150548930943806783542) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554777) (lf 115461539381316) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 101715631349909) (lf 981891931620196380) (lf 101715631349909) (lf 101715631349909)) (node (lf 1116998273120665752) (lf 9298086838244058185752) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1843297) (lf 1004379691844468744) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 666609713080860684) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409392645) (lf 3309875) (lf 9002839851673342902292) (lf 1409392645)) (node (lf 10805780625) (lf 1135009371618508858) (lf 10805780625) (lf 10805780625)) (node (lf 14497136776) (lf 105564391079988) (lf 14497136776) (lf 14497136776)) (node (lf 16846250187) (lf 108864469516324) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624270987) (lf 3490145) (lf 828753594659766310) (lf 13624270987)) (node (lf 401445) (lf 8043483056850111528976) (lf 401445) (lf 401445)) (node (lf 14430134419) (lf 9298239972726016966702) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 6375899184) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 927848735286345744) (lf 134148203872304) (lf 14161436819)) (node (lf 3557072917) (lf 6420169582758764707864) (lf 3557072917) (lf 3557072917)) (node (lf 67626072694811) (lf 8855365002464456196160) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255332411) (lf 134148203995204) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107389979) (lf 117660831776854) (lf 6107389979) (lf 6107389979)) (node (lf 8389140539) (lf 783718704608559132) (lf 8389140539) (lf 8389140539)) (node (lf 843843) (lf 122604674154504) (lf 843843) (lf 843843)) (node (lf 8657969249) (lf 76972793561100) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 891806189405683748) (lf 4764917767)) (node (lf 10773348927598900822020) (lf 1008919577168183374) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15772246155) (lf 1008911880922333248) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 12818645028) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3457393) (lf 1098971775351783466) (lf 1171471)) (node (lf 131403384971431) (lf 6715398548333900709904) (lf 131403384971431) (lf 131403384971431)) (node (lf 134155184308434) (lf 1116998268757737524) (lf 134155184308434) (lf 134155184308434)) (node (lf 1135043461982863588) (lf 6980100144) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268876933) (lf 783715955561054232) (lf 972878680487919672) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 1116985076766146584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567320846489067610) (lf 9298122896727891165262) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732019293) (lf 111057654505546) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127537679366701088780) (lf 963877534318641198) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1024029) (lf 9150368772665060474908) (lf 1024029) (lf 1024029)) (node (lf 1925315) (lf 122604942295052) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 1062926485121531916) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188959098322862084) (lf 3490127) (lf 118753161773092) (lf 1188959098322862084)) (node (lf 6715398561535624495238) (lf 1135026963804553306) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028331806795) (lf 1117015864165466208) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129856913457) (lf 122606687125542) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 3416479) (lf 828760191729549360) (lf 1187857)) (node (lf 62126769446929) (lf 1116971880478572560) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191327264458147414166) (lf 1117015860944044084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 105015709040696) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 1134990677302861848) (lf 1062968266563715152) (lf 1253401)) (node (lf 11511056563710617616408) (lf 1134990677303001112) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16980386013) (lf 9298167937122211463254) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606910172) (lf 129749620686943) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 188431) (lf 119857706909748) (lf 188431) (lf 188431)) (node (lf 140750441922720) (lf 8855274910680699322396) (lf 140750441922720) (lf 140750441922720)) (node (lf 16376496357) (lf 765693306889125908) (lf 16376496357) (lf 16376496357)) (node (lf 3522833) (lf 81367081975828) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3408153) (lf 81369229459476) (lf 90117)) (node (lf 1319055) (lf 131952334995508) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 9298023790048298139676) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1004400583371014164) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731907719) (lf 3260753) (lf 828760191729549348) (lf 9731907719)) (node (lf 101166412513416) (lf 1117015865977405536) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929465358) (lf 819750793317351470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454063665) (lf 1004421475300212774) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82208726765350394861289480) (lf 3506559) (lf 1098976173398310960) (lf 82208726765350394861289480)) (node (lf 92487031319405306755432466) (lf 8264961079325340647440) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526963769431) (lf 7084387493895012302902) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 972882535221231672) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48929945329673) (lf 107213659275292) (lf 48929945329673) (lf 48929945329673)) (node (lf 136901614297257) (lf 9150404799263056248856) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353181) (lf 9150666044325327929434) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 765686706262540296) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1204363) (lf 3309863) (lf 909808493555744788) (lf 1204363)) (node (lf 6509830173) (lf 1116992774085738550) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 9298275991627431346204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 4228251684) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033271307) (lf 3359067) (lf 6979977252) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 7895891089861657165840) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271052884099088) (lf 9150449847353957941294) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8255332403) (lf 1004418177033715754) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570224147) (lf 79169333919760) (lf 129749620391984) (lf 5570224147)) (node (lf 3557187605) (lf 9298086833846011674640) (lf 3557187605) (lf 3557187605)) (node (lf 1777817) (lf 8043645209526441345082) (lf 1777817) (lf 1777817)) (node (lf 136905641107641) (lf 122610042732612) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101715631349897) (lf 1134996726765027356) (lf 101715631349897) (lf 101715631349897)) (node (lf 67623924949019) (lf 9298122867041077215256) (lf 67623924949019) (lf 67623924949019)) (node (lf 106390194929471084095471648) (lf 1004396184519131144) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023615) (lf 666609717644263436) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 1098959680724140052) (lf 4630814725)) (node (lf 15101075617) (lf 981891934036115520) (lf 15101075617) (lf 15101075617)) (node (lf 58829979607051) (lf 138549740404788) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584194667) (lf 122609103093796) (lf 7584194667) (lf 7584194667))) (node (node (lf 1155085) (lf 3260771) (lf 7969822193439333613606) (lf 1155085)) (node (lf 7315267597) (lf 783718703803252752) (lf 7315267597) (lf 7315267597)) (node (lf 8929206034056095482002) (lf 1116992771199516724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 5369225264) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 29139004497941) (lf 1008885487811190800) (lf 1098997064119550000) (lf 29139004497941)) (node (lf 1499191) (lf 9150287705672744402968) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 9150548936441364922432) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 1004418178912763974) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 131954482937968) (lf 12550627475) (lf 12550627475)) (node (lf 1024059) (lf 963862689703706652) (lf 1024059) (lf 1024059)) (node (lf 106994141370981130044981282) (lf 76972189581324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 765688905688498188) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 990885382684229668) (lf 13355786375)) (node (lf 10847144912193109418018) (lf 1117005968225271886) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15906611403) (lf 1080977171541786702) (lf 15906611403) (lf 15906611403)) (node (lf 16175194343) (lf 129757338239012) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3277173) (lf 7969822195638356869162) (lf 5301985295)) (node (lf 1071961176664227982) (lf 8855220860888101011472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 1117005965339246644) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 134148203995184) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 878301993096364056) (lf 1098979471933440056) (lf 5838675991)) (node (lf 1515577) (lf 8855220865286147522584) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 8855446074954330406990) (lf 15101305051) (lf 15101305051)) (node (lf 8389566557) (lf 1004421478253002834) (lf 8389566557) (lf 8389566557))) (node (node (lf 121506840682637) (lf 1116999921649516590) (lf 121506840682637) (lf 121506840682637)) (node (lf 516143) (lf 927827290380206108) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 972854491702034444) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 76971183210508) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 1062930883167944724) (lf 155655)) (node (lf 1269903) (lf 136352529055796) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 8855364982673246896156) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 122605479165972) (lf 16040911015) (lf 16040911015))) (node (node (lf 92918464454789) (lf 3195219) (lf 101159633616932) (lf 92918464454789)) (node (lf 101166412513416) (lf 1117024662070427760) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405532684431) (lf 1008901980485484590) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991730552880) (lf 1062972118746890278) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 734170311808974864) (lf 101160438923312) (lf 82209907429036952849072136)) (node (lf 133602945163411) (lf 8855274904083629555728) (lf 133602945163411) (lf 133602945163411)) (node (lf 1549304248956297302) (lf 8855301946572114755638) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66527500640313) (lf 1099000916973879352) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107210760) (lf 107212853116956) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136902151184537) (lf 8855301930079440338968) (lf 136902151184537) (lf 136902151184537)) (node (lf 778331) (lf 9298276029010826690656) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 828737101985349640) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597587) (lf 3506479) (lf 81370840170516) (lf 1597587)) (node (lf 4362346513) (lf 864793393975787578) (lf 4362346513) (lf 4362346513)) (node (lf 15503909063) (lf 963865989043896366) (lf 15503909063) (lf 15503909063)) (node (lf 7181262891) (lf 105015306240036) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033385995) (lf 3244381) (lf 118754235842596) (lf 5033385995)) (node (lf 7315267627) (lf 9297843639466133225488) (lf 7315267627) (lf 7315267627)) (node (lf 50033618214931) (lf 8265105211006091182126) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662547) (lf 105014769811498) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 837759150552727568) (lf 1098987168514752560) (lf 10403094675)) (node (lf 64324987412501) (lf 9298122862643030704144) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711884953) (lf 8855446063959214129210) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812229816) (lf 12818645060) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7969822190145161576596) (lf 13087604788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998078634) (lf 9298140881439586730008) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9445746397716005191840) (lf 74773166587912) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105473) (lf 801717702841630732) (lf 2105473) (lf 2105473)))) (node (node (node (lf 81373256810629) (lf 3391803) (lf 91262686642212) (lf 81373256810629)) (node (lf 352291) (lf 1080971125838446656) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 1080963977402253366) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 115455096930340) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731940491) (lf 3211625) (lf 828755793683021866) (lf 9731940491)) (node (lf 892941) (lf 927833891879370768) (lf 892941) (lf 892941)) (node (lf 16443482323) (lf 1080966172666970164) (lf 16443482323) (lf 16443482323)) (node (lf 139104933028083) (lf 115454224359472) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182836929063844724740) (lf 1116982327450206224) (lf 134148204068912) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 819747501359153176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 9298167925027583557696) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 1062958370959122502) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 138549740724348) (lf 14698373275) (lf 14698373275)) (node (lf 8389140533) (lf 1134999475544096796) (lf 8389140533) (lf 8389140533)) (node (lf 1876163) (lf 105012756086796) (lf 1876163) (lf 1876163)) (node (lf 17249018049) (lf 8707628891700623392780) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 97859890708516) (lf 13355901063)) (node (lf 100617059377319) (lf 981902379597906006) (lf 100617059377319) (lf 100617059377319)) (node (lf 15839494346) (lf 1080981569588297814) (lf 15839494346) (lf 15839494346)) (node (lf 16040943791) (lf 1004396186532397094) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 3424633) (lf 1062942977796210730) (lf 13892722831)) (node (lf 7583703087) (lf 837748699420852240) (lf 7583703087) (lf 7583703087)) (node (lf 47834326425623) (lf 1080981565829988404) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 122607492431922) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 963859940656201752) (lf 118753162035268) (lf 12282175639)) (node (lf 35737953558553) (lf 864774695634239512) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353243) (lf 9298239990318203011150) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180253) (lf 1099000918718709842) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489084564) (lf 107214597963828) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564847) (lf 1080949679992504348) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 1098983321835044876) (lf 7852630117) (lf 7852630117)) (node (lf 3260681) (lf 990868890010124300) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 6567806583544469602324) (lf 1106053)) (node (lf 1826967) (lf 864791194952532022) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 9150548916650155622428) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1108016365720617126) (lf 1004418175557320724) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11342520453) (lf 3359063) (lf 1062950674377408548) (lf 11342520453)) (node (lf 102816082649227) (lf 1135043458626453624) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 7084369475098456277038) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541484) (lf 122606955397162) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 720655664502898824) (lf 92368640696336) (lf 101162049536048) (lf 720655664502898824)) (node (lf 1089971177395601554) (lf 7896071233846752313360) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885015) (lf 9150512902146787754038) (lf 16711885015) (lf 16711885015)) (node (lf 113643491687329514818043960) (lf 111057050353732) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 119307280507029) (lf 864780749122306076) (lf 119307280507029) (lf 119307280507029)) (node (lf 1116998273120780440) (lf 8265069170114444247064) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827035) (lf 122606687084582) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 990866690986606600) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 801722104512135188) (lf 1409359877)) (node (lf 10805813393) (lf 1008913531397734458) (lf 10805813393) (lf 10805813393)) (node (lf 1769670) (lf 1135002774884286510) (lf 1769670) (lf 1769670)) (node (lf 15906726059) (lf 12818350116) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3408225) (lf 1099008059235991588) (lf 11476770955)) (node (lf 352269) (lf 6862891436130552741904) (lf 352269) (lf 352269)) (node (lf 12470512453668770955282) (lf 9150593962542034059310) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315731) (lf 105015306240048) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 864770297789153296) (lf 120952453726256) (lf 14161207443)) (node (lf 31339638464533) (lf 9150666003643397701648) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278171) (lf 7896134310629814681664) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056315) (lf 129749620613188) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 107215269986368) (lf 1269787) (lf 1269787)) (node (lf 4362559541) (lf 9150666008041444212760) (lf 4362559541) (lf 4362559541)) (node (lf 942181) (lf 1004418174752014344) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 909804095509135372) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 801734195516096548) (lf 4764803079)) (node (lf 1466531) (lf 963883580894396494) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 927847087629516864) (lf 13893197963) (lf 13893197963)) (node (lf 16980517101) (lf 122610042732580) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537279629) (lf 3244397) (lf 972870983906361386) (lf 10537279629)) (node (lf 91277957943850287122169870) (lf 1116985076229275664) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832836757) (lf 981890277923356724) (lf 14832836757) (lf 14832836757)) (node (lf 16980582645) (lf 122610042732592) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 878287699444989976) (lf 1098976173398556722) (lf 10537312403)) (node (lf 101717107859607) (lf 981877087944785944) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 8043744299713359953998) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 972888576562495562) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 837765199141748782) (lf 51129237020685) (lf 51129237020685)) (node (lf 434205) (lf 7600842270470639566876) (lf 434205) (lf 434205)) (node (lf 1892547) (lf 1004403881369075724) (lf 1892547) (lf 1892547)) (node (lf 9482761497348356702400) (lf 972854491231944716) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13745036271623) (lf 3260747) (lf 111055640854564) (lf 13745036271623)) (node (lf 127005875314855) (lf 1008926174237950042) (lf 127005875314855) (lf 127005875314855)) (node (lf 15839494284) (lf 1080983768611553370) (lf 15839494284) (lf 15839494284)) (node (lf 8855513644349823500462) (lf 860288695038050342) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 3187075) (lf 8707836073776157229098) (lf 13892706439)) (node (lf 4362477585) (lf 981863889644191760) (lf 4362477585) (lf 4362477585)) (node (lf 135804250415303) (lf 1117012562409111604) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 122607492726834) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 1080953530968047640) (lf 129749620686916) (lf 12282159239)) (node (lf 66524816023605) (lf 1008889885857579032) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843421) (lf 9298140915524447191126) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345131228) (lf 1062972122102333528) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270359) (lf 107215269134388) (lf 270359) (lf 270359)) (node (lf 106115624272032) (lf 8855256896282189807644) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852564517) (lf 860278798225293332) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 1062926485121990668) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 801722100888240148) (lf 1597573)) (node (lf 1318945) (lf 1008906383028650038) (lf 1318945) (lf 1318945)) (node (lf 47834057990151) (lf 8855446047466539712540) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621361843598311524) (lf 105014500835364) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11342651529) (lf 3178841) (lf 134148203773988) (lf 11342651529)) (node (lf 837765199679471754) (lf 684626311687372816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434513) (lf 7600923345159537033262) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 122606955561002) (lf 7852679251) (lf 7852679251))) (node (node (lf 87970662154376) (lf 783715955024183312) (lf 5369266224) (lf 87970662154376)) (node (lf 31339638579237) (lf 9298023783451228373008) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384921) (lf 8855446061760190873654) (lf 14564384921) (lf 14564384921)) (node (lf 136905775554745) (lf 115455096930372) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 119307817394325) (lf 1008913529384468508) (lf 119307817394325) (lf 119307817394325)) (node (lf 1531963) (lf 8043744270026546003992) (lf 1531963) (lf 1531963)) (node (lf 53332555800657) (lf 1004384089891045384) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056415) (lf 666609713886167052) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483134469) (lf 3326259) (lf 990873288056537108) (lf 2483134469)) (node (lf 12953329817) (lf 1135014320964337722) (lf 12953329817) (lf 12953329817)) (node (lf 1769608) (lf 113260972589108) (lf 1769608) (lf 1769608)) (node (lf 16846250155) (lf 108858027065380) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3514795) (lf 891803990382477350) (lf 11476885643)) (node (lf 3288637453) (lf 8264843985735028801552) (lf 3288637453) (lf 3288637453)) (node (lf 16309248211) (lf 9298276001523035996206) (lf 16309248211) (lf 16309248211)) (node (lf 2007157) (lf 14965833776) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 963877532305375248) (lf 1062964968028782640) (lf 7748434236364146507923)) (node (lf 7852171301) (lf 702645108243398680) (lf 7852171301) (lf 7852171301)) (node (lf 104576584825608357357961242) (lf 9150512907644345892928) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266875) (lf 134155384815684) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361555) (lf 119859855032410) (lf 10537361555) (lf 10537361555)) (node (lf 483381) (lf 92369446141980) (lf 483381) (lf 483381)) (node (lf 843811) (lf 1062972116733624328) (lf 843811) (lf 843811)) (node (lf 8657969217) (lf 1062926485121433612) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 909820588183601188) (lf 4765048839)) (node (lf 1368103) (lf 1008919572671742019) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 1080969474960392256) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 6980100132) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3482023) (lf 7453286339975785627690) (lf 3154255887)) (node (lf 131403384971407) (lf 7084333429808762830864) (lf 131403384971407) (lf 131403384971407)) (node (lf 120960776290452) (lf 1135012667535654964) (lf 120960776290452) (lf 120960776290452)) (node (lf 2023543) (lf 14966128688) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 878297595049787416) (lf 990893079265837112) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 1134999475275661336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567305453124927516) (lf 8265123242996786741326) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558109) (lf 122609103339594) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 86322065875085) (lf 1008901984982138926) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 9297942725255005323292) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 891789698409218060) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 1098955282677366796) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188963496369373188) (lf 3539279) (lf 120952453464100) (lf 1188963496369373188)) (node (lf 8486285992611741450374) (lf 1135026965952036954) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 61028331806791) (lf 1135030262674980960) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722695761) (lf 1004411579695415334) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175837705) (lf 3359103) (lf 97861098684464) (lf 26939175837705)) (node (lf 11216124835161333678096) (lf 1134986279256490000) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9076798002144061571222) (lf 1135030259721961524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9150697582724241866934) (lf 122607895085112) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13745439023113) (lf 1134996726496591896) (lf 1098997064119550032) (lf 13745439023113)) (node (lf 106115288719529) (lf 7084369463003828371480) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101304989) (lf 9150666042126304673878) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054703836) (lf 129757338239080) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 778255) (lf 119859854393396) (lf 778255) (lf 778255)) (node (lf 1153027620231119008) (lf 9297996768450533867548) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 81368088707092) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 801722100888141844) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 972858889278357524) (lf 155653)) (node (lf 1564833) (lf 131948912074804) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 7896134290838605381660) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1004403881905946644) (lf 7449927751) (lf 7449927751))) (node (node (lf 92919001325703) (lf 3293521) (lf 97861903990820) (lf 92919001325703)) (node (lf 12349415590) (lf 1135030262339436640) (lf 12349415590) (lf 12349415590)) (node (lf 100949364644900102929432590) (lf 837765192095268910) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184976) (lf 1004423674323501094) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82209907356971112272592904) (lf 3539327) (lf 101159633616944) (lf 82209907356971112272592904)) (node (lf 92487031319406406267060242) (lf 8855256889685120040976) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53332287348761) (lf 7600923349557583544374) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306077753) (lf 1004421476508172344) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48932092846101) (lf 783715955829489692) (lf 48932092846101) (lf 48932092846101)) (node (lf 136901614297241) (lf 7600923333064909127704) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353181) (lf 9298239996915272777818) (lf 16980353181) (lf 16980353181)) (node (lf 974959) (lf 74770012209160) (lf 974959) (lf 974959)))) (node (node (node (lf 1335435) (lf 3326247) (lf 81369229557780) (lf 1335435)) (node (lf 2214797329) (lf 1116999922186387510) (lf 2214797329) (lf 2214797329)) (node (lf 14430101703) (lf 95668786331694) (lf 14430101703) (lf 14430101703)) (node (lf 7315742763) (lf 12818186276) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885804043) (lf 3391835) (lf 129749620490276) (lf 2885804043)) (node (lf 3288686629) (lf 8264825971336519286800) (lf 3288686629) (lf 3288686629)) (node (lf 12396716473473078771728) (lf 9298023799943902789678) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7718199347) (lf 1004421475568648234) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422773267) (lf 107212047810576) (lf 134148203774000) (lf 3422773267)) (node (lf 7852171315) (lf 8265105194513416765456) (lf 7852171315) (lf 7852171315)) (node (lf 16711950553) (lf 8855301948771138011194) (lf 16711950553) (lf 16711950553)) (node (lf 141303956054201) (lf 120959097602116) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 119309428007049) (lf 1135014318951071772) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178124557991190806554) (lf 8265123213309972791320) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 106390194929471083827036192) (lf 74773166424072) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1958111) (lf 747674506507878412) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9463472261) (lf 3522871) (lf 1062930883168501780) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 1008911880586788928) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12175328519692063694914) (lf 864791195288076342) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8389533805) (lf 12818448420) (lf 8389533805) (lf 8389533805))) (node (node (lf 1946296333) (lf 3309923) (lf 972868784883367974) (lf 1946296333)) (node (lf 303117) (lf 92368640835600) (lf 303117) (lf 303117)) (node (lf 14832836819) (lf 1135007169977434164) (lf 14832836819) (lf 14832836819)) (node (lf 13724918087124272316468) (lf 12818448432) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 29138736029701) (lf 1008913528579162128) (lf 1062970465587003440) (lf 29138736029701)) (node (lf 31339772796967) (lf 9297861658262689251352) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 8855419045659984740416) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 1004421477447696454) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 136350717468792) (lf 14698111123) (lf 14698111123)) (node (lf 8389091357) (lf 1008898685977493532) (lf 8389091357) (lf 8389091357)) (node (lf 1892581) (lf 122604942032908) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 6789167508031340363788) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 93465468026916) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 1117005970372755534) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832722061) (lf 1135020367070330958) (lf 14832722061) (lf 14832722061)) (node (lf 16175194319) (lf 134153237332004) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3309941) (lf 1062942977796112426) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 9150368766067990708240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587207) (lf 1135020364117164084) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 134155384815664) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 837759151089598488) (lf 8707836081472738623544) (lf 5838921751)) (node (lf 35737953558581) (lf 9297942723055982067736) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103322218715) (lf 9150593980134220103758) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389501021) (lf 115455701016658) (lf 8389501021) (lf 8389501021))) (node (node (lf 121506572181645) (lf 1135002774548742190) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 963856087936040988) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 1004421473555382284) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 972854491232108556) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286727) (lf 3440927) (lf 1098959680723779604) (lf 286727)) (node (lf 1564827) (lf 138549404860468) (lf 1564827) (lf 1564827)) (node (lf 178127595151426) (lf 9298086840443081441308) (lf 178127595151426) (lf 178127595151426)) (node (lf 16577781959) (lf 1004411578487455764) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907717) (lf 3227987) (lf 101160438923300) (lf 9731907717)) (node (lf 12349415560) (lf 1135039058432458864) (lf 12349415560) (lf 12349415560)) (node (lf 1071978770998051014) (lf 1080959575597154350) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541484) (lf 1098983323579875366) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 82209907429036952849055752) (lf 878285499884830736) (lf 945857082320945200) (lf 82209907429036952849055752)) (node (lf 133603213598867) (lf 9150422809263519252496) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549304248486510616) (lf 9150449851752004452406) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 113643749955258445950943320) (lf 108858027065412) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107194376) (lf 819744752848519196) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136901614182553) (lf 9150449835259330035736) (lf 136901614182553) (lf 136901614182553)) (node (lf 778327) (lf 9298276037806919712880) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 74771354484744) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 1062930883168043028) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 878307492936286266) (lf 6509830161) (lf 6509830161)) (node (lf 14430036103) (lf 1008901985317683246) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 122607492284452) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3277149) (lf 1062968266563715108) (lf 5033517067)) (node (lf 352293) (lf 756690508969115664) (lf 352293) (lf 352293)) (node (lf 12470512453668972421186) (lf 8855401021365870575662) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662515) (lf 122606955855914) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 878304191582781456) (lf 1062960569982206000) (lf 12013707411)) (node (lf 3825639461) (lf 8855446040869469945872) (lf 3825639461) (lf 3825639461)) (node (lf 1794139) (lf 9150593969139103825978) (lf 1794139) (lf 1794139)) (node (lf 1121531563521802424) (lf 6980100164) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7969822186296669536392) (lf 100066833752118) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372998078618) (lf 8855446045267516456984) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564941984) (lf 122604673859592) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 828739301008506892) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 91264834125860) (lf 1006706695)) (node (lf 417827) (lf 1116999922857476160) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 1116992774421282870) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484331) (lf 122609640030244) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246859) (lf 3260777) (lf 93463052156970) (lf 10537246859)) (node (lf 1433647) (lf 963862688898400272) (lf 1433647) (lf 1433647)) (node (lf 14832787605) (lf 1116994970222805044) (lf 14832787605) (lf 14832787605)) (node (lf 16712114419) (lf 115455096930352) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836931262867980292) (lf 1116999919636250640) (lf 1099008059235991600) (lf 10182836931262867980292)) (node (lf 93696104730989123407855638) (lf 864783497632940056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 9150666030031676768320) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 1062972120894373958) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 138551552704636) (lf 1286173) (lf 1286173)) (node (lf 532509) (lf 783712100559470620) (lf 532509) (lf 532509)) (node (lf 1876131) (lf 76972189679628) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 828739301008605196) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 101158828245028) (lf 13356032135)) (node (lf 96218610196615) (lf 1008923975214694486) (lf 96218610196615) (lf 96218610196615)) (node (lf 14765605004) (lf 1117010366607327318) (lf 14765605004) (lf 14765605004)) (node (lf 16040911055) (lf 122606686961702) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3449251) (lf 9002956957358282653738) (lf 11745222795)) (node (lf 35737416622097) (lf 864770297587728400) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038939215151126) (lf 1117010363385823284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 1004411580500721714) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 963877532842246168) (lf 6979977284) (lf 14429659287)) (node (lf 66524816023607) (lf 927825091356950552) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853149) (lf 8265123247394833252438) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719085) (lf 990910671653404760) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990879889489084556) (lf 102265520603188) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581121) (lf 1116978477548339228) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1099000914021089292) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 1062926485121794060) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 765693305077186580) (lf 1138821)) (node (lf 1564815) (lf 878307492667850806) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 9298122869240100470812) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642341) (lf 122605479460884) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92919001391241) (lf 3424599) (lf 1098979471933243428) (lf 92919001391241)) (node (lf 129205167055019) (lf 5756068777307456864272) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 8855256906177794457646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17181843694) (lf 860285396771553322) (lf 17181843694) (lf 17181843694))) (node (node (lf 79724123619464) (lf 92369916657680) (lf 1062950674377408560) (lf 79724123619464)) (node (lf 1089973376418857106) (lf 8265006115321614434320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14564384921) (lf 8265105215404137693238) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445145505848) (lf 122609103093828) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101715094462601) (lf 878307490923020316) (lf 101715094462601) (lf 101715094462601)) (node (lf 1116994424628641944) (lf 8855364980474223640600) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1827031) (lf 122608834625599) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 1062924286098276360) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483101701) (lf 3195187) (lf 9002812830075578630164) (lf 2483101701)) (node (lf 12953329821) (lf 1080966176089964602) (lf 12953329821) (lf 12953329821)) (node (lf 14497136776) (lf 100066832859188) (lf 14497136776) (lf 14497136776)) (node (lf 16040943819) (lf 6375899172) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3440993) (lf 765703199339659302) (lf 13624254603)) (node (lf 892971) (lf 7084252365015470014480) (lf 892971) (lf 892971)) (node (lf 14698602707) (lf 9298167915131978907694) (lf 14698602707) (lf 14698602707)) (node (lf 16846315699) (lf 105015708942384) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 878307490117713936) (lf 6979977264) (lf 12013756563)) (node (lf 64325255864357) (lf 9298239956233342550032) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626206978075) (lf 8043708263219759530048) (lf 67626206978075) (lf 67626206978075)) (node (lf 8389615707) (lf 129757338239044) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 113260973285454) (lf 3959660571) (lf 3959660571)) (node (lf 532539) (lf 9298239960631389061144) (lf 532539) (lf 532539)) (node (lf 876647) (lf 1004421473286946824) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 76971182948364) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 828755793682972708) (lf 2617368583)) (node (lf 3557072901) (lf 963883583041880142) (lf 3557072901) (lf 3557072901)) (node (lf 15772377291) (lf 963875884648546368) (lf 15772377291) (lf 15772377291)) (node (lf 16980484325) (lf 120959097602084) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537246853) (lf 3285391) (lf 93465468076074) (lf 10537246853)) (node (lf 91277957943849737030778894) (lf 1134999474738790416) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443449493) (lf 1008911876090232884) (lf 16443449493) (lf 16443449493)) (node (lf 16712114405) (lf 122610311200816) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321931657349) (lf 92369916723224) (lf 1098976173398753330) (lf 86321931657349)) (node (lf 135802102669479) (lf 1008898685709058072) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 8265105228598277226574) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 1004421477716131914) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6241361941) (lf 864786796906020910) (lf 6241361941) (lf 6241361941)) (node (lf 1024053) (lf 8264925057125391384604) (lf 1024053) (lf 1024053)) (node (lf 1892515) (lf 105012756250636) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 990868890009862156) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13745036271621) (lf 3359055) (lf 5369102372) (lf 13745036271621)) (node (lf 100617059360903) (lf 1008926176385433690) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 1117012565630582874) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1004403883113906214) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 3219847) (lf 9003001993354556440618) (lf 13892968591)) (node (lf 7583834161) (lf 1008885487811067920) (lf 7583834161) (lf 7583834161)) (node (lf 118211661586583) (lf 1135026961187029044) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 1062972119552196658) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 1080971123154092056) (lf 134148204068932) (lf 14429642887)) (node (lf 66524279119897) (lf 1080947480969248792) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980386013) (lf 8855446079352376918102) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606975724) (lf 1099000919121363032) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270351) (lf 113260637044788) (lf 270351) (lf 270351)) (node (lf 140750441922744) (lf 7084387479601361141788) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 1004393986301149204) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 9003074034455920082956) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 828743699055116308) (lf 1138823)) (node (lf 2214830105) (lf 1008913531129298998) (lf 2214830105) (lf 2214830105)) (node (lf 56630687883271) (lf 9298167905236374257692) (lf 56630687883271) (lf 56630687883271)) (node (lf 1621361844068098150) (lf 122606686879780) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 6198790635083801870468) (lf 3211609) (lf 1062958370958917668) (lf 6198790635083801870468)) (node (lf 1053944579064422562) (lf 6715299469142098378768) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192721) (lf 7896071250339426730030) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 1004411579963850794) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 878297594512916496) (lf 118753161936944) (lf 1204243)) (node (lf 31339638579221) (lf 7896134284241535614992) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843417) (lf 9150593966940080570422) (lf 1843417) (lf 1843417)) (node (lf 136905775325369) (lf 122609640030276) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 101715094446217) (lf 1080971123422527516) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840811) (lf 8265105198911463276568) (lf 3959840811) (lf 3959840811)) (node (lf 70925010313297) (lf 105012487553032) (lf 70925010313297) (lf 70925010313297)) (node (lf 2056383) (lf 666609715228344332) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 990873288056635412) (lf 4630618117)) (node (lf 15100813465) (lf 927847087293972544) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 123156577386548) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 122608834625572) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 3539297) (lf 91264834207782) (lf 13624369291)) (node (lf 7315267621) (lf 8855139796094808195088) (lf 7315267621) (lf 7315267621)) (node (lf 14698569875) (lf 837769590141796404) (lf 14698569875) (lf 14698569875)) (node (lf 68727597867109) (lf 108858027065392) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1220629) (lf 981891930814890000) (lf 990910671452045360) (lf 1220629)) (node (lf 7852171285) (lf 7084252369413516525592) (lf 7852171285) (lf 7852171285)) (node (lf 104576584825608357357895706) (lf 8043744292016778559552) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 909835982755938374) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 123156577935456) (lf 10537361547) (lf 10537361547)) (node (lf 3959857181) (lf 837761900137103388) (lf 3959857181) (lf 3959857181)) (node (lf 942187) (lf 1099000913752653832) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 1098955282677268492) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 93463857414180) (lf 9597689991)) (node (lf 30239724199943) (lf 1008919579315667022) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416439435) (lf 1116998271979421760) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 14966128676) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3506545) (lf 7748434245155675324458) (lf 5301739535)) (node (lf 855780147877691534) (lf 7600842263873569800208) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134154915823764) (lf 963883575726948404) (lf 134154915823764) (lf 134154915823764)) (node (lf 8121147507) (lf 129755190755376) (lf 8121147507) (lf 8121147507))) (node (node (lf 702645114753925252) (lf 89620398637080) (lf 7969885253729721565240) (lf 702645114753925252)) (node (lf 9076653869361651925142) (lf 783709901536215064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846287716380) (lf 8855419053356566134862) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 70926889492573) (lf 122609640030288) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506572230797) (lf 1008913530592428078) (lf 121506572230797) (lf 121506572230797)) (node (lf 532543) (lf 819740897712701468) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 1004411577950584844) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 828739301813977100) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188963496839159814) (lf 3178833) (lf 6979715108) (lf 1188963496839159814)) (node (lf 8486322021408760414342) (lf 1080987066810892384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028197556295) (lf 1117024660258488432) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722695729) (lf 1004413778718703654) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361882121) (lf 3383707) (lf 97861903990832) (lf 44531361882121)) (node (lf 1466419) (lf 7084369458605781860368) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1117024657037197364) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 1004411580903374904) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346069) (lf 1134990677303123992) (lf 1062968266563846232) (lf 48929945346069)) (node (lf 106115288719513) (lf 7600878297068635340824) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103322218653) (lf 9298239994716249522262) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609204256988) (lf 134155384815720) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 86441664369572614215221262) (lf 123156241842228) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 7600923335263932383260) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 105013292957716) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 828743699055018004) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 286725) (lf 3490073) (lf 990873288056274964) (lf 286725)) (node (lf 1826977) (lf 131954482479156) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 8043708243428550230044) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 105013293121556) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268778631) (lf 3342673) (lf 97863514603556) (lf 10268778631)) (node (lf 11342758024) (lf 1135030264486920288) (lf 11342758024) (lf 11342758024)) (node (lf 131405532717255) (lf 864786790262145070) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991999184944) (lf 105014501376038) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 82209907429028706310520840) (lf 13086654499) (lf 891813885987192880) (lf 82209907429028706310520840)) (node (lf 102816619585683) (lf 9150404794865009737744) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882073) (lf 7896071254737473241142) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528305946681) (lf 122607895380024) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054252200188107210772) (lf 878297595318222876) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115288604825) (lf 7896071238244798824472) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826911) (lf 9150666047623862812768) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 1062924286098178056) (lf 974943) (lf 974943)))) (node (node (node (lf 1597579) (lf 3359023) (lf 972858889278455828) (lf 1597579)) (node (lf 4362346521) (lf 1135007172595253302) (lf 4362346521) (lf 4362346521)) (node (lf 15503843527) (lf 864786797241565230) (lf 15503843527) (lf 15503843527)) (node (lf 7449960523) (lf 6375735332) (lf 7449960523) (lf 7449960523))) (node (node (lf 5033287691) (lf 3490139) (lf 134148203872292) (lf 5033287691)) (node (lf 401451) (lf 8855121781696298680336) (lf 401451) (lf 401451)) (node (lf 1728595) (lf 8855364992568851546158) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 990885382885965866) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 819744752043212816) (lf 108857020432432) (lf 5570453523)) (node (lf 29140480991253) (lf 8855401004873196158992) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272217) (lf 9298023806540972556346) (lf 15101272217) (lf 15101272217)) (node (lf 1153058410315284696) (lf 120952655151172) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6789122479188201341064) (lf 95668787241006) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260109995) (lf 8855419023669752184856) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564942040) (lf 122604673695752) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1958079) (lf 765688905285795852) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000343173) (lf 3211577) (lf 1098959680724336660) (lf 10000343173)) (node (lf 303139) (lf 1008913531800387648) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 927841590071377974) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314408036) (lf 14965932068) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887580933094851559428) (lf 3342691) (lf 1062940778772955174) (lf 9887580933094851559428)) (node (lf 892965) (lf 819747500822282256) (lf 892965) (lf 892965)) (node (lf 16443449555) (lf 864793387331960884) (lf 16443449555) (lf 16443449555)) (node (lf 13724936101522781798452) (lf 6375997488) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 29139004465157) (lf 1080953530431176720) (lf 1098999263142838320) (lf 29139004465157)) (node (lf 30239992635415) (lf 783718704340123672) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 8855446067257749012544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 1004423676470984774) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 136350717116483) (lf 12550627467) (lf 12550627467)) (node (lf 532533) (lf 1080956280015552540) (lf 532533) (lf 532533)) (node (lf 1925349) (lf 1004393985764278284) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 765688907835981836) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 1062942977795899428) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 1135020368882270286) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906463885) (lf 981902377785966678) (lf 15906463885) (lf 15906463885)) (node (lf 16175194287) (lf 134148203995172) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 3252619) (lf 9002920928561263624234) (lf 9731956871)) (node (lf 4362477615) (lf 9297942718657935556624) (lf 4362477615) (lf 4362477615)) (node (lf 48934106587159) (lf 981902372551442484) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 1004403883919212594) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 878307490654584856) (lf 9002983986652628320312) (lf 10268893331)) (node (lf 31339772813337) (lf 819738698689445912) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977949) (lf 9298167932724164952142) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419804) (lf 122609640210514) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 720662262378037388) (lf 1135014320159031342) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564859) (lf 981870486713958428) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 76972794044428) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 1062926485121695756) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3473695) (lf 747678905225494548) (lf 155659)) (node (lf 1826971) (lf 138551552344116) (lf 1826971) (lf 1826971)) (node (lf 178125514752004) (lf 8043744272225569259548) (lf 178125514752004) (lf 178125514752004)) (node (lf 16577781927) (lf 909808494965243924) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001325701) (lf 3277139) (lf 972878680487821348) (lf 92919001325701)) (node (lf 3959808043) (lf 1135039060579942512) (lf 3959808043) (lf 3959808043)) (node (lf 999912930287337614) (lf 1116988373152989230) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541484) (lf 1099000915765919782) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724190736521) (lf 734172510832263184) (lf 972878680487821360) (lf 79724190736521)) (node (lf 837769598262853778) (lf 9297996761853464100880) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272279) (lf 9298023804341949300790) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445950943288) (lf 122608834625604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84122774184073) (lf 878301993364799516) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495894168) (lf 9298023787849274884120) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778319) (lf 105012756471820) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 74772159791112) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1089541) (lf 3309873) (lf 1098959680723877908) (lf 1089541)) (node (lf 6510092321) (lf 927843788759089210) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 1080959579355742254) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 105015708942372) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 3318163) (lf 129749620686884) (lf 9597722763)) (node (lf 2885984269) (lf 702640710196887568) (lf 2885984269) (lf 2885984269)) (node (lf 12470404365078690807826) (lf 9150548926545760272430) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880275) (lf 1098983323848310826) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 864770297587589136) (lf 1098989367538040880) (lf 14161191059)) (node (lf 3825639445) (lf 9150593946049359642640) (lf 3825639445) (lf 3825639445)) (node (lf 51133398278219) (lf 9298167921729048674362) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315055288) (lf 14966128708) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7969822190145161576584) (lf 102265857007674) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004372998013082) (lf 9150593950447406153752) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1153045214564909216) (lf 1004411577682149384) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067569) (lf 76970377641996) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1062940778772611108) (lf 1543577607)) (node (lf 1368227) (lf 1135012670153392192) (lf 1368227) (lf 1368227)) (node (lf 14698537163) (lf 864793394311331898) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091621) (lf 118760074313764) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321394720901) (lf 3309929) (lf 891806189405732906) (lf 86321394720901)) (node (lf 26941189349415) (lf 1008898685172187152) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443400341) (lf 1135009369000722484) (lf 16443400341) (lf 16443400341)) (node (lf 16980549875) (lf 122609640030256) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657363) (lf 1134996725959720976) (lf 7969822200036403380274) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 927833892416241688) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 9298239982621621616704) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 1099000917913403462) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069845) (lf 95668450787374) (lf 51129237069845) (lf 51129237069845)) (node (lf 1024065) (lf 6715398554930970476572) (lf 1024065) (lf 1024065)) (node (lf 1925351) (lf 122604942131212) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 76970377740300) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 4563796004) (lf 7305658333200028598407)) (node (lf 127005338443943) (lf 1008923977362178134) (lf 127005338443943) (lf 127005338443943)) (node (lf 15839346828) (lf 1135024765116842070) (lf 15839346828) (lf 15839346828)) (node (lf 16040911023) (lf 860285396503117862) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 3506553) (lf 8117540263416377835562) (lf 13892706443)) (node (lf 62126769446959) (lf 927820693310439440) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215052822) (lf 1135024762163740724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 1004418177570586674) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 981891931351760920) (lf 129749620490308) (lf 12282159251)) (node (lf 66524279136281) (lf 963853888912785432) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 8855419057754612645974) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653533) (lf 122610042863704) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990878240020267148) (lf 107214866432052) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362543153) (lf 1134992876326256668) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 105013292859412) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 972854492306014220) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 7453250299084138692628) (lf 1204357)) (node (lf 1826959) (lf 927841589735833654) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 8265123215508996046876) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 1062930883168428052) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10268844169) (lf 3490135) (lf 6979878948) (lf 10268844169)) (node (lf 129204361715851) (lf 756688309945827344) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192783) (lf 9297978763947629002798) (lf 62128917192783) (lf 62128917192783)) (node (lf 17181843692) (lf 105014769516586) (lf 17181843692) (lf 17181843692))) (node (node (lf 87970662170764) (lf 92368640958480) (lf 1098979471933243440) (lf 87970662170764)) (node (lf 8929061901273685835922) (lf 8855301925681393827856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101272279) (lf 8855401025763917086774) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955257345633878072) (lf 14965932100) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 88520954912905) (lf 927848736091652124) (lf 88520954912905) (lf 88520954912905)) (node (lf 9150449853405433495704) (lf 9150512885654113337368) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1827023) (lf 14966128703) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 990866690986868744) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 7969822183543728963604) (lf 4630585349)) (node (lf 15100813469) (lf 1116994973108994106) (lf 15100813469) (lf 15100813469)) (node (lf 1622152) (lf 102265856147508) (lf 1622152) (lf 1622152)) (node (lf 16040943787) (lf 14965833764) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3473761) (lf 8707628905994274553894) (lf 11476787339)) (node (lf 7315218445) (lf 7600761199080276983824) (lf 7315218445) (lf 7315218445)) (node (lf 16309215443) (lf 9150666020136072118318) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 12818350128) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 927831143100301328) (lf 129749620490288) (lf 14161240211)) (node (lf 64325255864341) (lf 9298275985030361579536) (lf 64325255864341) (lf 64325255864341)) (node (lf 50033349713947) (lf 8265069192104676802624) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 134153237332036) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 117659019796566) (lf 6107144219) (lf 6107144219)) (node (lf 4362559517) (lf 9298275989428408090648) (lf 4362559517) (lf 4362559517)) (node (lf 942183) (lf 74773770788872) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 972854491231846412) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 93463052107812) (lf 4764852231)) (node (lf 6778429477) (lf 1008919572671741987) (lf 6778429477) (lf 6778429477)) (node (lf 14698504331) (lf 981890283158061120) (lf 14698504331) (lf 14698504331)) (node (lf 1135039063399416036) (lf 122610311200804) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 3375473) (lf 1062942977795948586) (lf 702640716170477700)) (node (lf 96218744414351) (lf 783705503489703952) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482261) (lf 1080969471201902644) (lf 16443482261) (lf 16443482261)) (node (lf 16980549861) (lf 12818645040) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537345173) (lf 107213659242520) (lf 101160439021624) (lf 10537345173)) (node (lf 100617327796375) (lf 1080956279747117080) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 8855401038958056620110) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084829) (lf 990902975072010314) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6241361933) (lf 878307492130979886) (lf 6241361933) (lf 6241361933)) (node (lf 8389042205) (lf 8855220867485170778140) (lf 8389042205) (lf 8389042205)) (node (lf 1990891) (lf 76972189843468) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 76972793659404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 3457359) (lf 115454224236580) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 1117012567442522202) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 1080987067146436704) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946257) (lf 105014501081126) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 1062942977796407338) (lf 7600842263877932630150)) (node (lf 7583703057) (lf 1080943082922737680) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061571270) (lf 1080987063388209204) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 1099000916571226162) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 1116999920173121560) (lf 118754235842640) (lf 14429905047)) (node (lf 66524816023577) (lf 1116976278525083672) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304989) (lf 9150593984532266614870) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606975708) (lf 122610311299164) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778273) (lf 113262784528436) (lf 778273) (lf 778273)) (node (lf 1153027620231119008) (lf 8043618171436002656284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443613413) (lf 860280997248581652) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 765693303332306964) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 81368424251412) (lf 1204359)) (node (lf 2214830097) (lf 1080963977066709046) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 9150666010240467468316) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361844068098148) (lf 105014769303588) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1138699) (lf 3227993) (lf 1062960569982205988) (lf 1138699)) (node (lf 1053937981793255562) (lf 7084234350616960499728) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271053890756686) (lf 8265006131814288850990) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7986896979) (lf 1004413778987139114) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 79168327147536) (lf 120952453627952) (lf 3422724115)) (node (lf 64325255864371) (lf 8855364976076177129488) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101272217) (lf 9150666024534118629430) (lf 15101272217) (lf 15101272217)) (node (lf 141303956283609) (lf 118760074313796) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 119307280490633) (lf 1116999920441557020) (lf 119307280490633) (lf 119307280490633)) (node (lf 32439015923739) (lf 8855401009271242670104) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537232) (lf 122604673597448) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023663) (lf 666609716033650700) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 81370840432660) (lf 2483200005)) (node (lf 12953329809) (lf 927848738507571264) (lf 12953329809) (lf 12953329809)) (node (lf 58829979639883) (lf 131952670539828) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234301610) (lf 111063492804644) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3162467) (lf 1062940778772693030) (lf 13624500363)) (node (lf 401421) (lf 9150287701274697891856) (lf 401421) (lf 401421)) (node (lf 120410953375891) (lf 864791188308672564) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867061) (lf 122608834625584) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944596496403) (lf 1008885487810928656) (lf 118754235842608) (lf 15944596496403)) (node (lf 64324987297813) (lf 8043483061248158040088) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 8265105220901695832128) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 1004413780866187334) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 123158389915744) (lf 12550643867) (lf 12550643867)) (node (lf 8389091381) (lf 864783497901375516) (lf 8389091381) (lf 8389091381)) (node (lf 876579) (lf 860268902083624972) (lf 876579) (lf 876579)) (node (lf 17249050873) (lf 7969741114352389636108) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 945849385739436068) (lf 10134560903)) (node (lf 56628540203047) (lf 1080977171206242382) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509461643) (lf 1135012670488936512) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449731119) (lf 129755190755364) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 3539313) (lf 8117369126630537445418) (lf 5301723147)) (node (lf 1071961176664260774) (lf 7895990169053459496976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134155184259220) (lf 1008919572671742004) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147495) (lf 129749620613168) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 107212584681496) (lf 101162049732664) (lf 1237015)) (node (lf 9076653869361651826838) (lf 7084333434206809341976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846489067548) (lf 9150566958536455831630) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727329366109) (lf 122610042732624) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88521223348365) (lf 1080971124630487086) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 837755296490618908) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 945860934504169484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 7969822179145682452492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188963496839159812) (lf 3211601) (lf 129749620228132) (lf 1188963496839159812)) (node (lf 8486322024707295297670) (lf 1080987068958376032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 1135039058768003184) (lf 43435743043599) (lf 43435743043599)) (node (lf 70926084186193) (lf 122606687223846) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 44533509398541) (lf 3441023) (lf 97863514603568) (lf 44533509398541)) (node (lf 32439284441139) (lf 7600878292670588829712) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 1135039055815114804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 1004413779926663224) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 18143619751945) (lf 1135014318682636312) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184567) (lf 8264961083723387158552) (lf 136902151184567) (lf 136902151184567)) (node (lf 2072797) (lf 8855446081551400173658) (lf 2072797) (lf 2072797)) (node (lf 1056887) (lf 1099008066416705644) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 123158389325876) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 8265006121918684200988) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 122605479002132) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 81368424153108) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p33113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210c44bc8bb112d21064768840a51f08e408c528d837e079a945c6c5082a239643088e4a513047c2095287846a0fe2942c23b07f14a0e3fe88e4a503019493e827a8c93192432785de8e630184398527f80da1844217527d81e203b4016527b8b121ef42d052798a3a15d42d55029a05207447ea527787d603a48e052758e8a0eaa2d2c5890b4949ce33186610bbd49c61f4816b06b149be45a88eb91da23aa936d26d169a0db45a5526d86ee0dbc622526b80c249a6023809ca4cf046c42c441387fe01040a592270825497e92f8b58a4cb165437a842b09f9498e11e852703554986204863d0bbd0eb61f383aca4bf31741b58c4ca4bb4944118820903d5496e9299254a4b3007c04e5257862e00b414981c7075d4956030827ca4a7183c30587a88603093418052518462069a927c2f119450b2e16082cb1f5149363a283ac87ef1f141fb524b8c3601ec924c8cf0fdb22bc3f65247a25644bc23b9138a48b161492043af87ce0eba921c3e70e8a0eba920c1bf03d948fe31e80bf05410b8e1f582e2a47b0f9411a83f2a477179c30d523985be48de337866b0bbd48d6272850c8b5f1f342d75233982603145944cc3968603145544b7b8bce104a5b3cb7b16ce48cc65f8377198548ce1b5836f19b12d9e5bd8b7716ce0db45b552318f2e1e34397522f82da13ea916c1ff041206a2915c6ab09b5218645788608ffb22bc3fe522987fe074c8eb91e7244f218c3ffc84d0ffd468e30891a2a44b1e743cc879704ee0d8410882e4a3d30f943e891e8a4471f143bc52218fa2487e12183f885a719741f182f101b60b4a90ec0e9022d486e3e283f8a43316243dc849d0b45485e11f83f888230ffc2f68410a42b101c2cb8595085d47fe12091fe90671f44908411b91e620ca08ac11b04060452909d01f03064472908c591048616ba0d8c0eb022506b60d682010361483e09c84c2869b0f841a64077806e104403b87e78fce216a8f7c3dd23dd483601b8410a417101c03380f5085d47de203859723ee39fa904c3512345481e01691a506160d72902c59502ea480e01681bb0431209e47e8826901323e440451bf8a1246fa3a0c7410e7e177a900c23f23ff03a408c427b849e09ea8d1c24f23450fee1f287cb06fe0fea8fec3e507f547ee203823f0232019c075842ea3f306dc29e51bd8b2e03d48de4491880e0b8c24891f780da10ba8fac747097615228f9c853117322ec45c51f1847e04628f7c22f07e147b6024812b00591d361f3874d0cc21ea28f5c5210e4d47a612183fa83e31adc09c831283df07bc0ff81f0a3cf0cac08f814ca3cb17a412c51e38c0e016c21151db80f2459e40b87e791ea1f9a8a7c6670d251cc603684388e5b1cc43c7872ca1c71f043b947df8fbe10ea861c89311fa20023efd08f0fbe430c7ef80b321c5430e162908e881b0ffc20647df8fbe456281bc12d00591f7e847804307fe091c8ed91670bc2430c0239037067e475c43087df10360962861d08f0086091c86191db22ce17842e685cb005a105443087df1036096419f8329206e04b48a7441587fe10528f0c2310355477e33e8618a187430c847804322b1477606b81db03be08628aec85d11a7239c46950c3a2ba423c03090c30492476c8b385e106760962871d0e3054a443a8aec06322ba456440d87df10c210042f08412a3b7423c2fb9165057a443a3edc7db11c61b1a8ecc6f902ee0d72437c86f11e621620c7c197031e08628ebc5f1008210528eac6b50e9e0c528e9c1210299474637c817709f5473e11181fd0b42202c47e88b0a39b05348e5c8190ff723543fd51c982c61b840c58715238f201c45d88eea38b199434951c384060804171879f06bd470633382e2a37f0f840b086e3069e1c5441f88fd11d146ee3a18548a36b02cc06b46978b2216ba348c6910f221a5a003c007000a46ea095c12b0252086240fd1b5103d46f633884908efb0fac33882e285c30fac170477b8ef61e343be519584a646528ddc69d060120962cb84908fc71f8c412486d915e21b2432c8f310dd1f5e3eb8864a373001c000860304c946de43291b591e623228d9c86710e146c60b68218911f1f6c447400980120004465c60108411f663ec88caa35f186c2db86c2906f1f6c41b48678fb2219a410c82111ea20d28d6c8f510410b761f582dca35723cc40f51a98c06186a8d3c8b70feb236c3fa417582e205d401651a582e605bc016416982d2059c01643f987ca0fe28d1c06d04f946862c9844f0921467e11a83f89a1b04b4189408b8102022c0164b8397060dcc1b28c4c970731741b48c4496f72e0c686837506d22dea686cb831a1a0d9c5c64b8386e60d941b88b82a33b3f2c7e182c921ad3f2e15e82bb054a3f2a8cdcfa920fe0adc8285199a15a41e41618fb6a16742cc84082c31f79465e16482bd1fb545a6341868122d1465609686ad0625464e100820903d94646101820b03d9463e1a88392a31b093c2e8830904fd420e841833106320cb4844518ba3160cc41969080a30f1e543c681bf0759277e4ef8a4b126a0bc44eb49dfa30e277c1768948a2a304b401685db0629420e8a883250676420a8a8d095064245428c5d06d0676445a8c4c37106e625da8c3c2ef05f224728c2c7950f26460e03280690431460617782f915c9103e1ff840ea2ff0ad416082c720a1) (ReplayFast.packedGroup 6 0x1a229a2c61b26871f6440b53419172169299fc22b045a336495ad22119f133ce2a791930a024ad42a881ff046233cc5bb850519da12d42a4879709f54ad62a78551256a07b299ec0db0cba4a6a99dc5570f62168a99cc7c525094cde3e685aca66b18cc14e533381a64bda7e3c2bb1f8d46c62ca91b0a6631904235532f8f9e1a52996c155029e00b2995c26b06be08448e0532980e210ea976c7c325d94c9e2bd9325846e4ba2991c74303824b9a961d2c30d114c862d292a1a542062a98fc0d502b607a298ec25b050d4b1e3e192c6a6370b74171866b05414c6620b8436a62f194c34852e58af21f0c9725315a23641d4989c5f52623010c987c40d04b24c3640e8862a617469c2d25309a34a0d7a96fc7c30af24b7a983c74f0a994c1617492a9191d4c0e11d838723f94c0604c9200a5ff059427752fd82d60d7297dcfb51f8e0a947e852f985260b7297bc09902294bd60758118a5e7109c2ef52f180c209ea977c11708ce209285ac2b121694bb611b857d0b59487e3e6921ea5d707042a552e98a3a16a2973c44f0a954b9612185aca5c7034c11992d6a45308dc91452e183961d3c2a552df8a3a169a96ec42509264b6e3cf84fca5b3090495b52d781d6045a96ac7f710a54b4e07482e0a5a3042424180c3087a11c2967c6550dae1dca8e2cce30ca64712966c0e925814b2e0d6816b07211b2647286c8a5774aec08448df90aa237a964c2410b594b1e12088fca5874b0c2d252c58b464b0e45c88dca583199c17052bf8ce20b8295ec88f10bd4aee06e8ce2a45315ec2d651a18cca46849148824a57305440d552b78a3a1a5a95ac1c119e54ace3f088b0a563017402f8218a55f054c01648118fba2042953c23b23f94a7e0fe88c6a537042434487f911bd4a063328492a4f3035c92fc01d0139496e2f8928a8b8723542e152578462148c94f5239884a13f2914ccf3087a1cd4473520d8cca1a52903d06f0be242028fcc5570b4147de33382dea3cf04e435b8314a3cb0fac94d51dd84a6495a248c3eb0921473e02491dca3930fa490351c38b12473a8d7c5e5235d46fe1f59238a2a3093c92d407787fe01da5bdc50723912416127928092070dbc8df490184a6454247fc235254d23f62c8927891f300dc5bd42cb858e0b2a47bd26d24bd23d62ca91f691e70ffc90648ed808248a2473c58b23f1236e10291c29197100446548bb848e4792457c04123cd229e37591ea87e30f741f8444d880611322d1c5890b45107e200841e88471004211434f87c20d3a133c24904cd098e124826284cb0924132426184920982134c24904d11126201844886970f841a542d587c60b5212cc24704b10c1612683048607093418148578082103a258c405096110862008420895b101425644af880a12ba29ec58b0a79120e2c78482901b215c406485590ae2152422c85710891fe642b87f883fb22ec0fe4879917621e2426c8bb114d1fde45d87f6900f22ec4034011909a0042418c84d10612076426881c8fe321343f847ef909a1fba41dc84d10751f7645787dc910b22bc44248d991b6236243bc8db10ed2256476889491c723e447b48a591f22292425c8f9109520f647c883c918723f446147e191fa1f82451c8fd1145224e47e889290eb23f443a483f91fa20fa46ac8d511c522b646a88ac91432354450484991aa2122455c8e7115522064738880913b23d444e487f91ea21fa423c8f5108d22fe47988be8fab23cc3ea488991e622223c5c9010f1523ee482878a918f240c3c548c591fe1e2a461c8fb0f15170e46185c2918323042e148bf917e170a409c8c70b85204646285c283fb20440fe480f901e07f2406c81303f9202e40681fc8fc3202c0fe40118fc200423eec7dd00211f563ea8010874b0f7c1d2453b8b1614ea276c58d09d913be2c684ee890b163c24244478806111a225c4030895111620184448967101425945a18b1216822cfc5890b3d49ee117927aa4eb0f9c93a51bb8b2646ea2d7c5910b5d0fde1f283f6a4ab093c92a522f8b2a48ba930c25124c149361f3924ca41318449045219845a48628f7c7bd23dd487611f921ca41f1adc90751d787fe475a8eac25323a9478e20091e2a3eb164c8fa51c187d6470216fc3eb05bd0b961f582e4892b165c24a429b84a20a6a14fc251053d0a76128829c8a8b164c2a2446188121182686c2531a19123e2cb848e891b165c24644938b2e124a1adc3e906b50d7e1f4835e86c30fa41b043b187ce0ec21d5c3e707550ea61f383a884fb093c13e427f849e09fa150c25105410c3e129830e8627094c18944c38816130a13cc24f04f113fe2ca84fe89fb165427e44fb8b2a13ea1acc3e906b10d761f4835ca33f0f9c8cf431784a60c5a188c25306210c56129831485470944151442f880e10ba27bc59509ed13e62ca84f887eb0f941fa43f387ca0fca2d5c5910b55468633291a08a9b164c2a645498b2615222a3c5930a8d152e2c9854a8b5316442d445a78b22169a2d6c5910b5949fe203927ea47f094491f52ad846a486a8e8c59523a107c612981f0a3b30fa48ec52ab808e49640ae52a98cce1a52953c0d324394a9608c806504f54a8e0c392a1916a20164768804a53f055c0d4529d842e1ea294dc12f025648bc90552998082105294bc14d244e105294ac12108254a4e2e886d8a523)) (q (ReplayFast.packedGroup 6 0x8a428493209a63160498f81ed03d603349574d2d87ce06fc10c4b0d837e0eba22ac4550a9515be3c68694874b2edc2a88ba8836335a40d8849d1aca34c4976931716420e942b7829507762c32540c26b05c915be4a6894b0b0a15ba0d8c3a525da4c5c6b28b210b0a34c45418a81036215be3a281bf249a1de43bd86ad0f22124c412842708a24e3a0d8d2ed262e06c469643a59ad24bb498b8d65164215bc10180ef01e603d49c59393274a12745418d81206e4c8c69683f7051e1cf40dc837b074a347417f8294a06f082c2c29036a727082c2c2894b129a06c45869037a06e49320d8c3bb036135a697693171aca2c842c28a89151635a4105820301de03cc8c881eb01aa4aba6b4d31725da359459085851a6211cc5458a890b0a033406a8d69237a4e7c2288429084e00b40dd92e9249a1dec186938f8dae177a6b4cced26ae4e3c14a4d65a5c63592676c29f0cd233b2698cd311acb4bb498b933316432c846c38b33093235a2590cb21093a126c6b24b21965e125c5904d31a62e4bb495692e3272616149cb8d31272a4e7c9cd4d31a73e34c46a6539f8ce203d42494d31876a34c49cdd35723224bcc05f848ea72f4bb423380cd237a4bcc9ab93951a9a4e7c5995395a6464e5458c5393a7264bb498b92ad272e4e6c991939f1a994c8e24e9322a74b2a0424e8a88a747239436153a1855e38929cfd323093a0ed4698539d878e0a5281bc203232207ac06a9036a73716149ab92f3017e0334236530582ca4c129cbc585272e4e66066845308d94e5e9568b1925e64d5c9cac3b516194e4e2c2840725d219c407a91bd15f206fc92682e308ce114c12881ef025a09b40ad802ca7234dd4841538f877634c29c6c0b325e54e2e659849d15c9282e5058414a713026408c53239a920ed469652f38c660a7a2b7c56f26454b3e0df924c90530d9458343a585a620a41d24c8f8afe1d0c2278c8f259e1514235820b09761934979848e91af230c46b51a7a34e04229b4c7b9045a4da29c3c15102b200b29c2c04501ad4e0e25a84faa70317dc36c537f80a2099a992c67126494df616e821106c14dee241937990ee22da9bbc58126a94dd6096830ea6e705dc27e5371908a23ea9afc4c309bd4d6e93e82e2a67f102c2048546a66f148c0d5532581ea0b8a982c6e706994ba68de923f15f14b9e00f815ca57f15cc97452b5889e490a922c0710215490e3c687910a96212e10588249053212c4144d018ad2152a67ec04901ad33e6105854a91831f644604cd984d60b8c620c21106bd2be607a92be9417186c504c7d910b5228e038935e852b0a545048af8852b0a545058d00852b228c92181b1052a310467c4a0b914606c41e7934d19b1282645182332486282c50480d319c707bc8c881ed256a044a14ac237266d06c667e924515f20a5467188a30466490c5058a0901a606c40f781ed256b011c0419360852b228c1199243052a125c9748cf8a48b490c4518295093a4c9467c52438b02228a8e2c047256200b25f6d2b10139228e4518cd9079a2fb28d0c20b023133b631e8824991f1d0c9734c418f82323a47fc44f0a3a16a42d381ff0f1a152a451c8a317da0f6490d8d0091472fb457c88ff1146340247fc8ff19fa1f3c6478cf904863102647c29509324712451c8ff19fa087c14a8c410406090c11d8cf916ee12643d8855719c619948d08493114610944588ced0a0a1682620c8ff269633f247fc295093a4ad214ac295267e08cc47f924319b2310417382f5191e33f407491c1023209ac140809516ce0ae4846524391fe0a5499f823326c60fcc1fc8cfd0f220bac6208c8f01d23b169ad9200999b05ac0d548ff852a4cfc1198a0b14123b2476288ff19b20f3c1da8d01199a06fc3a283ad2486491406480cf260a0a7c074811904324ac4098802ca48b08cc92248ff852a4cfc119921b26c60fe46808cfd0f1a0f0c3228ccd226e06fc1d7863301a623fc14f80e5022d4cfe99f8bed052a486c1e68cd8a67f34041ec8bec8b5b11a42d648a5914a22ca8a7c0dd02110a5657c829519b20bcc1e683cf076a2fb46808ccd037e490c8a780b3260a0a7c99f936f8cce4db63e08694a67f0a5466c8af9267e33f29b5d30d08294cfe17983cd17da0ed466681bf079e3404921914f01664c1414f80c325da33e43de933f2576190423391bd19c64da632d929b81ba4a6a982c633257744dc1639074a29f0bcc679cfd1058a41d214acaf9244233e48a78235255a4d341fc8d0119fa1e3417b8cf30c8a323c89b83c3199a06fc1d782950cae17dc83a9139058a1d8c95d8fd0a29f2be49b48cfd0f9e0fe40ff930517da2be40628fd107b20f046808ccd0ca6490c8a786930166198414f536997da2be406282f71fa20f641e08d01199a1f141fc81ff248646d4024902503aa15fc899536784060fe295dc0c3267e486489988b708ca1fd48de92baa6cb224c45885a484eb09d4183802ca6c71f3c90b5361837606f4016535f84b60a2a9aec1c304314d6e14082e2a43708fc90d5359838207b246bc8d70d114d5e0df9242a6ab06ec9a9c15303d54cf620b848499e71ee411693470b4a48643228cf301864cf29a3c65d01b622c445b88270fea2364169934702114d463c787970ef14d3e37887a88d631ac43d4534d846a4d2e3e783f8a69308d49205347856e) (ReplayFast.packedGroup 6 0x3aac6fb8dbf2802377c0908d8f00860f9c1f483e5067e1a6c12c83db103620643fe88d5029605343628d030d8d37de6fb93cf285a3b8415293fb1d5d4f3e19f93109bef0f9c1f48df7062137f602893ce9bef37f42eb9423054a37da681c36f06ee0f1468143db867e0f6aa16c3e707d2386a29eceab1e550f6e12c869b024210146ce824907b6205440d881911121ff446a84b10966474c0a586c50d8e141c37081630e6a15540db821d0f5a1c545bd88ef00a221340fe87d5014e14f2a13c3e707d24dd2a11c3e707d6509aa10c05100f53aae1f383e926ea3aaa788c7050d893aae75583e707d20fac18783110046175c1518df7054a37f2755ceab26d60f9c1f483eb067e0c3c18880230bae1ab41518eaf054a3b82755c2fd07ce0fa4755937528520cfc7034eaba8023c642028dd51b3a180c12483e707d20fac18793750622008c70386990bae00fc15188bb1d2e205445f86250c563cc42338f109d2b3a5c1678eb69c730f9c1f58633284d37ce051852f0895367671c94551be6501ca118e95284238e41528edd1c720a9471c8eab0bd237cc6ce88bb1036218420a8eb6a84b1804029861900f2126c2105421a84a5084a118e391be60ac474ad42d1d2950963208e39284a37caa31c67b0c315186300944aa8bf01e49248618a8bb1c2c30d544b8d061862a11d45d289638e475585e9082a218c40e945d1c72508c755545d9c725156021944ba89638e2755cdf31dae38e415294071d5538e6a2a8e331be6389471c8e590cfa178c1f483eb00c209fc2fd945b8c3250de4678861081938e6a1b8df32816396471c8e5f0c02516c71984670bce38fc72284771c4a002434187d711921862a2dd4371b8200f4719545985d20bcc65054578c02186258fc477163d50dea1b8e32a36746cc22454379be650f472c841510b61f64a1b54559be6502c21b545385e20be45af544b9d6e512c6f954518242052aa27c72b16cd513635585dea8970a94a038e96a8931bf43625447866a09623f3c037082a1f9c03c5445806e218c42d87ef0fb201ec1b7923aa8871fbc03d54418dfa2d9aa1fd3f5119d501e1f383e907d60a74a03829aa87b50f42f485e71c6550f679585f51cb150ee0b1938f2873471c0c35437a81638e43008e250c321a0c72253e7a7ce30d29f5c04327d60962a1ac05300f550ce3828294a86313543974eb38bae1b626ced42d1b3a38cc1908ee89b3b50b47598e2b1b3a0c947324d9d9d6650b471583191c5e36741918dee9b3b3a1c727940b1c7250c46ce8053006e3964300841510b2133c3eb8e4909ca108a759c3211d6550c614082789d6750b475982a527f23a529f5c8170fb24faaa17c053030201eaa16c3e707d20faca15c311061e174400f827ea8530f9c1f48f371c363ba2a13c0b3054550963ce83e70f4e0fa41f594250b9e18fc13f801d053550961f383eb057a0ac414e8e90a8470c8445d542187ce0faca0fc63d017e0a8aa0ec035065222ea460c8c10c35506e9a18618a833189445f53418c561122421d3411085505e2848d6ca68b17a49a288baa82b14146c054138be60ca412c54118a0e14245924b2996522aa42828b2ea81f163c07181fca81b2a741b68a9ea397047c19391ca8fbb1f7440d540b87d20faca04c61100da09faa03c5cf003a09faa02c601083d500e38186c4a8030f9c1f481390d6e0c5a9ffcd4d06de342a9fecb1905d2328a9fdc3e707d64fba9fcc3e707d64cd29fbccd705da323270dc6ad062137ce6f98e1a9cef0edc6674e6f8d3a1b1a6f9cdf31cde0c8473b4e8787d20f940d08723072539de74385e91cee4dae021936b11754fd64308414a7e72f845ef83b917dd4fc63818294a7df02cc14d51cb8296472c45d53ed807e4fb29f5c60124753a3638382949ce72dcc5b8855116f137ce1f383e907ca0c4418793750d5a04746f98e8d067e00fc2f98259103620643fe88d502964fac0bc86fd07262d9c73953ed82961fec40c8258a7d70f9c1f483110d321ab43628e8ca7d3235436252918dce05949db929109dd4f9e5a4836b18714f961b68c38a7c70e3c1c881a10e4d09e61f483eb00c209e29d8c50727614f86128824f05bd4f7e26084fea7bb1f1c34746b18d6a1ac29edc6cf0dae48da9ecc2410b5d4f5e1018824a48b19f49228438a6f708b406e937b0b494f56069823303d94f4e11d83f2a7a300d42f98335279f01ec8b38258a79b014401b807b0fce103a9e5c52308754c6637081630452061c4008893263213ba9e4c1cb0e9e15229e3c7bf0da61caa9e2c0e501ce00b29e1c5770f924eea9e0c23d11fb1f0c47e53bf8dee0d829dec7b10aa2168a9ddc2370b554ee61208696a30b1e448c282e2a29f08b424c914ea76f1b9c0b2834ea76b08fc9d9c38927594ec60b186e109d94ebe2fa8414a75b1f2c8fe53aba752211445e51ed816609448f6538b86de4e2a9d4c36f02c21b8c1a753a7a74e0b24161907ca74f3f5c15e8fb8a74b4e947e682bd1f594e9616482c320d93f867f082bb21253fce857914905763fca9cdc6e1271e23bc45c88970b4a07cc276519982ee08627f8d1991fe20b2415e8fd29fe3450415d8ff0a72f05dc27f532184524c829cac55116894e4e114818aa71f1b84388538b82c23592991c1370266086281bcbb70a062e8a6b4c1ed248206f41504d658f6a))) (q (q (ReplayFast.packedGroup 6 0x3d2493f8ee1025a0d841fc83929dc3165c2ca927f1d1205740238d57a79a36e25d1c79b0f261ddc5bb8e15067239725d0c01508c122460a592830d8d0e96448879b0f261ddc3c987a111221ca47be8f770b22164c5ce83a51742154435f8b7097433c1c3c9820716f20dcc8fe8b8e973b2ec45b986bf175d22464488b76967f2cfc5ce8ba50aae2eaa5cec5530aaa2ec25bbcf7700ee1644103820f0b262dcc5b885510aa62de459d86d316ee140c7b784d503d522467838077042616543d085971cba0ccc18d8e151de613548ca8f6f099e0d7c93f8f67022713947a440778f2616442ca82070b2601dc783811317362e744488f770aa22e8c6ab86d317422dbc1b991fd170d355e3cd87930eed224603b8f071e5e224426984c509a238547b38f7d024217c419b841291233cbc2ca811300ee3c1c3c987a11ede1cbc5d087071efa135c2658e151ece0104090885710c61ffc77c814a822701dc7838213040e3b84797811302ae38540d58041098a13447b38f7d0d36048419b88910961044e77080771e0e084c3c98595040e1e846ab8de90226148c7b781ab0e5e135c91987071ef9355e77087a50f2611a46ab4ef986663972770c0771dc2084c10393369dc33ddc78382130b2a081c2c981571dc23be47748f7d09aa06bc78c85530136319a78cc09b17853be62ca859319ce154c5f24ee19e0e16442ca8ce91dc213547be8ee9866a3972770c7930b22165410387a10e5e35dc1b991fd1a7d355e3468f611dc216542cb8ee91df2355c0898499164d227644e885a80ef01dc3d287930d292e463d287930d1d044e10b8207022501de5c885910b2a3b6c03b8d7505ea31a41c38d3e80ef2e4478c8f610b2e16546ab8217040e126403b8117164d3c665c88f6100ee3be610b8595040e165c24b849d02262c72774c2170b22165410385971aaa35d424d8b250227025c0894ee19ec216442ca859700ee35546ba849b164a3abe04b93ca80ef3d842ca85971d5e3ddc23484651ef63cbc7ad85ed1dc2125c24e8b1d012e01dc21b4ee18b2a165c6ab849908ee2c9c7a4809700ef49fc6dc8e8900a201da757c59b1d57148c7b74e958b2216542c985971ada35bc24b8d5297231e943c986950b2e16545c88591173a2e7c24b8f609c8b218c3f78e449d1b371415c8dce9c8b3914a1a4e87825e130a732c6750cad39662848e558a0e33a2727c40b241d392619f82588f3b18643ce80789c8b216c3ec88630fde21643eb8601284a34a4029861900f2196c17b8225253537766ee927f1b8d15f63e1857d277538fe3a781cb075d38e6351873706050e2e11d838b23f938be1278284967f2cfc9ca8b409c571f1c3974e1f94121862703c5e728b938061a8918d062537de1cd82a09bdf016c1324deb8b7a12ca6efc7030a15370619e81d123a536fe3a185449b1f07042a64d2f8c0601441324d298c02014c2104d2386a209f2687c60326fd340e1a88312912322443ff814a997b02f405f83ae990b1be49cb45b3885e018c21d42a3a57a1052003c007054616cc6428321262532162fa80431c022fde19c930e907317d402182588b67001c1518dd51dd2367470385b3068a3be4193803f107209642f78f311c720ab474b48399dd2381c08f8327007e0fa41f288151036206440b88890ffa23543ec814d029607540bc8f2510723cdc1c985f30d3a512241cc11f1b3a132c2688f191e3e1a942588507287a46a479545b3807e0c9c08f8d9d17ee16ca410c5f30d3a0964180811b102916ce41c881504b216cc2d883011042098a41cd1ab023620e25fbd3fb1d29211e2fa936a9077049c35284b28f47060c03d479d85e209923cac5f507b7010c20a43b98f6e1c441f8826190aa23c2003c2a31c5637040038def064636741f383eb27f6387c1ce83b8800f0a8c7198dc1000e38bc715879d0f2a0fa41f283db064a399413083bf073a0bfc1d98e1f1a1e38e426b877884c30c947328e870f3a0f9c3ca8205041a0f9426784d71c92152472a85ab0f46055c423883b0ef2098469183c917ed211e1f383e507960f5c5fa483b9a5234bc2a98bfa8f4738cc6ce83e907ca0e4c37e943d1cb2180c29ed43724750f6e1f382a31c5637049fd8e1f073a36741f583b98a7a321218cc3031076204a130c77108ce39542978e3e80ab092405280550021001e7158d9d068a370400385ed1cbe0c6471c8e1f073a0f9c1f48cbc800f38ac1ed8def0632001c0bc83630f2a0fa43d183e504c239941dc8e490992513a1dcc69d02f236741a283e907ca049c180811b11c2510436242619b3a0d142678e49024e340a003cdef06c61e543d18007024e39242678e650992393c3958e8c800f37bc6ce8345000e09846818e6484c336741a2869d0771001e6ce83450002340c7328007106a46b44238e2504c20b9c1bc4d03899e3924352830124ce10321edc3db1b811f8e3f188629073098c2db830087b738947228e2b063a36741a287a70f2a0fa41ed8e5f0d261a0466043db9c560c746ce834507d20fac71c8e1f059e320a1dcc30127ea20e2151c3db28020f9c1f4830f26ea0c4401186ad07ce175c1f582a31c3e39946f78d9d067a0ee429ec2cf1c490ee61f383eb07ca321464384df07720edc648858317990f6e17e83db0bea17cca1443dba84e14f46fb83db285a37aa1edc53d284e) (ReplayFast.packedGroup 6 0x1a6c44885f1082a217c46a80770b22165470a80c702461b1c2758f7709a639647b74123818e38547be88130d36129c44885f1082a217c4568859111246ac3eb83ff00ee05e46cb879b0f2616442ca85870b26165c1ba86bf0fe23ddc29785331eb62ddc75681230abe073410e84d90a0209a42588d79023a1dcc3268ba102b909a612581630dc212ac0c3880111261f8427780a500ae1f52091c07704521ed42848b7b0b2a01dc28487b50452365c2c385970962002c09181871002201c3f088ef0e2a1b7c37184231e9249fc74482d104d11fc67be86bf00ee16442ca84d31ede141c284857f1af1031e7be88130d3622442f8841510be235443187f10d861b1427580c70ec23dea063cf7707ae11a42318de91ec23d6c051880f018d13ae297875f1eb63dec5bb84671d5a13ac6f448139efa17c420a885f11aa216408d88630b2a164c7b3840b241e3bcc34e8b991c2a13247b78ba910261b125d4cf7d00ee141c28488130b2216546744b998d3a1ffc2f8832b115e047c36383c5060522467be85f1082a217c46a88630ffe216408d83ff00ee365c2ca859317323d9c205920f1de6093434e88911eee2ea42648e15065622bc08f86c5043a073c1808d570aae1b1a6abc5910b2a161c2c985971ada356c0b293b101be2ec644a880a975301dc3c985910b2a1e842c98f6f0e4e2ea4a0a8d70975316442ca8593175122467be85950b26102c9078ef30d3a217c46a85f100ee164426288911ede1b145d4c507282d2e667be85f1082a217c46a8859111201dc34d84ad0966048470a8b991eee2ec45d486c30a0e355a5d8cf7d00ee1e4c3d083630e522ec42828d5789a63dba5d8c5910b26360426987071edd2ea67bb8e151efa01dc3c985910f42164c5d18cf109a61afc3938d809747058c11485050f624a8c2d04b9980ee3df42f8841510be129c34d8859111212cc090854f1c2a0474456817909b22e64023815d039a1d8c2ae4b998be21054431881d1ce617c420a885911121a6c259812100ee12b442f8ee90ec6140445688d50be2156498c86c296f72dec038931880ef3974163807690270ca472e44e780c64852070d443102501de79780e11d562e8c6f48f7b0b2a164c03b8e150082139c205920f1de6047c5cc885689cf140423484da80ef2ea42738f5b01c201dc10985950f42165c26b84cf1eee3d9c72e852f09ca010c7a4840f24fe2164744888910763bcc8ca835f033a355a5d4cba31bd23dec5d88ba88fb71f6c42f4bb18a9e3df40708f2f0be22ec472e8043082a218c40e8e731dd20ca47838ef303423c6426c4e7384b239725d8cf2f1efa16542c98e1509be01048eb840b241e218c77987ff023e0cac0a54bab8be2104a5d4c4691eed2e7623f814a89cf16542c9859709ce3d9c5ce8e15025e132426185d10bae118400e921508652e765ce8de90b2a164c20484e71ece483c779859717523dec318846308c23cbc7bb802311da130c3558f7c97532ddc7568b9d174b0adc6f44b9d8b2a164c20484e71ece483c779811f08ce3dec79785ed008210545ccc8630ffe052c4bcc3271cb9139e03b85970b26139c6f480b508c2173c089852301c1044e2ca85971ede16cc08944e792f23dec2738b778b26165c5a1c0bf0c7a118259fc12d12fb1ab418a49798b26165c3188461017e13ac756480f81fe3b6a275c2af1cb911fe3fd847d90be103a1d2c4eb09d211fc23e929e81c30e940708f6f09a638542688f7d098a3d9c0908f2f0082475c43187ff02961e0619f8e5c828f007406b40e1874a160428080e100ee1e4c3d08f2f028e3df45bb87270be21e042818b4312ee103442f88d5101e0f5c36248918b2a164c90784cd1de60cac70a480f8b2a164c254869d1ece483c7794781828e3df43d085010f261c9c07087530b222e720a3cf2f074a038426b84cb1c2a3d9c0208121028e215c43187ff07ae052a273c2b71d59051e02081490ff6217c42b40e1974a385459f8f7b074a153c03b8d970b22161c2c985970afe16045d5897912fa2e645d88b45036e088c0a384cb09a23cbc7b38f6f0082104409084e509ce216406f87e1101e22c443b80e1090a1e042d140e18b222ec42cb8b990f4a1e4c24b868d1769037e06f80e10fa9051e2c883a50afe2ec42c08b450446164c5d58ba51c2a2cfc7bd80770f261e847be85eb17521bf439384c511223cbc7b38147082212a49d14bb791aa1b0a5d4c59117620e942a780770b2a2edc81b86e10f6a3dbc2d08891116a0cdc4758714974b0e943c985910b2a1e842bf84d309ae2ec47b78727206d22462628f2f1ece01042f881210d3622425bbc5910b262e9403b87930f423dbc3938ba8967f0e942bf83a51ec211a410b8591040e165c5cc8bb10932045c55543a58b22081c10785930b2e3ddc1d28b3f16ee2e645d88e7303d2034c55584991ec139ce5bb83a51eee16445d88e7309aa3dbc2cd8f6096ef39cc1ea8b769ce73ddc1d28e731efa0cec72e4e738b22164c7394f198b2a164c7274ef98046007c09692151de6173c41d84610a5e3d6a770cde91747397415d8eda874b3ddc03b879b0f261644103820f0b261ddc3bc8ba3074a07b42338f5b099e3d9c36984d50a5e3dbc5d28ba98a062ea21d2cba30f361e4c3bb83a500ee084c2ca82070f42165c26a8f6f0da6133c7b38f2f09ca)) (q (ReplayFast.packedGroup 6 0x165c08b8b211c8d09a623b82688d3f004423e84d71cd11a362ca859700a6014433fcf4d24fe3a2a33bc7030c0b134c72945c18c660a822cec62b117d14de30186010a63387493f8e3c89d708bc3de83f123e649ea23ec47d1c1512be38188c088fb00f400785e7082a216c3ec847b1c2218643418dfe88f716542cb86030c0237d493f8e0c88f311e438287031e0911e67ba870b1e1511062ca85970c06180473e927f1e7d10864378414883b200444984ee85a3126406e822d2616042a12ec5950b2e180c30081cf9cf249fc787417da4fe10e2091c5950b2e3a0c93f8f44818f105c21940ab8b2a165c747927f1e9d02a62ca85931d0d029e2ca85970c061804742927f1e8d01de319865680b314bc41d4057825a0c5202ac35123290046061846c801f3b847b08f2f014e003c7b784d51c2a01042688f77081e21644448865098e3d9c090805500223d6c2978477096616f422240119e5e029c0078f6f09aa385402084d11eee103c02a885b10fe2164444886300ee015c0b184c71ece04841ff8d970b0e2ddc756824b015201642db841d083212cc0088533014a20341148225094101660548f2f0b26119c7bd85ed16ee3ab4312824b0f4a1e4c34680a7001e3dbc2638f6700ae135470a804109a23ddc207805509d2217c456885900ee058c09083ff0d76365c2c885870b2e016445f86a10156031c2ad8d5b043a073c06f880c818f161c2c985970b3a230c474870d018e125c2908d5e818f14846c140ab8b26165c23d80c681533cbc2c984671ef617b45bb8ead0c4a092c3d287930d1a029c0078f6f098e3d9c02b84d51c2a01042688f77081e0154274885b10fe217c4568859111204841ff8d970b0e165c0548059117e1a84055859d05a223ec063c6771ab902ae2c885870b2615646bf875d0cee23ea054c4e90b6e181420c84b30a6223ec2ce867f093d0156431885900ee015c0b180a7001e3dbc2688f77098e3d9c2ca85971e9249fc7448249015214bc02c8f5b0dca015444c84ee8153165c2ca8f4924fe3a24124885f115a2164444886510c601dc02b81631e5e029c0078f6f09aa385402084d11eee131c7b3812107fe365c2c384b30b7a1a8434f84ef1132225c02a8f5b088a112c06f84790156231c406859d043a156a02ac5970b2a49fc744824900ee015c0b18f2f014e003c7b784d51c2a01042638f6702420ffc6cb858716ee3ab421880551b7205fc028880d0152004202cc057014e003c7b784d11eee131c7b38f2f07fe14bc2548f5b16ee119c7568f7b0c4a17b445f40579e5e029c0078f6f09aa385402084d11eee131c7b3812107fe1aec03b8d970f4a1e4c2ca85870b26165c0638f5b16ee119c05a8ead1ef611847b0868d0822173c2e385d71d2a216443185330a621f5c44484b10b6e1a7c3528ef300ae3d2493f92151d12007c031852100aa36e40c0817f02f6203447886d9062a1c4c9ab82950286304a02bc5910b2a161c211841f00b2015c23d8521024635dc6ba867f0e1a23ac46241238452203416840c79e5e029c0078f6f09aa385402084d11eee131c7b381210a5e12bc447847c801f003c7bb8581018d044e25488be818f003c7bb857f014e01dc0078f7709ae385479780c710b211a47bd85ed09963d9c28083ff0f4a1e4c2c885950b26165c2328f5b1ec21a3431181230a0a13940898f490bf649fc7448249117e12a460b814319e1048e2c88f2f018e216444480a709ae38542658f670242010403b8d970b2a12bc091825d02fa30440a18ce884bb16542cb8c05028633720bec121111212c42e084af0b2a161c0be84971af9031e79780a709ae215c70a400f814e01dc0bc85930b2e031c42c8889001e097421084cf00923d9c2728f491df20572210c077001e141428380c710c61ffc2a785010b2a164c70a84db0816483c77980a700ee16442c9842102860a543698cf10aaa33ea210c11f1e5e0104210425d80ee003c28280c710be22b443187ff0a9e140479785950b2607342ad855f04ba385426d80410816483c779811f084325e40a6425d814e133c7b3852f0eca3d6c2338f7a801f031c42c888910ca029c12e84cf1ece397421084671eb614bc25784ad001e16f42254421858e3dea063cf2f018e103a12ec5930a9e140426d8595014e1aac26180231c2a102c9078ef3023e0934797804107fe1e9410b82130b221e842cb8f610b3635546b6843324fe16cc74483610b9e34542308f5b08821f5412e82e319550b4623d859d11f509a602d8607084105f639a87b10a0a08a44448405024205f425880df0d3e203445e88fb08f24ef2053cf2f014e031e0218e5c814f3df42f8841510be2354409869b018e029c3c086c4824714dc16840a780ee3df4409869b0be2105442c8889018e04842588163027a129c44883ff1b2e141c26f80a70d7e050c1348f5b0a6e048a240d26f0e29048e2a785910b0e165c2bf8581183a30344d082290f6a168406f92b2814f153c03b869b0be2105442c8889024212c42838f6f0dc2058c42f88d510c61ffc43283ff1b2e161c8e986c7043a06dc39a87ad02461c540c08db908623d847a480a705a33d6c134cb7708c611947568ba51ef5029e2c8859708ee029c8e18cde814f029c02b84490b7e0042091c1b711de23a442681fd1186239c05384810c4e1122063cf7d1026) (q (ReplayFast.packedGroup 6 0x49fc2188063024639e438181a1027a044c70e804f00860ca494541a1815602a42ca859311221374020920f25160cac027411387fe004444881131c3a011c096883b048e010c0168e7d082a02cc42c859d1cd502a62ca85930d361a74257920f009d029e71e82471cf6018405585e5049a17542e985d10b9e007c18180a70022224408980470152097441d84af1e7e101445f862b1d3a02cc016811d025a068402740a79c7a02ac19f803f014d0c0e2f28859060600fc20a8f0e8607205473d85e5049a1744448825d04b2010c787425d86520cd4027843f06a23432126c4e702f906865bb8f3f080602cc08d824d117e0c0c3108df682fb38f415c8ebe814f3afc00f8f41014b17a4426934304b1007e2fd86030c021b0c00f844b09ce02944488537014e013c19488e70155029e2fd86030c02007c22585370d86029c196843e814f139c4e340a58c06180400f844b0d8617ec73d8537064e0ccc02788c1087d013626184dc803f180c300801f009e1b0c1908536803f013428080710c02180c2fd85950b2e029421f8ba101561ab40be82130f4239ec1af9215003e0c4a052c0a50d860ce429b40a5834214dc163870c809b1b0c3008603009a02ac19d8536809f16542cb8676809b1804301812304ba00dc5b785ff0b6216dc2dc85bb0b2a161c2cb84d508f613442638415014e12bc42c8121111212c4259852f0a6611045bb804f02fe05ec2778899101a01343ea80a50eb9013e30186010246131c25784d1014e16dc26a847b0242097401b85b1082a216444484b30a6612c443187ef0ffe2dbc2ff8587029201fc03d821f009e01345d884ee97431b0c19a853696f7010420a88590236047c18093a908252dbe2ca85971b2a49fc6c949c79cf6230614080611a4520de01f814a906b217446986468d8714dc2d8931104b919de776927f1ce112be2ca85971d0249fc7a1444b8b2a165c6d7927f1b4110fe2ca85971dfa49fc73a41a181c20014008800f0bf616c430186010a6e02ac08981a11cf639c490a80631b4200d4a0e881b10c2105412e41a1801e1e6c2ca820f0b2e49fc0d0863301660eb415041a18c023a7430082a51d7d044e2ca85971bb90386008800f0b2a165c07086030c02377400780e10c06001441a889102260682148c19d279506863cd820f075e4dd41a882ad1cd5044e00786030c0202ac2dc85fb0bd2044c73d921500c6368419d803504b2206c43088f904b9038641a8891000a00443d2821701c237b40d0829105c64e32148c2ad1d6106863cd820f06a2044c1d7937481c30014070889106a24dd4008879b041e06841d74265850249520d0ce8d022723049c640e1906a22440028011001e1e4c3d0843f02f206840ce8727089603849c682cd16de044c01a805100f60994131d1ab0fc9044e41b8db481c3119c0d0800f0bd2091c78c80e11d0239f47358e83080a1a6c31584ae81c3119c0ce81a102f2003c2f482471e32044c3818ea51eaa3d8c6da84030c561a6c01a805101c1044e0ce8f19001e16542c9861b119223348d588d50cee0d0c1c08d0f04c631b463a89c71b4636cc14881128cef1e943c98d0d0d32175c2e486c30ea619da225c5e91b8e37946cc870308952dbe741883786764fc221fc835106e3c64448812d001e17a4002801116de0ab4123879b0f26372475180490d3605740f28ea90eee0cec3b18467087e3a7a5b7c011271a3a3221fc4030b26165c3638cf519ca238421f88be906b224400280110f4a085c6e28835271a0b8c460c0b3009204b41298793040e1e841a88d0d07f2176c016826d27c514de2ca85970a6d20d671082a71c5100164488011001e133c0028e4d1b8a119c2348e431c6e395c2f3840d10b2222402c8e2d167e20d4460879b041e4e341d7497981660a7a460d19506a220de3d2821705c520d64489195167e094c0088dc500921e943cd82130f26081c10787a11c620d7c8fe83af0c6602cc14f8e2904ea33641f789b2889700d4028924a800b0044746800511220d1400785e904261e4c2ca82070f42165c219843b080e49fc2d980630baa17ec2258361024e067441a804307f20e4c37e8a0a906b0c84775444b80921e6c107812d167e00b405983ae868b13544484127865a0c8477340059122004400781271182376437e84cf08d23c7479484671e2a14bc12e85e90c36232446888651112207412c8003000a37ac2254127918225e4448800f0bd2133c10987a104ba3c7473c8b6f06be3bec8ca8eeb0d4a049c1a28301106a20dc8d6881904ce000412c4b6f89aa0a547918b6f02f206746d680351bf92dbe2c885951413268472a8b729343140c2848b6e92f3165c2ca927f1122239e26a84329183211c0074891801e11ec6f885e91c16010c20a885b0fb238446ff884d8bd2512a41dc5930b2e02d423048138b6610ca408c67d0cf63b22407c24b0bc650623f8d4310e511a7e34f8c208cef1a5432b401180222ddc33b8e21055238a23c0ca0924751d7674e927f1cd51c362ca85970c06180433f44a98952204234fcd850aa6362233bc2bb00222ddc1578e9288fb148c2194011802211f433b800f09ae134c01d869f05763b9476984cd1d9e17a4381869b06764a2a372c12d02b91a7e15d8eba8cef1a7c35d801108fa030c00787a50f261e8433b84d30e4e1a5410b8591040e) (ReplayFast.packedGroup 6 0x282e2f38a0a9b2f141ca1d4d958a064e6a6c9c7990add09d612982749b0b0bdc9a34d838bb6472258ec6f1163935fe2f28f109abf178ca314d5d807e472a6abc49926f534a69d38ff29a47126c9b44cf584f2454266cc2e912291d76111875c8d1b08b4346447b8a0611ea0d0c03f034132ae2f39298982f180c7034c13807a1052608c3e3281d3036078918497fb160498f49038f6a240a5fbc7cf23f922360b9888c901f1be44074bc18de24f7a5d8c22326752ea60759280801b00347444ba583fe082c08b49b185ce26c25d0c5e711e52e662f8841496df4c6c14d4b1d8bba176c0ba802d085a13f24e3c45301de123a4b6c6f926e525ae371834c91ff02cc05782e091f3168c9bc848491e307042a448e7846e16a2460c63508c1019e0338218911b09c41af4855823e0d1241dc83b064e0cfc8a9483ba0860ca481848219042455419f903290430ca419390469023165c0758218901f4e5c0bb84c709f91d762a985a08e1b25ac4b685de8a63140c29846ff8a5e01642ae88ab11191b1636285531802125c5fe46c59a6a125c6a246c38cd2177a350c56311fd1a3617880db093a469c90c467f81ba126c32d84848b57090c3e885aa8cf302cc15046778f221e643b945bb8f7e1c9a1c5c7cb071516e612081168b3b2c7424b8b268a7308b424c93bc8a6f0db41b58bae8a631ed49c744e9917a21548f744af8d3a0c0223dc7b504524d949d8444b867e0cac71644418242047c77744238b2a164c181c6ab098505ee20b843882271ab468140c78226031c0274113822605ec79a83030009101635686d8868b00fc8e682588607044c71b803f003e3c5c19c80a51d7505ee0898e37057a3aea0a4d2270299044e089840502f60c0c08985e7003e0104090841510c6216c3ff881d0fb2068430d83450291101644880050803135c239414982920dd40a6434589a237140e98e5682f705ec02185e709aa2fdc448417b82263714718804f003e179c0088039082a216c3ec861b0c321ecc43187ef10b222243eb83030242044c28086bb001a161c6c883451b3e014c694943508461f9c32d817b02fe13a49c780dd11d223c440688c30a721a842594345827a1644103820f0b2e0a042688e471cae07a40e98bc1092e2f12181c113098e378472682bb1d9d068619982588227044c1a280410bce105442d87d9098e007c0d08e4d109a3d720d0c4c71d9d044e1a283030082179c20a885b0fb2217c4568863103a1ffc061801f0c361bf408984670bee100409186ad0db21d4c3b883390341044e027801f0bce010420a885b0fb2186c30c87b30dfa218c40e800d1cc6096419983271c8a3c2477a81131b7506867218e57034214bc2ae44018242053412c846903410c0e26a88910082179c20a885b0fb2007c408861884bb22fc310883a8343075472b412386460ce4716400d84ba3a0c00688910022371c70e84c91d0217a4123804f0802007c2208e8f0d360c0c73c8123082a21642698889117e3a1431081a110763a2c73e80e100b239c2181c4411d1e0974741800d1122387418185e9080a013a220c25d1d0600341a244059cea1c149f58e788607135419d8e8e801b00347458e790246179c20a83031d0a1014740825d1d06134474788630ffe11a46e08dc6801b1014740804f1cf2048c2f3841510b2097474183031d0a1344747869b088239f43eb8401003e188c45f800d0896232a220c04f0802007c5bb84631cd6203c7454303880a04f42a784df009e39e409185e7082a21644448865080a3a0418184411cfa14bc25985bd088a112e23b8e7e888310147408e790246179c20a885910ca2224220885d11a6216c3ec801f08ce20ec73f8e8b0c42171c2eb867b0c8e185c3a986fd0db111061818dc7088239f45bb8e6b055e3872220c52f1bd637ca202ce7904ba3a0c2f38123082a217c46a886310b2046c2ca85930816483c73884c717323a3a181c5950b26048408f8e811c9e39c212ec04f0a02031a126c1cd01ad073e011801701ad048e0218e1c82271e4c103828106a20fe41c840a9806650ba027c04f014f16542cb8530809f044c0558123014e112c01a85e9057a073c0548259283a0cfc19a804f01c210fa054c0a9095e1014053844b1036218447c817c839f16542cb867e8227048c05484af080a029c22580350bd2007c089800502fa23e4431885b0fde1f6430c91df05ee1a3403c41238b2a165c75f927f1cd9044e053844b015212bc20280350bd205f447c8863103a0ce412c40a9814e112c01a85950b26102c907804f015202ac26784c71122472c0c18122815316542c9840b241e013c0e780a70896507440c88d5065200d40548821102e1f6440a811b0d3a17a45b7801f0b2a161c2cb86c50d8e472c08987010dfe4ea471c927f10823afc46286790c31073e053844b0b2a164c205920f009e507440c88d506521a742f4889109921b14381812283431884311883b1cf905f62ca8597039d02a6090811f015212bc35b804e8227029c22580350bd2096440d8861082a39e2053c0a702f902a62ca8593023a048426184ae814f16542cb927f1cfe029c3418e6c814f165c2ca927f1cf2029c44885e70082105442d87d9003e1862053c5970b2a49fc053813d000a387474582bd1cd9029e12685d50ba6173c00f85950b2e02ac2f280a9014e))))) (q (q (q (ReplayFast.packedGroup 6 0x368c2fb87910f3e025c5a685b918b23d1c0fc87b90e521c9c28c83630a02379462a41f998b2025c5a68c5d0a12317404b8b4d18a617dc320865918b23d1c11486851d9222c443a9171086601c432c8417090a45ec0fc87051ac945c60388c5d012e2d3462c85f70bc2144462a81631aca0dd438290a726d645c2342c2290d0916b617a85aca4cf1404925c5730b4d39fe97c802c8b5b16b473f8da30f220bdc32a8b1b245248ce1ec8ab48ce70aec7f445ad9cfe368c2e385c50f2216b433980e90b71477e09e84de8b7316e423492c88b5b09043c880eb0b5a045a73fc8e100e2368c2fb87910f3e0bd417b91df1d562c5433887b91622125c9198ff30e520e0c3938363071a2bf42808e7f153d48ce17b82f5162a3aac3388b1100e21964919809b153d48ce24b8eab05ee0bd4114850927163b2457e88b104d621d414283631aca07e40b184851626105c288896ca3bf02644704e7f82c24c82470d1df2466238473f8da101d204641199249879a2f1a919c2f523bd483e1048360a3ff05844b551df91c239fc6d08da301d2046411986551b69474e1e786551669473658282f31a15472e779843aa39335345c58d47238f1ed477a51b98dc213ba77ac22910853b263dc85a49d1720848044e7f91c219c472ecdf5050d170e2e186c69beb3bd421d4843a752142442148e19e4a3aac2e385c50ce62384075828d050e0d8c73f91a9087610dc08c850108521094119827f070637d47648ebf1d160b9c65b8bd71cba32b2745cd4d1a8239746004df585d60bd46fa8c9f1d16321a8d6c3d3180146a68d482eb05ea2d7a8d4cb8b05ce2d8a8d3c0d12349341e990815f02c2058c683851309f91a163dc86850b4946168d2835d22f304d410c516f892e4e2a8b4c5090f6a062c8e38710a2c305dc1af515f8f321e443bc4def8c0e37ba7a3c2f51e8d45563c89216831b1e4496c4189831a07cc0c451539a521a0c7f651518f224a1a856d0a3187d368e15c8da2a1470bdc562504785ee2ab2822d27f24160b72820cd87176614146bd4ce199c22bdc24c8cf69edf3dbc17b8f5aa07f16042385037817e11ba819cafd06d22bb2818cf411fe70bd417b8b189efb070c0454f7b817e11827bbccb705d22cca7b7cf6f1eee2a6c1b48a9c9eef0dbc1ba8ae89edf2c1c14a836715513d9e56982f718f93d8e288843a9ec32d5c7aecc7d06ea30fa7adcf5b052a33041b78b749eb73d6c1ba836917013d6e68f836717653d565688f4f95963d3624b8ace9d573aac17a82f705d62b6a7a4d16922c219f48af4f4798a6125c62c4f4596ae0ddc62d4f4380d209f277ccb5718b60dac6254eed9dda3be2004c00908293cbe79790989e832ccc1798d4c9e7f479c1b04edb96ae31f42838c6a9c233b6c17b82eb1585368670882f51b413cde85282c31f693cbe15590569e5712e40164f259e4a3ca617a82eb184d3c9662d82e7185d3c7e036827a9e231c8c1cc4e5580d23952784c509154d3c1e85682ab20c13bf629183929df3419c1548fba9cf703b473d4ef5886e3bce288927e9ddf180c697881f0c313bb616182ab1f4d3b861798a059a7212646a34a01a14a0aac82e431999ee14245ba412586c61e4432c8a0519ae0a545008cf719c24c0c1bd8589045a1ed406e8b751982355c2d28ee107c2058437188b5116221043f088c3275225ac092862906313b8614a8cf719c21ed411684991dc13ba61798d471a72353411680dd09321ed4770c48526f2169276dcad105d230ba769caf705d23232767ccd705e62bda764cd4705ce32c275fccd705ce3232756cb051d4708a47514ea985d232dc64a8c8d16c63aa46584eaba8b22c5c1738ae29d5308b4751c5090dc605843da8ea29c2338445684ea58ad212d426c4ea38b4a22d474ec805108223ac74e4e9f95d22a6c57a829502c21b8c9c587b90a1208a42d288b5100a2104475818727521c54131c03304c53a764b5818706561c4274ac67d22dd3a2e5e88e5d19393a267458e889d270bfc4b54e8fa2ee19f48bc4e8b8d061a048224e89a08219f481f48fd91fa2b52743c0ff1f6d3a163718161253d3a0e030805f06c13a063da82290a1216920a3c013028d21b63f794349047208c43691e29cab0d4c13e4dfd9bfa1a0472a4dfd9bfa42ba72ac67d2145238612085c70b8a47fc72a46a381be238218cc6a30c0e0e8c18c4e7f81d64a3a73ec21102d239ee05982dc9cf3050c73ad2a30b4939ce095815c9ce3492403c4e6d847e47f2735c603141539760a193189cb3171c2e292011cab4bd43394e458afe1dca71cc7910f3e47aa6d1c2c11b45120624085a49c3f09ac1af4e1d8dc61c5270ac6e326e138461798c5a9c1b49bc2d24da39b4642ba703c0e905b91a1645b88d90d0937fe6a78d4d0d7e335a6fec683214937de64383d5194937d617a82eb194537ce63e82f518b9098e0288d2f04c601e26f5c69d24b537960b193209b47368c1608de49bd3148421d4de58d06171c2f082a71b82419c059829f059a0b6482790991bc3180c30c88c9119e46ac43091b90829377663f83cf18b5372670f84149b8f180c30c4dc185820afc7dd4dbb87b22f1a6dccad507b22ab26dacc5f07b22efa257c11f095d36ce01b8ba10f3b014442c886310b646ac3f787d90f3936be05d829e9b470b048524da185ee2b22248d20b0921) (ReplayFast.packedGroup 6 0x36bc1d65431838e0a7a722c6cf0f321e44722542f84220462671c0d30b02338aa16c211022d39163298e44a85313b441148a38f6a228aa13c1ff07f1509624c8ea2a84714949dc541d81d650660698116a82f12ec227854491c3142411481610f663a8c0a1868311c2061aa0ac04902b9503e3168656a80316040f751df8d76477a9fac24f04a60d6a9f8c63712f14fae3cc87910afe1dda9f1c09905194f7e1bd8e6ca79f109498f53bd86de3a8c94c46c38cda1b0a9ddc82309094ede47788e910f220fc2428823069d4e5e0bb939719094b262bd92c8a74f12ec478520382d2480a276c8eb09da1aec9c753a38f224e6e28e924aa72f1adc1b04e7982c208a41b38e78a72b19c472e537b84d60d8470383090cf14de625b84fa8e2f146c38b53758816101c27b46cd8d9a177a131cef504c638729b9c58309bd4dc6129840b0d6e177a9b5c7910f3e4da6290872ea6cb146439748a39dea228c9c55347882e4c7a276c6e702ca1e643cf8895108213b29a1c30907594cee35b84dea66f1adc26e532184a2093c703531d8a224c72982c2291d5a22d444a88050a121b840b184ef1aca061c20d803300f11dfe0ba84fc89db13b498284a705fa1ae238bc4b7245d1c4e38b877f0e254c7e28884b709ed4c7625b91d0a61f08f498750eb870209fa500d0eb14014c3e29385aea61702dc14f50f398660b9c62f50eb857a43aa783d0f31e0d325e65a8cbb19223a8c64b50eba1d60a948524e5d813239728fdd1fb18594bd62c08472a54b2d1c1738b4ca3f70b9c62c517198620b9c62e50f3854a0af487950e1a5e24a927e5c437087614448fd4eed9f963bb2851c4310519421654c82e7153d4026a1c87109f470d8c1bd87110dc62a72756c5090f6a1692754c6510d21396672c8ac305ce2b2272cc2f305d2309a6d1c17706c107e60fc86910ca207e2612cac505d23092188cc3305d22b520fcc1f906221e44942483ba5ea2b42188c31110762dd46d1865507aa2ed26eec2eb168d2b8e17b8a96907707e45718ddd047e20ea6eec2f703f22b8c3c8930306222a6c3c8928707a62a52571d0e115c5341e73d931a95c707e43c88ae3250e411a571c3d32145240e18c882d8d06402415d8fa286333e7c15d9002862307e4910831084c7098c73a4311a1c207e46d185f70f22421418c8e111bba20b476981791c2220b47ad8f7724ce17dc2e485c71206341c5718b0507a645c48cf92ad06222c2c14e8eac9a0f08a41748101192a0584371865522d21afc65c490382f23d6c7548f76905b35145728d3925320d9c2848ea31a0e1a0c038931d12050c6684290e102f207e41f68da30bee17843388e59105a338467b90ad198237740b08f5b052a0c646b2812500e20a32416ce590ce242140fc8da30bee20b46b18d1b0b1e31dc0b083671bba361c69592f987a6306a695c6e307c21e4432c919f255a34ac6c482ff0e6e1eb49b8896aa3d708041fc482d9b4617dc3c8879f23d620b297ac49918c520b66d181f921c242143388e59059a05e43c88f5b105a4a0e94383d3183d20b611483ed0bee17843da850925060bec582882d105e058437191ab10c2195459a86bf0e2245a420688e922ea20fc69793a8a5074a1c5f9849907a6302a5f9cea307a62fca72cc671059a421487081f91b4617dc72c8ddd25064bd417b8af4a5eb05e417b8f6f15de125c74f52b380e20a1a941c1f90ce21e441fc81f921c208d494182f725470f4c55d528383f208d46d185f71cb2377484290e102f20bdc7b79283092e0f4c55b5283a5060f4c55f52839d460f4c5584e59a10a05e40fc8da30bee1e443cf92831cb247f2842d0e103f21e448428e1125370dec1fa529985d60bdc56b508583f24384842823525164a0c947d0ad07a62f1a945c37b04d60a12941c1f921c2428c11a83d3208d42160fc879107f13a2e17b8aca9cff0bdc5674e59a3d60e5241dc0991cb1208641d868310423a2c73f90b0907720ec853900306564212870d15503f131b62828c6c9d2743841748c951d263262870cb0516163a4e0b08e929d5b2cd414782ff0d7e4382754ced324ce05e47548eac824b049457b4fc5a5063eb41528fc4a5070aec1549054a4cf2cb48e9c2e9196145c655e82e917ad421e031848e9cff0cac19f90869bbb1e443cf83890e512b9617582f715c9351617582f715b134e617b82eb15c1208e4118dee9a0f05843d9938b27261a0c470c80711de38723efc3e10dce4dc49db45b9812e2d5a0fcc5b903f2368c32a8ddc8b7307e44708099013616e4342caa705e62e2a2dcc8e101323aac33881f900e2368c2fb87910f3e1a1439483830e4e0d8c7678501086214941e38b171a8e3b842dc8d068d0b23840fc8da30d0a026417991d28d0b07e447080991e8201c43c89171245230049338099162e3aac3388d390d0a022403885c50f2214743ef82811a8a342c73f927b885e10ca6a2c22501ba163c1f08161031620043f081b71a8a49be2b185a69cff024c04485cd0b961e443cf817723a20d8434b813923ce080c73f517b83fe15228b8cb171d5619c47a086850cb21e7c6a38ee10a121ed49908ee902be058c20b8d412187144427e4ec986ee0dac68f4de585720afc7db468586c60dbc142826b1a1516e63d886551a9d16b6861818a83f30bd42d68da11e4a03a433888e100e2)) (q (ReplayFast.packedGroup 6 0x32c277d3a51fc1110e09280df14c219ac3cf84ef08860e4c14644ef824a05143338c3f078e316a25bc7990f221dd42348776828b04940a2879f0cd6298406f86671be612dc1c993e31be5098e2b48548828b037c0a2826309de0e4c17a93e31699098e0a287b905ea037c0748a610b32199c33882290a1213bc1318683092e3d1c682809906de387408c88ef03fe08cc45c85a10a9e47d4362426381be0b3433880f905ea0514277826301d214d22cec56d274d14d61c988a3197e4e2411983d317e1098e1148ead116a23ac28487b918a63114936916f02c2098a277c14501be1e4473693010729051617a80df14c219ac3cf814522aa12dc5a6414581be2984335879f028a12de04c844381d2046408a820126f5051609285090f720bd406f8a610bba176c2cc86711e8e30e41ba8145177e07ce1198ce2828b08a40a18e7502c64c7462a41258f22485c06fc6670f22037c092814507ea3d020a2c12501be199c3c88145154e0bcc1fa8b8a828b07cc0928a610cce110c8e6836f028a2c5c1e38ece8887037c20c441b960a0dbc0a184b7287510663c883f483e7049406f8a610cce07cc55382f316ae4a2c5c541f38cce07cc6d0826b1d9e0dd436041f38cce1e448fe928b046a4a3a092c0df14c2166433386710f221e7c17b81251fe63d9c59091fd251608045548b070b320a540f9850126f22ca2092c2f705ea037c3c8812507ea2a7a092c12505ee0bd406f86670ce210646d08b1115fa125c4514419824a199c7b781250b3a2982092c2f705ea0494571928b153d049617b82f514c219c432c812508320dd457641258cce4a2c85683750835037e333879101be04947a09283052904964898125072505163da85990cce19c4166865905e608b47708b8b23923ab428488b528523ba2092c7b501be244c1b18a610cce0b341f68125154e2c1457b82fb045214243718161105e1fb40af88b50b42153c2218b27096e50ec2989169028a23bc03c889700a613ba25bc6bb0d7e4fac59a44438a2212dc26c84db0d7604f4a1d415f82c21b8c74e412588861ed406f891306c629842c486670ce219643cf822d024a2e045ca83e10dc6126406e89170a02140c5cf931f096e105c27d848511f2057c104887b10ee153c406878b23ea14d45d3491781ba12643da86590f3e510445a88b109da21d45cf93470909049611683630b32199c338812519c212640808d110dc605848b486bb0d7e4fac6b541258a1208b41f687b506c6166433386710cb21e7c75688b511d6245c3718ea31c3a1c442f28124922f08b475688b110ea22d44758d11198203745f98485255a105c69086bf0a624c7c68b40df92260d8c53085990cce19c416687910f3e0bdc06f8ff316422aa45838e9f03e614044708b2883e71ee473c9287157d037e3dc82f705ea244c1b18a610ce20b3432c81f3153e2bf44978b11126608a4284816122de125c75688431cea014445a88b100662104276887500f225ac41184850fca047c06f41f38f720bdc489844306c6298433887910f3e1674550849703e614042818aa311c312dc8f584fa83e72a741b1879103e62a8c27688b50b4a086c1fc41f3953a1b8c3388aa115360d8c166865909c607cc7d186bb0d7e4fac55541f391de22e42d281f503e64eda2cec7b905ee199c33887910a12245c5808683092e167457f8aef02c6387447088e9156e20fc8cf896b05fe2c22580c50904521ee417b8599059a3a7c7568ea3116a2c0440288eb02c64e3c19e8186922f1e7c25b851109f61e448f549138886199c945903108862984945826b06c6199c338865908321a14360c6671d9e1b041e38b168d83142411487b50b32199c33886590f3e0bcc7748ee1082e3ab41e988b5180223ac9cb8d4102c611ec9c78e75094e1aec6ff813d26e510663da869905ea0bdc54f892f16222bb449982290a12125c75688b5116222544758875263a1064589444388860e52241c8752775110e333836308362d5c338866706c6106c63190ad1ece298498e8ad10a121ed46d0944107a631ac45a8bc70dc223ac95687110d7e512a20dc667215a3d9c3da8a610d3219c432c82f71d162b8c4898917092e08a42848ead116a22c444a88eb10ea4c7456684198dc2058c23d930509de4e3c6b28e7502421f9420c841b0d8200cc44480df117e1f54259844309052986a2c93950cce19c40fc879128ce51ac91b946914c251b417b8a2106de25d2a36c92906de2432530c6670ce22982a34ca8b05ee2532530d469144225244ba8a61284a281aa34c2f7125224e44869469124951ae128824f05ba080ca36946f23fa0d8ca35546fa8de251c1798a48a8df0bd417b8930a8db2a2417b894aa8d751ac52f89471406287ca128972a8d70bdc4908937124e242ca34c4971d45519e333879f25164df491b946714960bcc4a4546785ea0bdc49a54598cce07e4a2c9321246e4554a32c9c305ea26caa31c54f09bd51660fc866728c651643338da10f22094412782dd04060e548fe54638cce1e7c9be9459a46e515648c82f713854df6128824f04a64df2a27d047178d512e63f82f715a9512608c81150422034427d84b92789510e28d922ea88308b424c85a4a87b06dc3f0543b82c21b8c804543986e20a5233bc5850ca619daa1bce4524e550d61ae835b02e609ea6d7c3090756) (q (ReplayFast.packedGroup 6 0x7e44f089e3286d0c660fc825f05d2252c06f81251eee2534a1b425fa5ca097a16ad3a304bf0c4490d831108320ba412f8af505d24ab4951425f85aa0c4420c80df06324ab41748aaf0f220fd41b1841b0a121ed411485890cca1d4c17486590886247c4918aef15d62ba414781b502c2097a221c79107f207fc332866107c61e641d7924d15de2ba414f80bf03e2038c0b0854d0fda2bca20dc79107ea0dec612431981be106418882d50632198c33092ad05d21e643c883f507f20e540ff841b07a60eec559441b86ea14243da8229075e493414f801d004609fc18986ad0eee153c14385a100e222d4402815f0312050c558431985d21e4495683f506f60f4c55642d586221064174812501be486c18c425f8dc60f8c0718c11105623bc46382d51c3a1c4439c873b04be17942e14319a4ce14243da92ad157a087470887911da64a6c20d43118632106418893630885120e04c85112891110e1748b3107aa2bd218cc311024a037c3c8926718ee08fc73693df06c6346c67b84430632163ca0e8d62888704946c486bf0f5a29fc53e80df24ce1e7c60d821d028650ec6cb8501088635d2188c78b0832049406f882d0cc21994331936305d207e43cc87910cb2120c1fa831106f61cdc57d83bb161d1cde3da82290b120ba41f183d5155e2bac5748aef1242249439b86e302c2038c2ef88c703fa16740dc8af286230c441ea8c24890714243da82290b120ba41f187910cb2467c4878ac1155e2ab44888ab70bbe0dd4071848315621b8c0b0815f116a231440585a10e6a06cc2a791f5157120b63da85890f22485c17483e30f2219647698abd166a38441ba8235233e47f4585837b0e6e3a4c70a8b048f1710643c892170f151fb62a981b723851e2e17483d309db0f6457d44838f221e7c1bd830923fa08041ae441981be120c0928cb1083207e44ee86630cc2276c276448388324ab406f8483024a2f5c0fc89870cc619844c284ec8907106406f878b09060dd41b78c8289071fb406f84190f16486c24144ed9c8a177a241c6630cca198428487b503f219641e98ad7139e27446448c83093251042ef80dd1dea22d445884ed09051fb606f812508321e2c28487b5045232347ad8c95028650ec35d93ea8f17486c3c8929b0d8b0f4c61246c1a6662f6a20cc791242e1b041b184188d83049406f87910cb21b14360878b0fda4a1c5ea47ed8cca20b43f68ae6905b20b41ea8ad6905b19943c89287105920be0b086e304521afc751810122d120b65e78bd3284a2f323c5ccb117ae32e464a858904521ed4284919f07c21b8c64c87371da6057c46246c18d8a07e4360878b07b232d23c5c78b15ce0f5c56b478b8cca1e2c3f6cca90932325a3c5c5090f6a199410e865907ae155c64189cf13a232242d092730932037445a84ed1dea208c47c46c58d8a1e44943879125362ee2362c791253630941eb8c328d8332e41eb8ed2848708d41bd91fc824b037c12182eb05ea1b045e8812504660bd417589d713aa338a360c2f505d6037c12183d3190d090e12180df24360492121c0df024a0bac17a8243194a19d4792809905d60bd408a80d307b22f42221c0992891090e8aa81258cea3aac5728125244234e2092c2f705d6049448d891d03f2090c24b8add0d861b3c9f542438cea3aac7088791277a4a6c6a2412585d60bdc57383d52531037e2218125258e0494221824301be4c843338a7f0d810496121812501be199c9d186c48eeb225c42946c59a8e0bcc5964443a746090c09280df0cce36241e78d468487090c22192c708864c8417a812501be291c12186c1a7b64faa221c2f705ea049406f879127362c52121c2f5024a037c3c8844304864b2462c823301d24e22121c12505ea0bdc22180df04862c5229ac3d515d9110e17a812501be1e4422192d917fe0f646a5444385ee0bd40928145a4662c6a092c791028a049406f92d926022d520a2c667028a049406f92211759051609280df05ee4884552412581be199c09281452442361a0a2c791028a4b6406f812518f24c040a2c2f7024a037c9108b2e824b037c09281450486199c3388d630b1e0c6468d928b18ed0c663c88cf7046a47f41b181611a5505160a2812501be48843338cf6828b049406f814525ca199c97c4145828a049406f922103f2199c94583750f221e7c53f8c1b14fa362468d9237043a050c3d686bf2876365c28088e11ae9051609280df0cce488463b4125a2aa0bdc06f8125028a48844a04125a2a2199c092928b1ede037c91087b305ee1e443cf8b0315ea2aec10e8143063214044709410863350ec35d86bf27d62cc20a2c2f701be07e491b894504860bdc4928911028600ac00d815d004e035c416814484871e44914414580360bdc492802b004e244406b815d02860c62092c0df0cce39fc3c8922923d242b41b182430f660bdc823821d028604945668d970d7e23f2092c7910a2e484206fc14501be03a43338125088635346f98099023208cc1e68c1e888704940a280df14c2199c3cc87a50f22110c04c8083011a3d141cc86c119ea381c07485dd0bb619ac3d387990f4a1e7c29a86c50222032c33c802d061a4c8c36786b88d8b0ae415f8fac8a6b03a42ee85db0f3214d498d802d061a070c1d646c18bba1e7c6c180cb01d2045c7e282d911b514d633381f9281e) (ReplayFast.packedGroup 6 0x45742064c6da226211c8364707960e1c1c385914a986744d4382913897e3466c5f8919d055e3f62360c6c123a130a60ca8218984b31e4634850716a9307e91f846c97a301845e84c118ab22fee455885c8d9317c402086c896172c2c6a44bf98f724b143444b7d96fa31625a3cb57169a0bbc5a34b5197f22d642818b5097f3142463648df91be2c3a5f9c50518d52fc68cd82b12339237e46f8b0897b702b49a046c98d9210525ecc5f121612f5e4aa89b70a0a26f25eac5ed0bce42ba5e9c5e90bde17d48b94bd18c1609ea5e7c0431bd52f3690385f30bea44925d6d0d3056245025d3c69b0d8d21be437844897470b9c6144b7f9f2a3e141588f88876f31441db8bc696fb31dc1778c2c96cb0db45be4259806a476c12c4b6182d206ba5a0c04124b52ce601b8ba1261a22ea597cf37057a3fb415d8f36965341d41648fd0963341f486a82b122912b9e86682b120dd0b568bf90d7055a41fa110c22105a923161b78d0485ab231416a42678f6e099c1f845378a6e2b9c1bb8b7e96273f4c83c82af21a52c3e3dd83f0961734fc2838b8886971b8c1a54b098f761a22583d10f227e1c148a14b038f724b0a580c0cb234d2bfe93a943124992bf62a584c295d7101c21a4221918a089c1108b4095d304e426e4ae78a6e3472571c5f708092b863da85031c1a14c2133c2610e25016e02d826695bf0d441464ab98f5a14248fc4ab395722aca56ec3bd077e300a4adc7b712b52b6e19c904295b3145c2d34ad7885210da560c22f0b49238e1d780568ecf238c3b34ab995820be455c44818f6a1b84281848095532b5c5548b1906ea2a7a554c37106e62aa256bc29515da0ddc54d4ac19582342a414c82920662c62414c82906e60db4574482990520a52559cafd15662c12566cacd281a0ddc1b78afc959b2c64554836b160d2b061788c92957f2afc1e583d1155d2afe56083c915f52ae61768c9495670bbc56c4aab95562b5a558d3f705f20bc46434aab95ee0bbc5764aa395562ac456f4a9d95462a72555cab305e20bb46a04aa395460be45554ab3993a0be46564a9d953a2cb2558cb1305de2c9a551cd4705da32c254aca95154635341768cb6954746049274a95952a2cca54ccaa328a62a7c1778a9895570bc464f4aa397162a9c1768b6295432d845d682f1154901362b4804c953b2b841778b14952b460458c4a618f3e4f3c36149e1825e1362037c42900dd276e8fe820106bd07b60f684d303cd256e3d68d4a92b3071c7be493384824b5a497c35d05020d82491c22922d1247e8208923123e2eb2491c5090a0e35d248fc503173d2476304842e92371ab4189491781d6123a489c25f121f335c69283bd180123f63da87b71a8d23865c0836d1715236e76493fe918f3a3c341868122f92316117822304522cf2451d0ef059e432244bd18f050d21de4468d828eff4dd43bf482d905a462414a837712bd20b64f98a4d06ea259a415c3b307920f2c5fd480b840250ba16acb89043a2ffa12fc25f17d60edc665425f87920ecc5fc41f387920f2c61041258f4e1e643d2879103e5037e3c880df024a097c16a8667250a368239dc7a70f4a1cde05880af04310b56092825f01be396411d879105aa47f40d2873703f238443cf93750e761c5c939473b99b2269a39bc0df05aa049412f8e111cb208ec3c891fd010e0694331866524f50b569e580de84bf3abc06f41f3a4a609fa092c0df01364f2a06fc12501be07cc3c8825f242e46a20f9c25f024a037c39b9363254906360ff91a0824b202c16a818d05ce049412f873b255a292c52481f28e770b540c682e7024a037c39d91ad1d7d202e16a818d05ce049412f80df0e7629245258ebf03e61e2e6a783d718011cee8aa825e8e73102c26c42d585aa097c06f873726c645c239bc6651cba097a188c40b1e550b5612f831105aa063417381f90e6e199472e4737936226cca1b46c182ee4dc41b0453586ea30e2241c2b9054e4172188c18d05ce097c18882d50906294452781f31805120e0c682e706220b54241853504be034c5d293d48cb310242364535831a0b9c18882d50b02120e1ea8be08837082c1d8431184be1e4496c818d05ce0c441e9841987b2336a0c6c25f0836037c092818d17ae32dc3c892c908324ccc792418d8836049406f818d197232dc12f92c708320f34650418d8906063412f4483824a037c20d8cb708320f44650441b81be196420d865904be14d406f81f9197627844f1823f0906338c5ec448393c6278493987911cda08fc3cf92211966155c4f089e306c60a540a18ba3195e120c98e83948cb30b5429ad3170a69170e100942c8a6b097c29a80df0b861b0487945c38a6a097c06f83cf13aa275c0f98bd08a6b037c1ec83cd1949097e0fc825f0a6a0ba4175890b121a2a9c9398e450a6a097c17482eb154e037c2218aab269a2a5412f853505d20f5c54d453581be097c0fc895912b62a6417b8b6324e6110c7228b6507b24d3459c4443a10a0ba41798b5e863350f4400425f84be037c18c82d508860ba40928f770a6a4d3455f453584be037c18c82d508860ba41ec8b368887037c092825f06320b547bb80df1976110c9a68bd888870f5c14a431986320ba4173853516350c6618c8adb079e2b9a18cc2f31bed097e06f825f262e3aaa12fc12501be097c7bb83190837)))) (q (q (ReplayFast.packedGroup 6 0x179420688590fae3c7c1268e09081a216c43f885910ca10c4725424d9bb6108479e41d3813e399c2f2858f0b12074c206885910b61f5c43f8f1f093e1a0c75e858f0b12399c2f2840d10b621fc24f86831b9a163c2c485e5081a216c43f849f0d063dbc07e84311b49074e733809f08c6162c2c48dd71e4e21a478684311b56383c43e8883111222b47be855b03a63c6a04fce670bca163c2c58589094a11a423384e10092142c7908f531eda10347b7885910be03e443288ad088e156c04f824c8a1717942c785891e0a142c7898f271136227c432888111561134250884d1d3203e40e691b4894b399c2f284a51e42378c7b780ff1da1129673385e51e0a142c6eb84a5113d392e7078de71b61383e2c785891c1d38d62c7858b0b1a162433c897925c246f46a985171ab5389e31885de9c1f03f42504e098b1e162442d887f093e1a0c6e64421807a10846f34df98c623d447a984c91c1d21a678f8869094b220475c858f0b121a0c07f84a4889b163c2c580ad0c5611326efc58f0b1616342c48d6d084a356a450c58f0b123cac24f887f10e1222e45088cc909b162c2c4855a895b1a0c76f4003895a000c445884d08c63c4a426ce35109a3cb2445c4ad0006163c2c48f331116377c43e8f39093d377e4328f2b1b871194789488b8006375c799886b85863ae2285c58d0b12377a256c0031e5a000c081ce670b1e16342c481031e421c0c285889f110221aa081c58f0b1616342c481031e361a6c256888b111f21fc435c49f0d063ae2081cf27111e040c78f8fa31e19040e0818f3308ce375c2c5858910d622b42ad81d383a61324704488f9c6a3c4c426c84d1d71221678f8f0c909b163c2c585890d06127c43e888510ca233c22285b51099040e2c785890cf6127c44188ad1e6d000e73381031b86000a21ecf4708791786235844f1dc510f62c785891e05000e2f0858f0b161624206885910b61f5c432887f1e3e127c4478683087a111c001809f015a389c75e85e11f123c147668ed10b8e13242788e3b25c20a8472d8df89c77162c2c685891eb1389e2c785890bc2103442d887f093e1a0c713488f911e38ec73c86831d79223e2f08f051d8239447d18ff3111e392a7f9c0431cf23e243418ecc9ca3394473c86831da13f8619f8ca09d83390473c86831d813e8e2c5858d0b1213c4771844f1eb314746b64ee38b1e163470bc5890a3a35526e1c1031cce17847718dc3007a3c147c48e4b098a39426e1ce670bc2370c447cf7d111e217c2064dc39dc6370c2348e67020617842c785891e0a385c8eb885b10fe127c33d8f69098a3dc2782c58d0b121c0c206889d0a15385e2f0858f0b12103442d887f093e19ec7b48e1709923dc2771c1030bf23b8c73c868308d23732771c5e100861054771885901fe21946f384631d81379e2c7858b1e09040e0818de69cb70cfc9894de78bc236dc7b781011db11e262c7858b0a7e3d64479885910ca3cac2238f79014611a46f341038bc2040c2c78589081a216c43f849f0d023b62343c0630865040e72d8ee31cf2396c038810283f71afc98941038f1207dc0fd878305ee1a1c46e87f7058a040a7c4c415257a3df62c5858d0d3612b27b7c58f0b1212847a3ce4508193d1608888109e6f162c2c48f369e8302d40164f3f816600b279cc6811d713cde3af85589e57163c2c586230889221e03c87ef110d3c7e2c7858d28093c1605184469ccf399c79c4f038cf6127a77ac12f00593b8e2c785890f2a39142504e679dc6399c2c785890f2a39e442d887f05ee128273cc58f0b1239e2774c7c507e93b86301805110b251148d5937e8b471ee42d14ecf893a126c66f4ec98d961b4436146db87d21bbc3d4434f8db61e7c1a7825b05c53afe3338cb49d5b4f5c2d44e9f847a16a274ed18304fd3a4e37a84fc9d1f102c25c927c9cff199c8e086b39cfe0b7a357c6b30d5e1ea2745c6f10f521acc27f4e7f81da0a8273cc795093e3916440885c9c3b1aa435387a89c2b1d1ca0b4e0d82a6056c93e4e079e0a3c0c10c48cb909e214c44a88b917f65104a2b91b7119537fe37586e90bbd19263e386490dd21b2c3944df38dc2141c38a4deb8aea169a6b2c6ed0a261c9a6a6c6ed1a8b109491c82110925309e17c8b0e97f7058c28391b88ee71f2c73641e98f7207a22aec7bf0ee507a6116849d0b4901fe36585ba800f07a4061800680fb1bb427e400180fe000403e42f1a3ae2fec2ae42ed85e230bc56882ed18b52b0e3188460956318343d44aab95622aaa178c2f105f20bbc56142f1984e0bc45644d3982aa053c1f5927d043206f49964d2ba7c200b493e806105c50b9612782e49a4b1024238430389c20c0c26d4d2182d6069a293c57b046e149c2d44d1b8b8a173c32b4d118c5e195a67ac5830ef51a3e3cc878d0d1d332e2bf877a997f05dc4b691d119323cfa65dc6d30b7532e60b58398818f031c0074529847a14a465bc7c90d2d32d63e386949927101c6494cb385b22f42657c5e718252fc67768bf097ab17d45ea495b8f6a256a656c6f126f123f63d988fc99530dbc8ff4ca5806e2e62650c0351175327e3e494228b3b1d1c2ce47178de21c5a64ec6f922c132663088f1e978305c45e04c978cf649121d2c58f074932562819318992718242ef4c8da22a3f34164906c99131ed42d04c838c8e) (ReplayFast.packedGroup 6 0x2fec0b18df30a624e4c2f28053119515660eb81d51f35145e20688e51afd143e04c8eaa89fb13f472b424b818611ca050c24b01421f52285c86f0f2913f615c8ed489772d5c5e38143187d12b60f491f3184d115610091fc86330c640c3444d8daa1b32131c3eb0cde1ea20e2d2730d29000e001851d038907de355922e8007071400185730b1e07dc2c581c5106634d447385a7180e1f0c1e88d6080070714001844d0b9617342fb845504c607fc10084bb0b4e12b43c7878d0a96142c25f84fd08e610ec21684fe8977158c0e2426384c6071222ac1c504c607140ff84bb0b1a071422a81f70b1e301425f8563000611340e284330876018c2fb85cd0b96169c3c6854b09fe11ca226c1c508aa07dc2c7858d089a098c100850f24ca3012287d2650a170714287883303ee163c2c68d3307a23562226c1c50006113435486ab0ac245ec2d444558ace239a226c1c503ee163c2c6850b089a12d4529444d838a142c205826303fe11342ef856108a9143e3e185650b4d142e13181ff09771584256c5490f1a169a131c5610b5109860e486bc838b16342c4858f03ee3554288858b1ab612d425d842d14ba296421d8261039207140168047095909862c685890b1e07dc6aa858b1ab612d41308a5d14b212ec215844d04c513fe0228f4089e31f2c39744bb8b1207dc2c7858d0d263552256c56909b5116e11881a884c3000c2fb82611ef23ccc73084ad1cf1098627f81f7000617dc2c785890d22358a0fbc1f708b615a495a41f788b61a840fb82610fa213c425d84f10b0e15cc74f44f18a1e147c2c3443d847e0fca130c45b0b1616242c6826083ef116c2c5858d0b1207dc130cd6d0a2212ea0fbc51d0d42163422d87cd0b16145c6b787d11a7a07dc00182610bee1562130c58d0b1629a4535845b087a1e4495f85730a1613c475641f780061aec3c381f70f0619ec34082608d43116c350858b0b1a16246b687c91ae11a8628b845b0f22000c2c585891b021c7c6a6451788b6145c25d454d8ae609042d4443d88b61a843e887c30a9a10f42c6858b1a7a16342c58d730796339a21ec45b00061aac3c8878f08791a862a680030d56116c3c8878f0b1616342c48d6d087b109421e454d80061aac22d87910f1a113c246854d104910f621e849288b7116c212845b0d271444219445b8d421a4c2c4858d14da29bc2c58d6d00061c3c70a844f08d617dc361884b08b51c3e2c585890b1a35b4227858b0b1216346b684270841116e22685df08b6152a350c6930b1a16242c585691ad91a4e2b98ad90b4e1a8471d45878b16163469e8377173515662568f788a87072c3a783ac89ff1a0433d8ed884c30fc4130870e88bb1024278409f881217dc7134003813e13fc001926f08ba000c27f809f0f1e15849c182010b5112ee3c8878f1a89117604f8003106613fc2c7858d08ba34cc2b0866d11ce35641e88c0488bb000c35084fe8007000c27f809f0ab1000e34984ff013e000c2c3858d0b12102c3a38435096a29b425e84bb0d861234249845d0a8614fc1018215238a13823a3c40b0d2613fc001858d0b1210942138a6d089a12ec36185df08b620941058d008d7b071401646938b1e16242c68d5509fe027c75245598ad213622a6c20b0912153227fc09f0b1e162c2c6858909fe15646b68d5b1bbe13e427b82110f3e124a2f0c7c92735156604f84ff0ae6136227fc09f0b16163427f85590bc219b46b945e1813e13fc419858d0b16156469e932707a2303a2acc09f09fe1564212858f0b1617846b0866d8f8637aa2f0c58f013e13fc2ac84250b164c9c603883307a234d22acd2bf040213f43c7939a8a17163c2c5858d0402080c9328d53084e19b424944ff8b12162c539858f1ab616346b6840b013e000c6ef8a610926084474992390f3e1bc424684f188a2177a21ec21109fd1086246848f0f3233e20e9c1cb260d027e28e843d0b1e16342c4809f0842074c6aa8d67096a12962b58dbe83a7108404f851d087a16342c4851114de29b46bc856b2486323a04fc5110a3a10f404f80031cce163c2c5858d0b1229bc6b68d5514da14846bb86bd094a1e6436184bb03a61534105848e894b16342c4851d14da163c6aa858b1ada29bc21e809f0006399c412848d0416109c0e984a50bc212ec2a5862f0bbd129604f8e670862074c79687891b6d11363a3874b0bbd111e3328824888b17cc3b1833b174d10f6210844f0b1a14442c78e168843144471d424d81d6124a0e9c4311b6e3cb47b280370be23e22081c7c10d25027e0818e67013e074c1268dd71b8619ec450424d9cce027c0e9886a8207399c04f810303a7179421e409f9cce027c2f28f331e0a3dc420688590fae222478f8f7d1e963da42788e3b098a178204fc1d3013e09342338469000610847938f130b1e162c2c48e351d3211344398871115a21fc2ac849f0ea63992210c4671e26163c2c585890c4211144478870849b119c23485011cce1794001858f0b161624206885910c6217c42d87d711122074456887f1e3e3df424f8675049a3d5c79e85590ea6195c6fc84311b623f84720424d8b1e162473385e5081a216c43f849f0cea217c456885910ca000c2c58445089a188471a86571d4e1d4c2ac41d383a6027c1268dd71e26379c438886710fe383c6d58431110909360e9809f1cce)) (q (ReplayFast.packedGroup 6 0x2214170863f281202f48cc4885a81602ec14b8885043102e605b80b90c7d1e2e142861108621cb47178407089a1b4c05a809b01320914049869100c600b45ea82111bf2482c54c8a9d1556231c71383710f152f562038063012638bc01684310e5a096c063809917a61c3ca0482e10c7a4e142374bd38f3e1e44397445f81de117a5d3cbd317aa42642f190968da31b2c36885de910b05dca0440b58862018c2038ba71c5e0a143089215016a1cb49d987cb04061e1c39794090f3e1bb424882e10d0318f422644f18d021a0c74a40b5974e221421888330d223ba491e8ca7016a0a541ea8d8c816b026c05a84f0994f0ae46fe4681a2da1a048b944f18d2213c46c08e26816b037c142809b0d2238cc2779385016602bc05a88ff194e2802719cf5b04d63b4c174837516c5389e8b282bd211d2e9e442843100c6101c5d382ab002e008c014809d047605a495c4ba78862468c5d38e158f961e1a5d3d1a3110a10c4419869100c638543c786f923fa08ec04e80451c2e2e9a70ac063110a385400a93d301392e9e48f8f61174d38562188691110a385404880451c2e2d5c7ae84ee9c2f011c04884311bfa231c7a48e89066606145a44e1580c6184490a91a31932093c203809d005a469411d91e503552216218883307ca101c0468099047e39b43c787910f261f143e58885049e32648d180e9243a4b4c47f91851aa5221604c808d012e03e43488431080e0aac0118029261207ec6fe88c71e922d440b884fb025e3a241998185110907ee04c80710b7231f463b8c7f1896142411486e302c20dbc8b4908f03f64562707cc77277212e43c784fa9b5736041798daa9c1305c46fcc4b91b992e2e5ba836517152a7654e8a990a0a2a8a6f3c451085d377e37793088efb0b8c3be879f245e247229fc42523a211cc237853f1ef5342e9918d53022d30ae25c91d0883b10740c542ef98d630ac1778c54984b12e426e4b5196a23092658ccc117020dc46854c13853e0a6c31d83ac8b7302642dc42c38586103416090988cfb18f423542c390b61f6430c86030582413a155ccb11bbe179c33e868318260af4161840d10b61f6415586190c063e946a99048982732c433e86831bbe179c6f3904f0c061864467886118263eec6a99067059e37826f3ccb10cfa1a0c6ef85e70f2a216c3ec82bb054a18643018fc11aa642da33eccb11bbe179c33e90a5218e180c6f38619057637e48a94de7919e21846f38df99aa6280233ec5e70cfa0af482686030c32233c43082ab20ba354c6098fb49be71834376842e9bd7354c81b4de78bce304c7f64de38bce180ca2d4ddf9bbe378c8728d531fce0aec84c4de39bbe0a9484c4ddf857a0b0c7978faf1aa709440318407008a3cfa658cd291bbe018c20380451aa600b41288cb09aa702cc658c2bd054a43da653c2e9196212646a98825194d354e9b580de9667354c8bb44f1954e2bdc1b3837506e22c145998b170dde13c26efd0af00c6101c1558d2920ca011405982510059376e21785cf08c1375e2bf84e09bab1bbc1b04dcd8dda13ea6e1c7c7038936de3e38e390d2936c617191c103f2503a699c6331a6536ae5c585091a8d369623184d89b47101c215931d0bbd3616203842b0e2e177a34bc20305c508f611e86969b033c2459644c1880e10ac0b884c09af302bc4124d778bce3782260c4fb0982177a6b9c4e3096135c601e8d6f8bce180c6e44d6d959e142454b404d809a13826b0c6ab013d356e8bb8dc7218935664198c769aa703fc7f74d45852e0b8269ac78f0f3e1a52699c5c1053a02dc1714d0188d207aa22fc45f104933e647f8d2a99cf32648d18af923b249fa647c041252d303e850868321552e9e7ef82bb211d26865d38c3f13422b12603d1e723b126860318611242a468c64c824f07ca10c4203808d047e487407489a124fe301c38f49a181d248742188407084a19c457c88ff07ca025c046823f243a26848d28d2b0432231c0e188e4980f05dc9918737005930169c381aa974f0bdc37e8ba697b31f3c9544ba7987e1f3c06f86949737141c0b185ad17f52b7664f852901392b66332891c94e703a41714a6d81d6111a535c521052929a6290872c94c3090495f4a53813230e2472c6330cf114ee39e853a919711346b2451f8a3e3a7a455c16b1e850b2e16582b91b810b2e165907f058a3f62452c6f91b4522868818327205d227e3c08ba08e3f1c7c93f489b86720c8481a489584d60b8a447c52b0d51041e96a81068b470e1c9e9453b8446154c2d188a50a752216442809b012e2b12442ca9b01322d22441d22b0db122069f9882b15ba2fd243ec595269d21ce07488718466506218bc6b1062d21be0bb86f923b20d84435c26b073121a646d8bb283eb011c77a410d8046007418a830f23ce17448e891bd085d041e08381f5021920361f081611019219e1cc835e909b1494419484b85d2036c08447d18f9e0fd23e1c74524451e2619590808f0f0dfc377872e8f071ee40f4849d1b091d2e2368ac308e51d1e2f38bd885cb0944172471fa3a2468a387c3e902de45e4366c6ef06b91af69b081e68d53026c0d645879d6e161c79886a927f60b0c6ea46a98b0e3cc475b82ab1d2d1a86011801502b9161e75b93f91d2e0a947194567844e08ac55245618a12213c4758895100a0ddc11784ad0f6a) (q (ReplayFast.packedGroup 6 0x3aca05ace2f00c6101c0b2826514022cbc02280b5236a02749b082311a6102d61328a01165e354c0b280b907d602d421880e902220aac12d86111caa23d410c932303860b0e974871e84cb059405c83eb016a38bc348843100c6101c161808d01d20aac3088e5504ca109433892e9104a2be405f802d03863d144998ff11a521a0c2dc8bf318ed099605c82c301d20aac30880b502ca39540468e2f00c6101c132802d1bd64b4c77681110e750a5e14b866b25a509960b2843101720b0c07482ab0e3e49fc0318611242a02d413283eb264604445f8853f0c7a11ba155c0b91c5e10c403182ab264a0b8c3cf891d0cd607e426042c382ca02e405a86910862018c6d0883306fe011404e837d23464c9416182f71e9d0dfe218869102ca368441980b51fe234a434182c30c2209941be837f1ece247c6c08425069b318c24c8c76858702e43489325049720ec63b4165857202d407bc281194e2e9c16182c1215d02e665380b8817b0bac7928833185902e634880b90136025c70840b9816a02e415580170d2210c403180bd01ee02740b28c771066327c1cb416588621a4405a80f716ae065c05e8c4b06c6105c038816518d614141a64165816a02e434880f7017a0aac2188171020a37e463e41058dfa0e5207bc0b50d2210c420b80710132059407b8b9f16c62a64553842501b620cc1c48b9515422ecc32f8499045a1ed424288f910f6153c3fc824b020903de0b28099017a02d405c82ab0046005c1b18e2f0d2210c403183b307ca20cc1c4841d255a08d407b8b271af635d468b8ceb105e35f207bc407084a03dc902441d816a0ecc1c484311066026405c82ab00461a447bb93851fe2360428491d2876702d404c869102ca2a8c05e8393016a02e41558171086237e20b2c099017a02d41b186910862105c03884e302ca0e2454c8ab307660d342f08a9c869b1b9c0b185ad25fd05962718099017a02d405c8363174e1a44218841700e210745d98a9917021b844198165123e2a845ba92ff0f6a2264449884511d20d34388871506520b0a20ec4e302c60ecc5cd8a951a3e20cc373891f08390ece1138229044a2cb44198b16817b02d405c82ab06c61a44218841700e20bbc05e809906f60e0c5518a9515322e6c1138225162d02f621880b501720aac17783630d22105c0388b5718d6065c05e8b9b18f90bbe45281f3827247420cbc2270452356462d40bd82de0dfc3778c3f18b60d8418383b318a102e61408c98816b1a4405a80bd01323aac05e8285013609ac05c86811e9102e605e828504d6026c05c80b516ce13bc0f98197004602f404d828504d60bbc04c80b9016a1a44218846520624e144738daa83e7065c01180bd013211bc23585812709065e05e8093017238bc0318407005a49f406f863e817b10c405e8425032e1c7c8d191d90272326405c80b51c5e1a44031840723ce3684046802d0526037c9694197817a02e405a86910862018c1558c9d002e05c40cb82ed013a13c40f9877c89e302f425c82aa832f05c4348809711ee2f547a48c7d0b72142470740bd8172037c05c80b51c5e1a442188063080e02f41558285002e008c2788097032e4c24306842f264a3c92278c0bd0556008c00b8285016a38bc348843100c6101c176809d05c605a40f9c2032571065e34888f717aa3d2476d40bda4fe065c8de80bd1931065e05c80b50d2210c40f98197118e389c63e8c5b06e630fa0cbd27f03e6326457c80bf0912468c0318611242a502c05c8e2f0d2210c420386851bfa3d2470b84f1005a469456e8e89025604b40cb835d16a202743c793b88d0b31f476d8c6b1156140c63b938724c507ce05c80b50d2210c404d8099017a09ac17786811e92247c81886850a0e33ac2838d41264e19b40f94681817202d45b342ef817202d42188b671c4d02f604c809b017202d43488431152a2a6455185071c4e0dd455540b99c5e10c4203872d17a60bbc12d8611018e1e2c0498b47110a49fc5be80b9027204cc3668681281102e6717843105de221493f872d017218442038451089902e62188bd30f160bbc442927f017220941018cb709b6160405e4b7d80c6101c01684ff1af122165a3878b01260bbc2188bd31c5e018c2038b7d110a474401688ff28112df63c58431168e024c04c8bd3016a38bc3488063080e3aac25c88ff00592d1e277878b0136026465382ef016a1a4422f826b1d551a06248868115f1117e6588b8b06d60d9c66b40b988621cb4267878b01260bbc2188bd324621cb4717806301722d1c05e87c909ae169a05cc611080e113422f80b9085e47446a29408968f101c9574add86664c4a3c5c0b50d221e2c0468da08f170bbc64c843117a6018c56e809d25a61cb412d80c723461bbc3088e2f080e1e2c0168d83234a1b546fc926109212b7605a8691012e3682177c063050a0aac00b8add1c12084410184071c5e0aac01180171bbe0a1405a843100c637e46028691013a2f540748b7d05de14145a34e09880e38bc1558023002e377c142843117a602d434882e316fa0bb404b8b4717aa141470482ee9c5f093c01482aa97ab1a444638ef91c4d22160b88dcc8f17101c00a80230556184464c89050c7f23fc81b82e0817b10c45e992310e5a02d4203809b013238bc142824504b6502c30880c7089a1e2c22f927f0172) (ReplayFast.packedGroup 6 0x45c7ae8395278a2e6c1778c6a85e703fc086927701be4cbc8b8810d01fe49dc21893d901be4cbc8fd8097254a14241208de481ff090405e810d086214fc04884f501be1a5499787cd1cb20dfc16680ff1ada379207fc2f30c7e142407f42f385e62d3207fcb33076617a433980ff1fca37847df44f596ae31f45688da11c2220cc9928c7718c6142424c84f48a7f02f4218853f0cd631dc4198da08cd7043405e853f00c6027412080b5086219ac5688c7d1382101c339850318d6037c70882e326b60b7c74780ed02a21a5c31984db0bee1dc432b467396663fa48b585e7007a50fc6ad466b821a02f429f8ad10932318c9928e108a7f02d40868063013a4c3c1bf82410862101c75486530c96037c34a932f0f1e396499293e126b6130429f8ac9079e2b5229fc53f0c7f0bcc62c453f85e6314c62a84990a0613d633983b286ff2b4c06f932f06fd090627a8063008a090404e810d016a101c06f8695265e1e4c3e08e591b6239ec9f0820b040608449c28d390a7d13d603180450482027405e810d016a101c4e08da101be384411d82e31cf639f41058217270a11a469c81ea8483043408784f501be090479284918d2a1f04173d0f310e236d417383d11771090605e810d086202d404b810f09ea20cc9c6921b26c631fc5ab8c7d185e31dc06984690a122f1c2ab88a2817b04341208491017913d606f82e2817b090404b8675016a10c46ee82eb017a30c42848c0f054a0aec27a86831fd24e3487444f59fde4e3487842418cea384427a810d04821f1406f8680848319d47b3843109ea19d408680b500c618fc215868504820df4452809d04a60114023866a8d0b18fc0869325086213d44198675016a018c038840701be36c416f93e101da18cc32b85f70d0a02449ad8697a70e3092342c2f715962b1c567916f152d1a0634b83f88c7f04349928675016a018c2d6cd1b085d13d633a810d1e5212ee6d0849181be29ca155c42b0df21b02120d325193a247421782e30c1a3102086c241193212449b7810d1b410a5e15591d0821b13d464c849126de018c120810d013a011493580b50c2248548d1940b086220cc95687c50f0e12ec2d68821052d16b63e287691dd20d5406f87a889771f141a883f4852f2d5c63b8c7d0976142414b44f5993212449b791a3048210c42d688330f8a1e1c31f82948923018c120810d24d602d430892151932093c21884070d02199c20e91bd09221c7c27a8cad0c9619442ef46818482512c1ea90ac8cd742b417b8a971206050ca27841d0b0211b22d6c5ad187d18fe4d08c3c8b5b16b461c45b988c60c0a2d6c2f9158914fe68086bc821b04341208431193202d4a0580630c2248544558407049e0244016853f034616a457c871f24fe468c1be8da11d1e4b022d4c2d726ba170229fc6111156468c120853f19ce0d74659878f0d2a4a9c6d0453f880e018c218824f19320434048802d234604e418382c287673a1c850410d8c22018c1208015013a22ac64c80ed004648548d1940b08620ecc1708293017e02ec0868315092208640d191d88767101c05a824f19321844218879f0c5a0eca086c6f301da0a4c05f80bb021a08640d192fc89e348dc2ef863305c110762428d6108c6136a1bfc2f318b90aae9b8886e852f3e8415d90048483018ca058611242a026464c80e9016a10c414b8241047e39b490e879108ce4b4c8de8d0b0e3d09969b082330432045c06491a48483026464c80e9016a10c413282410b5211a408b4265852e02648d18c99011a02d4218840704ca107406f92d3055602fc91f846704ea1d145d283ac8557026464c843123460a5c132841d01be02d41db80630c224854127837f092109962788297016a026464c83b7234602340318611242a502c127843105561cb406f92d304ca1a5432b85c90b5a46f4248871f23b213d437c87a9270614fa2d6c43100c6101c05f846303ea1362132c099193210c414b8063016a0234155872d01be4b4c8d1824f080e1e3c13280bf247e469413a835c84cb10c414b8063016a023404c82ab0e5a1f4c64c80df076e468c3089215049e099424844f1852e02d404c8c99076e03a48d1808d00c6184490a940b049e10c420384f105561cb426e84e101be4b4c68582010b5a1e3c1ae8139005a0a4c05f810c8b5b1abc2b484630922476437c87a90a7f0e9c3a844f1876e101c20e80df09e214fc3d486f30df2177c24885f7090914fe3b4876b09c113c63b6876f09c1107637793c6855732641db80e92346184412784070bee177c32b86f30d564b046c1871f017e29b214bc0b5013232641db80e92346025c0318611242a502c1278431080e482472a8355052e008c1d992d30b82070c10c823f0556124420e813b1ac2121623184e0883b3264203824f0c220edc0978399089a3692155c099052e10c415543b78c5a18cc96942ab9856468a14bc09923460d5464c808d00c6184490a824f016a10c4203802d052e0ecc96988ff017e124490e82aa87671e4433380df03f2503c3688726855710c404c91a323a232642038063011a093c016829706aa184472a80b501d24854a0592d30526342c120823304ca0aac1d982f5076d0ece8e884a7084a243c6298bbf189e125c0da93830a76315a1bfc6551b450aae62c82f518ed09963288da282cb15cc23940b98b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x844eb8739149619744ef853914a2102c69286411606140434b84d90da62932293c5390a4d1ce629c8a51069f194c1a74715893a12645258073147d1b3606989948a3f15cc28f46978a061424520807512cd1a2e2808565880e10ca039c407081219aa010c02100e6159434589f30aca0084039868b14a20f5c4ca468b8d164f8c34580e922aa3b12345c98307a60f6450745ab86724c4a2b2c02124361a5c03989950aca291c2a98223069e1a1451f80210b3f190420386531496196c24b8bf928ca026421b4565a58e008228dc5650d110d3e204810a80e721cc010c0730042167c2d585811306146c5ec899d0d0a265c24d834f07120e1c4cf89530d1615cc4cd434f8a362f644ce8685132e126c4c5854f23d2266c90c88b510820fcc8f4899b040608ec4a9816106ce1a2c1a7899f0f964da22d5c59f00e616ac366928b255a260a366d2ad131d16ae2d583d50d991b9e11a93b28b5727ac94589aa8b3f01cc2cf85aa8d9b28a494589cc8d7b1e7c16f45ab97b20734013801b01ae172c2ec8657081211ba2cfc57f0041146e28d85731289146e28d891107a6249228dc6851272163c2a784090816146c49483e10b5625343da86e3269a252432d84970b3e22c446187331b1e24f439a858512a1167e3da8e810b3e24342818075127516ae3e59286804301cc010851b12521b3435e894d0b564ab43448911127a487c4a287b50f9e4d2c9428203121a4704284825b27561d72366c9290d7a25342d5921f128a1f3c4a8934d26964a14488821b0406243455c91c1116a096c42093a88d7b3afc2d5c5ab07161f2c94386bc8b5725344a486851272246494589290b561b3428e89448d9b25343d9858f12520f8432d86e30dce230c45884971d02148c48645ab8b562bac36689448dcf176c015840908161ccc2a2893d0e7a1cd4496895106261692366c071013645bc486451ba5162462010c0730a364ab401043df87be2a0c3dc8a8a87bf1ecc3da8a7e8043172c2ec8bd90cae1a1431f8021251608d49d9923d0bb62f641c3802b06260fe48c383df24420d8c01385d905420b5417b8a7f140e2884545882f12e9008691e863f07d6176c01080270bb2174c36686670f9e467c15087511cfe0b8413e835525391b3631f85cb0bb2195c204840b138627344dd94550c8a44b489d852f22891b0611a93ac87ef08d41fb43df951e28ec5338a7b152625fc514865b0f660f7c0dc858f01ba1cf41128e848d7b1484015801b081612aa345c36f1d46262a344c409081636fa2d2c7c5284e4932293c57f14a101ce03984090a4e1694235452780e6149c2d2c65314a214e61ea89f28a4f1604013801b0812035c237451b804e006c20480d708d912ae0ae84da895315cc2364073949624d417b8072821715fc235407394961a1451f8935059a042c293807100e614845754073948e1ee4116865b093603742038a4d00e601d452085030b4a4b0c45b87f511b21a2c2918c9680eb101c205816d0a3613e2039ca4d148e1ee4116865b0936101c204840b12ce3a04284807300ea22c445b92c31aae21d43fa88d90c82188c33f914f0d16030c05186010bc611c425484e3190a208c4218a148953259c5268a4712120ff4520847b0ad2290c25584a88a4f01c428e8aea8217292c08587b90f661ebc5238a4d14a21494336410b8d0a28fc5258935080e042c5288539148e1474219410b926a292c4d986bd0d0a28fc32d849b01ba10243608a470a4e15e408587f711ba4cc434446c189360374116810b0fea22dc0f492190a02153c04d873912ce1b4c7408a4c8d7b1a1451f849b1f1d1a5e2528a428a4f087c11289950a4e259a252c40908161292342c6710d0914e606e849b045a042c3fa88b7243214e45d8854f148618fc4ca4685880e102407a84948ce7082410081ea8cd71994246463f83824cfa317d187250d16b61c28ccc8a7f468c992453b846234b227ac3d1110112ee440882b1ced0fee8b1832d214d0dfe1bf833b11350dfe1bf900d064a3fea1bfc323067a4222120c76f0ed61ea20dac4631049065e2fb84f0821b08fc1fd41059c8a128a05ec1b50a7502d605a80bd020a1f1c34a862d080e018c56c86630cce232c4d38cd926c626c2082c10d1e4a0434082921b1c21043605e81050f7e043405a843100c6101c9928df30b7601fc2fb8769032e0e2c90d83f9013a080c103801904c613c20cbc0b5086202f4031810d264a368404b80e906fe0b8a082c10d020a065c1208da087670dc41b38c4486ff1e7c3c8862d17a6247439385f705560e3a120c0b501d236c20cbcf25020b02f408680b508620f943e5819704820412179c407085651346e641059c22346c6d881052415090612080b4832f02d40cb82419a36139a0cbc063016a08fc05e87cb032e0bcc1f280ff04810bce3cf860d085e03ac9774241816a02f421887cb0e4e07ee2fb8656832f02d405e83e508621f2c2ca81058dda1c9c2fb865701ff18b431787a8817b043405a843100c6101c05e824101fe02345d285c305e627040cb837f07ca08fc08b8811278a041417785ac820b0bcc05e80ff06fe10c44198197012e31f408281fa86ff02f41798c5b05e602f40cb8c7f079630fa0cbc431021a03fc04b80bd05e602341208071032e12ec792419796ae065c63e89c1082e101c11f87c51cda) (ReplayFast.packedGroup 6 0xd3c1ef4021804e038c4a6868b004251040f4807314c90086013802b14ca009c03a802113c6038c4a6868b0f0601ca015c8b70fea009c03a802113c600ac4bb80e3129a08940af868b09321e0c42580c51516030c4cf86530fe5006e00d8a8281c7009c0848a8301c6278c03a802082134b1c0af40e381c601d408440e3804e00ac4bb822907c6149c53280e31392057c3e28027005625dc2528a770b161a2c9ef8a25255a088c14a8161133e050c18c4075804e4e72015c0270a461daa013c027005601d42918714830f13a45604141845239d2015c4070d2600ac0a0802702be176c2e585d90ba61c34114818714e21a2c204857f08d619040c48a55092e196c58182f505d61a5a0c4c68b080e1024342891713b21e0c49d4187869e057a015c15f003714742ba93c10056006c205857d09550506013815f14de05044df851109e9050603a8971080e102c6428a1d06de05842528a750d16251411281411002062c038851115d505064a287390b160f7441f87e1030e25ac0dc82fd259e28ca013c0270a461592013c0270282257a0c3c99b07ba25140db87390fc105060b18187004e057c252868b0056006c346815d131605044fd892503fa27fc3da82d30fd905060138187003600ac0ae898b0dc2058c10e81d903fa27fc23d87b5120e1a340af87530d160ff429389f704460a3c0c48ae10902050409f856b0d3617944fd86c70d461fb2111c363105a1f1473641fd89c6057c015851b0aea147418141d982be076496f89fe83b3101c2048257124a245c4fb84970445061e013815f12be061c0ec92ed13fe07f44928257893a088e1a78a0683fb101c20489170b3d07660af858303124bb44ff418982c61a2c20587b504522b848ef8e74804f057c01383c70ef9061e1b183f71059009e013815f030e00ac00d840b02ba254c26d84df0d76062428e897083131a244b7868b0f6a1d7445a83c911d6042429887c506d2255c4b193df121a03143da875d116620241118553036e0cbc0ec41878afe057a013c15f0afe1a2c0138aeb00e20dd4370815f0056006c20584d909b61aec09e815d031215f440388ef0e220f1c1ef934d0211009e410815f255a058c1ba86e102be00ac00d815d03fa0a3c013821d0a3a266a013c6e106ea058c00d802b02ba0a3c1f68021004e176414f87530d16102c0c388011006201c449883d11de4ec45fd857f09be1aec6cb87130f6614cc204834104ae09541569015202e10542978c10868310241a0900107a61bfa299c6012076401c2f380431b910a3e345840b0f6a08a480481870d76201426f88b50a9e32220fec01b005605740af81430a3a266c11487b502860a3c0fe8910851f0fb401089870ea60a3c1a7899c851f149c4cb865f0d161024175849725861904366846a83fb050c0fe847b093a126431f899c83fb0fb40108143130e036c1f1816306ea1634345840b051e137c34486bb133214c447788b903fa14cc644428f82861d4c366415f8f16283c41085cb0f16283c549878712fe0dd42ed86d90d1600ac01385d908160fb4010829f104e20ec1bd8a29062615b426f854f10560a3c32c8143134a15dc54387b51912057c45a46599fee404c1949018851f009c2ec83ed00420a7c4f3828f147614e41e989a48adb009c2ec83ed00420a7c4f3801b141e00ac0ae856d14f61964417828f0a7228ea417c409081620bc43d88850a5e210a32cc68b09a6079432c4885a1da0ca486e487ba1ce0ca486d4843a1be0ca487a482f8d161024205906120be416c269882e90771e2c4e6482f8a5e418a415c229043a2a1c2bb89a4904f009c2ec83ed00420a7c00d878b141e2a4c3c3897f06ea209c3e78bf71cda08d406b87f99f8a1fe2413c0270bb20fb4010829f13ce172c547865705d6208e865906d056244523c3c78b0bb6172c36c878710451e0e11687828f0f0fb4291840b09ba1e1c26c4823941e20861e3810880e701cc54547f9a19641b41578fcc8fe7102481f478b804e17641e7802102120a7c1ea83c307b227bc4c58b0d0f1a467a3c3c1090476009c2ec8021053e172c2698aeb0f0e06745fb86568c7f01cc4cb456d8ada18fa39cc0dd01b61ce23c3c68b0c0d1d9e3b388b28efb4ab4084476b880e272404d84348e7b08240d5473b913a103a1c6c38d111d0f761ee83e30042277239cca5d0d0a277238acaeb013626e2366c5810afe269234bc02113b11a361ee83e30042274232cc659058a0ab47e446599f6e0acc83046079e0e2eb483c4059808617d402c42a3903a20e202cc2a300b115e68d5805a8a7306fc1d444f581322baa169c0dd05a627dc34289d0897713d425d42d381b6038c492852713ed042e3e583f480b7181c02d410985a6291c084853914a210242938a3f0af2167c4ca82230215167e25280270b0a034c3a545798a72294401381090a4e129452182d3148e153c2a986cd0e95042e2cf810a8a4f101c204891685a7042429c92c714a10426013801b0a4e035c0848a470a724bb452841098a7229442bc86891486149c06180210e72277c52589d7126a036c01385d9045a1c5434681090aa61fcc4ca882705a60a7c147873a8af3149c0618739149624d401089d70a9e1a5c3468a468a4f14e45288527148e15e432c46978a7215e452845278a4e1a5a39dd35714591a5e49a8715045a)) (q (ReplayFast.packedGroup 6 0x41b419490f8841b40bc80d83291ff1001e1068205000d01ae2b880cd08ae11b2033c06b00cd16d605f863d053d16c60df81ea81e703cc01645a389363d322d0c053020239c4a30459f824212ca0e9d3c908ca074a2c7c61f0b6218722c6c0330f45162e3048ab08037006c6e144f1803613c2132c01b04c9065e00d81968b13006c368457d80364d6a2bbc01b119507d600d81f4889b006c22644ff803613fa130c01b04c1071600d81c48aeb006c695456d803638322b3c01b26c1159600d86488ab3006c6ff455380364c222a4c01b1d9114e600d8b608a67006c580453180362562293c01b0d85146e00d8ce28a27006c9ed44f580364f12274c01b265912ee00d91ec895b006c91b4275803609d2255c01b2389129600d89048903006c93944558036477220dc01b237d102e00d87408813006c8d24169803605a20bac01b02e9022e00d808a805b006c01644078036177a1fecae51eed0aa615482a51f8d0aa682e82a91f690f761ee90b287db006c1f588ff24064e121f1ca0905290f865d280c087bf006c0468cf9022d0f7615d82bd1fe90efe3c4906a877b15243a543a98dda146471543a384a6093c6ea43a187da12ea0dac0eb036908be11784ac873f17a4a23439d8a32353218cc5dd06310b4e2ee82d28737144c6fc43878cce22521b6c5f50e8d0d3e2f481a0869308bc2b3422b8456309a03fc6e900fd000e0018ec6868f006c16680d924f90d061b1870686331bcc43b42f58b1a1f7a172c7b51b290b4e3798d8280df03cc037428f95f241120d9c79706c1061e075882482c3094c127816102c626b445289b681eb3f0c1568fa8803303d400c92ad030e0ed40c3825304a2006493a83c713d9061e1298251003249d451583bb13e103d61298251003249d4172401981ea00641298251079e0f6418c8539132503d600c825304a2293c1da83cd147214e44d140db8fba3282014c7cd2735006600c823f04a609441fc878d07560a3a00cc25304a20bd41698341003200a429c83c3142100a61a0801905ea0b4c1ec898c80330bd400c87d10682036c0148a0281b700642ee82530b9a420c08586d880531ebc06c865d23d224844fe80db045a12741fa87cb052a00a42d1895c80530dbc0c380f480330064014418781b20f8c1298251030e0eac1d481b313f100a61a0834704a609441a4401985ea0e1c1c485cd0bba1b64129802904a200641bf815d069314e4147434787b226221a0c2f505a6253c5138341070e0d1c5068a8d269a0f4c4d143418682177412985cd0db2420c50642d384a6093c1bd82d2868f25ec112834115221ecc06c865d01b60dbc1a39221150a127407a43478f66036432e83e304a609440c383ab075229e40d9c7330366162c74243418712042a17fc23526b10bd64e5825304a20f641e189af0a722602172c2e507760f4c4c842e593da0f044c4428f851e27b41e18a0c851f0f541dd8a3881eb3a0445a8841117a22c42c483e11d461b8c654880d13da0e8c46140d9851e036407a932106820d1c24c834f128d03d606c828f01ea094c127825126424f8416e89150f3e1e443cc820b04064df41d8892705ca47f498193b306c6242c4a58ea312410b9649583b5126103d61478253049e09449f091f705ba1e7c3cc820b26fa0ec407a89c1135e26b417f89a881eb0a3c06c82e501ea4f843cf937d04a2093c16e821104061e448fb8349143e284c3dc91fd26064ecc1b18961144627a474088b110ea19fc20b82f506da430c50c436d9d0222d447585090a62058c195814085eb094c17a4349851e0364172825327c21e64128824f05ba082c1d891f70692292451582ff13e10d2612993e10f32094412782dd04160ec4101879123ee47f498193b306c60d244ae829525664e2a1a4c25306922a2417f8a368693094c751897312ca0bfe17f82f585ee43f207ad3e10f3e4df4128824f05ba080c3c880f5147a26d450b91fd26064ecc1b1896914c63a8c4fa42e5851e0b9417a82f904a6094487e839d21a10bd61cd83ed069e0bd2172c28f01b20b94129824f04a24f848fb82dd0f32106c51a434781ea093c12891f714bd0b9617c80f505ca28bc12883471a460ad4163905c868f0944175c2b3058a417206cc2eb051e03d452c834f14fa196c2c78253049e094499093e105ba25041a0879f0f221e6406c820b04064df41d88a1b14620d1c1fc8a44868f0f84129824f04a20be43dd822b21fa434485e839f07420d1c1a4929e869f093c12891f686830bac14780f5069e0d044a0434f85d60a3c07a849d093629621a0c497126d0c6652783c314550bd652483b514690b96129825107520eac105879905c903d607a867105c90bae14793e1049e094416e82030f224ada147c28f13aa0f1c4e742d386b60d643c78454851f0a3c4e989cf077a0efc4f292ad13090a3e12982510a7226144e7927507ae27920c3c1cb030d095e29086d30f2e16ea121c3ad075218ec4bc4223837e14e41d786b50f1a090c189421d96ea19145bc41fd8b6a20d20f4c6030bd2186a0ecc5f50bce41f20dcc79f0f221c9a0c5c203041607aa0c4c5592051061e12982510e9e0ec200dc01b080e057e290843282131ef40c340e38f8e1ca203ac7990eed01ce377835e80571ec42d040278dc60db438840218f2e1dda00dc15f004e006c0af85990042) (ReplayFast.packedGroup 6 0x69e00287a1042605f4063825b06be052c26a811f001e083c385829482fb052c0078659034e132416783db02fa38dc7268e690d36145a0bec3db059e052c0d384c9001e196400f93111e763c74382869b02fa186a1edc2cf001e19640028e3126223bea167c005059e38c418ec33b1e150b3e03d800f0cb2007c1ba861b119e21842068e37066a3cea0d3c54f034e1362151cf75066a394a0d3c1a7000a3c6484141a78296047c002800f08f20a520bec00f0cb2233c466886111aa10346bf8f3a829705f4a3184a70f4200143c987290296003c2258659052a1c1473493111e7505f603d814b034e0dbc1b38a6b02f909766698cd50aa2336a0d3c17d0296003c063807b112206040d38e371b5a17a40d08431102a15e478741a7834e05f40a5800f018e01ec44881810bce32ac98888591b3e46ac218805b1c79069e0a5800f112201ec00f833306ea38dc3c08caa82fb052c448807b030a394c03d88910296061400785e906664c44791414b801e001477d85e71c621a14988407b800a05f403d800f02963574773813d0bd2164c2ca8e4f1e02048434293ec829705f400287a10426052c063825b06be003c03d85e9048e007c4488011099e46546e98efb1e023b9c1ff83db00b21a9442c825d1dfd05f600287a10426052c063825b06be003c03d801f02fa224408f84d5232a0a8c385829506363bac0218a0a82fb00143d082130296031c12d835f001e01ec2f481a106664fb440d811d0ffa108c22086ad0d69052e0a5807b065a003c03d814b0f4200143c987290bd24c44a198f3a8297003c03d85e9000a3bec785804307b6218c40e814b28263b9a0a5c00f0bd2001477d83db10be235478585950b26393c2228f0080f738dc03d8041001e179c0a5840c81530cac944407b801e179c20a814b027a02a40028e3100f6367c00785e7082a216c3ec88630ffe21648d5801f182e186c7298705086239a471e84c700b60da4312414b800a38c442d87d9001e179c00f88910152305c30d8e530e0a135473440a9800a38c442d87d9001e007c0638e690e0a48ea03dc07b1c6e00dc0a5407b801e069c0548891003e001410987a1006a17a40a5817d04b601441af807b27a21fbc79d88d109aa517429e417d82fa031c02993d11e75052e00781a7003e1a8c5d0889f279a218c382814a834f003c0028efb174200dc9e6886310da10fa0a5c86d0155047e00287930f421fc2054c13d034e0b3c78c800f000a02a477d8ee70bce047c20983271c6102a609e81a7059e3c640198071001e02a43f587ef0ff6218c366811f063a052a054c03300f602a434542cf800a518c78086a31e39069e09e8005094e518c06381a7279a3bea0d3c00f027a01c42539463018e0144019807b0fca46ac69781a70a5e1b445bb86a31d360b3c75d46d1800a3bfc3518f14834f001410980c704b6081c09e81a70b260a2c5a945558aaa155c2a88be6895f475c42c811b023e1a7425785f123ae2eac42f836f27d11ad641b811d06261102342c68506720cb470246859c6219261978df08c4b3934a288df08beb06140208b9c842f0c7c18d8e68841f001410b8213040e083c7038e530a7b4654151450f81a63aaa151cf231de217d418d9310814b011c0ae4005800a16542cb927f0866001405285950b2e49fc21b40a5800a0a0429185210f26081c1fc8398801b173c97840058546003c00680a50dfa1c8c28781e9119e21843ca853d000a1a1229ec1e9119e21843ca801f0a9e04f434b84db064e1922287c0a50dfa003c00f8e3705cb179c29e40a585460d8c2a787a50f36085c3c9820705c60fe436880a5112200143bc8b910172189435a82870a1e0b52052c00f0bd2007c35d854f0b221654103820f027a00fc0f585ab1d760ce40ea8295014a2fa45f2834502420b92368c00f003e38dc71485e7081a216c3ec86190d06391a342c2c71e6918963cd87930a9e1de426a85910b2a164c312868518ce31cc6388c750a0619147b946858b2215441ea8c3c8c4b165426a85910b2e31ec6378c6518fe320428184971ebd11fe020847f0299188e27291e28897164c2ca844b1c9e1a1470942b18d361a743718e4c854b188c3128e4316ee3882151c00f0cb2153c3d2821705c61b4415282a3056238dc6e28011027a23b426f86e39e3238b2158c2bb1d190a8e7148ebb1b9e0f6c0088863067e0a8a152c2170f4a0b8c368800f0cb20a947148ebb07b6218c40e833b10710a9600782170f4a0b8c32c801f0a9e0a942358b7714021a0c30c88cf10c2103471b8f3505623a6a152c01f271a1b8c3418619119e21842068e37054a3a6a371ce47054a3a82368cee51cd20aec1528ded1d620af49c68f7e8d9b36a45d08eea8d87148c1ca46b58a9e2ddc4bc84708d47003c0638ee117411a5e01f93448d27021c016468d9bda0ca46e8468b80a2013a344c3291c6105060b181408d0b3dac19f8e4c8897112c70c8df10652380a225c44b1dee0c9c734467f80a2014c027465f8aaa33ea32dcc7b0d7e31e232cc5e50bd239a2324cf191dd518fe3258651080d187e32686550ab1187600a801d017602740d18c288c1301145f644b1824212c22efc5f10ebe1f6c20845db8e06103442f885b11aa1f648d7455597d2155467845d999720d822e9d0fd22720ca483a45cba24a0ca487d4571a22e))) (q (q (ReplayFast.packedGroup 6 0x465c8a644e7965e2ca489b44e5840a085408b44bb86660cdc85344b391b6238443444b19a760dac68944ab867e2282251c4ef191911e62f9803f1c91115e065802c889747d423042eb85d64bea0a5c14b0625112631c8460888b479c9708e4e88830ce419d902e887f115c2a34423a0da0cbc7fc4417865a0ce480e4403838600b21ffc7d90b1d0fb62338a6c87b70fa40b5804e86f301a4032804e800300041bc88490fd5017e02f808300ba036a1d2c6030f390ca6457922717310c760238246862f1d143bb42fd8cca20948de930a859f02ec02742bb8dda4d9215bc6f902ee32fc177802d09ea071c0274067970630d49f28294800b001403342b1800a2fb2151c0050c110996002858a84c7001430e4249800a0fb2123c0051ce5090600285a881ff001407f4219800a14ea10bc0050481084e0028264840f001418b41b7800a098a0d7c0050e1d06a60028e8a831f001439b417f800a1aba0bec0051c3905ee0028e9c82c7001436d414d800a063a0a5c0050d6105260028d2c8257001425d4123800a4c8a08fc0050955038600292b081b700148e740ab800a494a054c0050e990286002812a80f700143d4404f800a0862018c2330a35007e8de8cec802311dc02988870945003e002824f0ed21db43269253080d001605580111d1a02a405080050bce003a002c17b015606a4050800509fa003c448801f099a390c20688590fae00c40278477083e052c3024031814206a400780ab081a217c46a88590fae085c0bd8e43112200c403d800509fa09a471e84311ca6135c734869b2805031e0a493ae815702ac42b80a08157216c3ec80a903520284007801f0bce18643418e288153038405040a7893a3182050c0a11e2e00c40538f2308623c3c00284fd08ee3c545bb846302f63a6c79a82b71bb1028600780a71e46028479d803100e201ec00285910b2a165c66f8cdd01521c1477d81a516da08a40b192a1191102a603d80a714d63c8a053c0a10a021e4c3d0872701420a8c79d40a1800a13f41098207014e02840d7850109ae06aa050c0a702f2001427e84cb1e3a00c403d819d1c6e382c090803f106e1fec05040a78b2a16440be8f231c6e001427e84d71c1601ec007801f14121a5a050c8191176003a018c0db1c6e036c6cf80ab018e3714007811f1be20ffc0188d9100f6001427e867f0bce02a40bf84d1098a10547348e4d10b2218c42f82b10242219444487ff11aa2d0425884b30d8e05340508701036e1cd47108b771c86028c3ea85bf049211241d280a681b7038405580db023e382a06dc2bb006a091c06380ab00f6001427e812308c6376478a84030146131478e8121001e19fc06d42bb818e366415d8da6818f031c0d440a980f6001427e8e370bce4a5472684cb1e3239a40548e2c8353391c0708f1682f7001423284fc818f001427e807b001e10dc20b804f08d22e9c0bd9313018d05ee00f8d9f1c6e36cc71440c7803e01ec00284fd1b5a328440b87d91abe11a479a40ab8156394c0708f22815702ac6d680e11b3d02ae06382cf00f6001427e82130b2216541038295141205e40d484d702f602aa167c0c7054701ec1518294842f001427e8e4d099a37c2063c7930f421c9c10b8183000a13f4265800f00f6031c71b8e4d042e179c94a40e180f64c4a063c07b001e031c0708ca0815317c405442a583a211fa151c703001d02ae79d8dbd279a02aa0d3c7031415048e0918dd881c3459c070412385923cd203dc00509fa01ec0918339034d048e03d82cf02fa003c00f80c70546048c00284fd1c5a393410b8e531c6e01042f3841510b2216c3eb87d90c4638f427385c5054a398c3b884050dfa186a152c07b001e38dc2f3821700821054723885d11a60a9433d83d50c8d0b3e03d800509fa0b3c6cf833909ae366a167c07b000a13f416784d109ae394c19c8890859f003c03d867f000a13f426b88910b1a1fbc4318ba1067238da0d7c00509fa1344791407b80f639a415c8ee481c300d4a10407b859e1a6c03d8123000a13f419d833d1c5a37c40968e370be2003c0088dc503ca50540d7819d0e06367c0708ca51cc6217c3b08bb6859f0a8c726833b1ed50a8e00284fd094e132c266844a80f701ec718807b05460c7215ec02305410a8e03d81231dce084c3d080c704b60d7c8ca8684842f001427e81a789ae2242091c2fd0246069c448420f80264b9a0d3c00509fa135c03d81a70d123c2a0d3c011000a13f426b82fd034e0ca4346800509fa085c26b820e842f001423484fc841f3b9415e8f7e834f06bc3c9800509fa135c3d085010e4e39a400786590f4a16442ca8e29034e367c0ce8e470d2a1a0c48f41af800a181427e41a7803e1c0c30d88cf10c2329471b417d800a134427e414b9c9a1394053407b80f60cb41988e68824f011c04d86e4823f001426984fc80f7031c03d811f0666224208fc64900f7001427e84d300f60a8c03d8217065a003c385813d0022001427e84cd06c61e84109825b06be081c7268dc51c5a01240f2812d0dca0c4c0bc81af0ba238dc2738c171c7a222c91a407b800a135c27e4005842616442ca87a1000a01ec0a5811f02fa031c26a825b06be069c093836706ea346468e8505041d049e0d3814b02fa00143d08213018e096c1af9195024e38c20d3c00f000a069c71888471df5) (ReplayFast.packedGroup 6 0xc340988407048209bc08880d704320272192c3ff10b508e600c8238849b02cc47282d901d20fac00c804502220f7c0e18241081204c47a1924d1a3508e66d882e30caa037c25686cb096d03de3b6817c812b04b40f540138c020c02008c1f901be503c305800b8b1212da000c0130572002c6e080010d2237f404a818d054e0b048338f87214a16d44bc80b30536427c2eb824300220a1c792921b18fe034c6dd401181f20d4411c8d0d213a402c0198010812b0ae40058dfd0d2200047558e11050e0e241bd80df28120a9c16090671f0e429484e85b50202427c2468b1e8027004c15c800b1b821a446fe80950132044405a83f90f22093415382c120ce429484e85b507fa427a04ac2b90016004c6e0800101ee0ea2009c00b0d223aac04c8f248017004c005809505534d8c90d8d1b1f95025600982a90016006404a8325012a0aa4005865301a643cc1e78db4812b0aa49c6848305720a9c83286830016004c79282870a1e0344065843700da184404a8912864b0a1c325865108ce10dc5369409060b368c93f401385524e3400582b9003202640888083021e023405a848300260f949b180d308d2032c01680a1054e41948318ff70d0607545e34013a71a0ae4792928108ce004c153905908ee416a180c5e71b910aa615c811b00160aa408a42e9854e0afc7d342a981320ba411f936324360fe43c682e7174a039497982a9075e1a0c62883c318fd0ba604c80b505723c945d48013054e0afc7d38fb51f6216d423b8fb282370afc7dc408b80a2180c01b85e70885002e00582a70572000408d808b271a3e0c82e810105d20a1c708934d0ca636e2174c29d06f6125214ecc99086d022e08d800b057e0ae47da8f810202022c1438e11269a1b14556408b857e0a9c15c8fa725e60074005800101163844248837b0b8a09fa08dc00b054e0ae4000811b271a0ea4832905d0502412482b86030d0614c208dc3e5057e0a9c7dc8fa71f6a4bcc3418023016e098c1c4837b0502037c7d2932f092217242fb83131f7a3ebc6bb8fab064a0ba457b400b9cb23aac15f82a70572000400c853d050e022c9c69057054e4e3482e8f830202419472c82870bce10dc308940906860d448298eab11e61f9c31f885900161a6408d830107760c12045cfa725e618cc00e802301760a7404586950f1a38041d6453d9cb20a9c15c8001050214f49c690652092415c3018eab0cea14c229ece5900020a047558675057e0ae47dc8fa51bc63eba298c5e728b513f61438495a81210da248c633053a4bcc0118e1100ee0e241bd80df07ca1f140a585a488873bbc30c82e91ce10ff623b8c6287530114708934b269a08ec93c42e7847e045a11cc35128110206028860328bd004e5d18c52800300049f180128003004c21e8f2505720a9c160800120ce14f41f780310ca636d2009c2a70572000415f8fa70582419c2bc80130102119c82d867520ca1bf42c788cf10c223243eb83a9050a1f1c906927f20b241740049056810314f41f7857900261f449fe80df054e0ae400082bf1f4e0b048339065051a1c2c8308467010106be0c780d70ace3402040d05b08624174246905908ee2c441748c9a8013179c23b8008802715e415f82a7057200047d382c120ce14f4755923d07e60fd477481ff0402080c3c7878d0f221f2c68d846908ce0ebc1fe905d104a418c82d9065051a0a1438587050d06022413f906120d224bc2188b3f20b23fdc23b81d51815000600c800125e64fe4319801d016e02ec14e8013087a020411c8443035e0b9a221c7c70e8a193c2ac807b0cc6159211cc013010210f400092f3016e4f8c06f84908103004c21e8001271a4bdc7924013800218cc14e92f3017615e40098081003a06be142808b19690606715872d0bee1562045c0190f3207e424093430249020600987d100024e342da82bf0a7a0fbc15c93fd1f721c2c3828de51f7a13442364013800218cc9c682bf057214f475583f51dd21f2c32b83fd0bee3ee43828fbc80030b2c9f880010a8e15e2000c2cb01660a6c4bc85cf27e214f415c82c10b6a0fbc04581af01f210f404082831f0e08e4009804904fe402c1a1832f0302000211cc2c10572427c16583ef012a039c138806d092a427408c8239214a11dc69d8d0506de2e1204ac019005a09fc0e1830704850206059829b12f200640228095010214c427e8242835f0b2c9f880b312f20a6c04582c10572397c29e8019035e110c9c28045037e090c2c58231011213f627e8b668b170a6c0df83ef0032038427e802d025a20a40f582e90b0a37da221c1af059602cc14d89790b9e0b0415c8e5f0a7a00641418f870b1616342218181201633f402481db04860de427e817a8b1b163406b8169037e49441bc84e88b1b004c0248d2104fd162e16580b305820ae472f83ef0402080c06d900b065e2bb41748c86835f0b2c05982c1057214f49e9923d19fa4e148058f87065e060454d82e916b9022e9ee808b02163aaa045d3dd05720b2c29e843d00320a34088810f012a022c6fe81af08bd15e672c87d11c21151e29e83ef087a00c479281031b6914f615c82a705820afc82a9093271a3eb229dc567009d12ae096802c8063006401843bf89560efa297c05d210d0cde19983372101146e19990748a2f05a48f044fd860e0a6401644efa102)) (q (ReplayFast.packedGroup 6 0xa7e0008b7e817702ec150829f0386199c2ba4609879a0f641e08d2687db1a4497b83ed1cb918168a082c720f10ab60008e91055a38922f8c00120da0ab486545bf800241d415690d08b530f1c1e983d5180516960008cf281eb000407a82c50566414207ac00101e915f69fc857c8b4300042cbcfcd058a41b22cac00115cd164e83c93132239164683693132209163600088228b171f0432781c48afb000474893a11b9515e60208ff88adf09d41ae456584ea4bf22abc5b508d9152e13a836082ff05f40bf4547846a2fda29ec0bb0541130658e84c1178114c65a6850518a9143e3da87ad1b1112f627084d9025e5052174c69f0aae154460c41f383e64762054c3e700f602a417443b18e920ec225dc5590e4d128607f865684c74bcc319930b04c512562fb80b90cad124632a864d04e9120e330844d1c7111c6229882488ab335435f8d488887301c8e8440f8afe11ca1ffd409050d0ff68f384de87df02ac0bd43eb8a423bf21d4d40704064c2c2e7817a874b11ec57a430d84ea01ea17dc4370876146448e41d383a611aa166c2d707b5036633382cd01b20fac3e3855900f50bde7da93131fc50ba63a4840685bf21f437a840685b333141b78b788583131435c41f99a1207e46a442bfa5d249fa114c229153d0ae63e6869482ff05fc26f42a7a47e11c214dd39f168509d637b86f3080d0986130854a84bf18e403d424d8dae101a102c7450409092e69982de849318cc203424395362bc464a8af4847302ec2e042058e3a1c9403d41f986de2e220a2c3d9171d046e1028215023102562ac87288117064c0cd804e802302cc121829a801702c406b4009957e0512000c08b0236022c0088001001647dc143800911ca4704101934b0416199c9b786950f1a0eb40cb801908d2035404a408b81161a4400541018a224d7a005c1010016046e00882b905823e1c8279099006e2e9c85783a511e5002e00484690002040408d864100220ae4153800b0472082c10182db03f207ac1438da1289e1a041ec87c5289507e611c811b1cf600642b68cfc823703a411c41018116002408080cb00320344008843700da00b408e8ba7057237f40c680d301f20b0408d90a51f0e42648578139006e23cc13a90a90602216423a85b7111235cc93f411b974e004415c8001059a0b047c3909911e6218c418811b05f6493412f411b85f60f3c1e68c2080d302cc0348cfc8203004404582b905823e1c00083eb00120a9c83382d7023646d4034900b006642947c38101215e37f45d3843b0b421404288824a8237022c00880090572000416680d505823e1c84c82c1214a04048578dfd17422af443183cd0235022e00880090002119c8de8df480230024000801101161a4493b804523ee4704101820b236a199c47f88e508d20ff48c386948117022c96681110d22199c47f80450aea0fac4728241038604c42b783ac81173aa4348866711fe01142ba93850d2a1e341d492c104064dda008c009008a000400c80111cf6022c07480831a0e00b40e181f88117000400882c105720b34045904f213242bc6fe8d7683f3006468382e30f3207e41d6830d0959022e00082b900120a9c16080111cf60114005938511ca11a411c81bf04064d4c1a3400b8032419c16f81f901be18b4337800a80230b040048045057200041f5801900c2022c0748111013202d49cf80110166093401690a5213a048c0e9909f08ee37f463140118002022c16082a700120ae400c906725a60edc008400b8016503a045c0610582002402282b900020fac00c82bf016646d416b82d9005a159c1248069023a026c137826b050248f40458dfd08be424a045c009236a48f40e682b900020064233863308d246f404581eb046e0ba41f7845f05ee2c4458a8aed092e12ec80142e9a1163ff484a833d08fd0afe16082a70012011415c80010032419c24182bf20ca026c137826b05021a0c82a83ff11fe0ba49c243ff8f3e1e440fc80df0c5a503c2c4872883a702cc31e923f03a61182174d23d08bd09260228da1013a08d412442bf80c2368404e93d326720df468d827c823720c417d400980120004074811704660454173809902364dbc0cbcdb5079a0f3c5e5411b8002002408a80990572046c074811704660b9c15f8fb50d06492460083d319ad022e1f5819680130ae415f8fb500123e047dc8683086e0ba47d7808b1f490ba615c82bf1f6a00247c081011f721a0c7d791cb08ea09d60828ba08497096c5688b27051a09ac1b192911609002615c82bf07fe3ec47dc8fb500020b347d785e700123e946f7881f28c1002603082b905d2000416c82bf1f720ffc7d88601273e3ed43418dc10bce103c12586950f1a518446488cf0fae21840048fb3017e2b0c91f846303964f2418083ad005e09d435b813908a9103e2f380190126518446488cf0fae21840048fb3017e2b0c91f8463005a12f49e4424b8d063684910824a87ff0ae415f82e91b8200047dc8fb50d060b347d783ff1aee3e921ffc431016a026c7dc8fb50d0618cc00c82d705b2184413582811f5a0ffc9978ebf16cd0ffe1f581971f5a1cb47ad41978bee065c07b86568257166c2508e45081d036e3e7928480d302cc06d81df00d204aa1fec019008a4e1404ac0950af90ea616b80b311ca18cc1f58019008a018401681c3075a) (q (ReplayFast.packedGroup 6 0x4c4c88d402f88de07cc01782e7243a0394380402f88de043428e86cd021a10c405180a70a5e12349cf846d013a2f44383802f09a24bcc5e686c50a9e118420a885910c61f5c432881d0db611e413443e1867a42021d0cce11d9e2bbc24b8af486d730f461d8497187d0bbe28d9024842f1b2483e41f383e6148408641f3836a0e642d041b58b2a06d41bb9438836b14d462e4117a23641d489c863922150436086854d09510436219846f08da07cc25485c3021a06d407584270cd206e45e982e7071e0e8c226410d88da12a40f980630742043427280a3011a045c2d9891d0b8a173c10b86568533117c1b584970d09045e23685c31b9a132c39681b90e4e16ec53987cb071e0e8c17786f507c200b414c81168d6b0f641e68cda87431e7c0c38df2821b10cc0f984a9049e1394030808d2346326407482130b8646f430888130dde13ec0868ba508da132c314872d0b760d441d685a90742294a097c12f014907ce357846d08de12a40f982770866170c35a921d00c60234386c70d16a11c4e9df870f825a2ba2386c23f056e1c161ca843c856f0adc12988a48d6b0e645a88c9d0afe32b447b9381220a42e4889834107ba39aa0f9c43300c2093c25491a319321844046921d237a16cc1cc86b503e621bc01683e10526479a254c46f09521c12134d021204609a480747078582160405247058b4a1b3434e91bd0e034bcc07a46f989323392364d02b067e452a34ec0a3014d1a5e1a08b208d0f1dc424a468187d21bbc07f40cf8e42033a106c3bf041906a696d81a8876f173c1db92f08077010c01d430d87d20c320e8cfeb03a240f229fc53f273d0f7602183dc8cff4cdc026466f8dee1be46f382748c2f19ec88944ef8d0e0272164c03d0d0100ee01d803f1f39017e27786c700be0b245a085b70c2d18a63cb878d0e4d185e36382c900821b1c02f82c90c2e496c364869d0c8a4402313c4f505cd168e2da8bf086d72d3c623836b18a5112e3df844a8a9f1a5c362450b8b92195a119c8251be5045e539930b022e08cc0cb44efa0fa44848a58bcf21fd0c461888b1286830d0458391130e06445a1a6cc0b157a126460d40a79eaa0d347aa85a3014d12be293849288ef12b4171441f9f9e00e480f441d9fae0b1483e43dd807a3ea2194d11b21fa44e41949024872f0ca483542c1802e496214bcc990c220a3a13bc00120f20b147e941cba05641f419390fe819f1c6c07f844c8147028c69a8d930d22192c32883ed0d9a19d407a92f30cce03648e0932f0422219c1cb88f7000219ba051c69107da1b3400c926b01ea4bcc16b80a3019e4a0421384310839033e34880a307da364c13c8d350cfe01ec3e386cd01ea4bcc2e0932f1586072c0678277072e23dc2d040cf88c6192c3288019019d028e1f680611b2609e469a867f00f61f1c3d586cd0d2203d497982d70b824cbc12d864b0ca219d423688250a9e0a5c2198501058209f41cb88f70bf6000405142f58402079a051d06d22163f348829109220e1e54051847710b2216c28587d710fe189c314841f093e0bd42758d048583134413b839b06120b02174c59905d101a6a03806880bf0f74277401d803a017a007c655001d0cae19584ae828314140a044f1803213c2345c0011631143e1e3868a87530b5c1d4432980820ca2013c7b7004d0b5600082d48837006420d443f8f66143a0e4c1c9087d18fe3e283168737006431f417182e20e6a37fc0930112006401640ab84b602aa179c2f300f90aae155896c8deb1be465f429788620a5a371d1bd19310abe1578ff88db744bc9238bdb21b10abe80882af1f350a5e308927f052e468a34bd3130cb1078e301869683bb078c0ee82a28da30ce419d90388d9b005492f460580021812164d06f22460b247e746c780023fe481682c91f351b168389073209641d405690508aa7407c837832721f51186892906f067e407a1e8c46f08c215a423943c98792154c1e583d117d10d761ae93f5081115be2b7824f06b10f8601684f507c11ad6218871e8d63316463c837716a9154e66a83d717fd0f2660e8d4b079233ea22ac4551a9514de9fa855283f314dc0fc442d8b121caa188cb510efe13ec2168310826b04d402746af816a10ca352cc3d18f60f5c5e246a382ea13ea16fc2df00f512ee98e927e877f04f41df44838f8e1a5433184828897156425d876900f5033e225840681930324067802c8d3f1d0c03d42b787d20ada055cd9d01550fb6348865307d91a6e47b83970be10fb634d936307da034c0cb469ba62e1a4407a863326c60fb40cb8873261621c234cc5a917c20f3c5f7468d87822f82345c3b5079a2f7a0e3c1c9038e1d42344c3e9081200b4027813506c1185e2f3943f0c2d006e3e38d35003617dc394468596aa31641b58c488a6314c462c468398de2d6c2828c7a835306a474984068d0301047cc467f8cce2f4202cd1052212444487c910d00b241b2337cfcd222644146b890b88cc341d488d902515ba442a2e5c5cb20dd19660008fcf20de0abc866464f800242d48254649808635ba31ec37718a518e619a9312820b0414208462b885a00b2056c62b015918b62f6875f190502b60568477236609a22bac0010ae9189600092ba8c1318244404623a0da0b1c88a461d8002372c76e82c91c4916565a48b4d06e62d622bac5952245) (ReplayFast.packedGroup 6 0x41b40a48019220a010c75a81cd0ace0324027811d0252407420b80c6803b007c1ca801d0d9a009491e9384803b0094022809d00ba01840f981b5003e0e548828eb5004a011404e801d20da16ac80e41dd966a362424c8d6a82c3409419e9138826b0f847fc401f8002007c09a8083087a006401281b520da043c08883e9008a084c0a4c31d203a0ce42c84135803e00941f48045013a052400e81b5203a4414836833918d9007e000839907d200940a480830222043c00f80a1063a0064064401f873205241b18071003e093c2e682530bba22944d4820d138a25540b089b70d761b6437092c7124626f200fc02507320524087811101060fb41f4921b24420fe43c7879103ba04d4011816f0262013c0e182d5247e0a8400f80b9041a0dac31241dd821e04441f683e9008a346c0658533005a1a2402783b725e2070c15092d2829300941f4804500321b34160809d270a102402e801d250e08d40ee81490f1e3a0c4be83fc826b00940228456826304c409a42e78cf6445214cc0d3004902b689590c121b202b489741f39b42470472c416596960d945a6416383e630da091c4dd09c2048c2b484c2825717dc07f87690cad028e19b906d203a0cfc88b408d8c0642ea03ec3671899017e0a08c6e805f1efc39440258b4a0004017802508620e8a017c08d005e04ac90e85b517e20094046807d02560b9c072805f1cda1e340178ba523d2028c23183bd06d6132426383368257017c237407d811a017c017807d243a16d43fc408d8002009404685210369023602f859680fb028c012851d014d0096357807d004a00bc046812b1c2a14fc2d1412b886600940b1807c811b10cc0318025005e01f424482e7013a011c1608425089e16e203ec02500fa017c5d283e5047e0384017921d0b6a1dcc419808d086632643868b1280fb0094419869c804b1abc03e802501d6170c96e893300be00bc095872d08a210cc213844d04a22f5c589412b825601f401280eb0b864b74499805f014606d488791150c2e247a095c6af005e18c403e802509ca11d407c805f014604ac39685f70cae17dc36580190a4e112a095c1b5221e44141ee846302564442012c6af00fa170c02f80a305da327c01284a308e610cc39684cb0e3e0a62012c07d05da327c04185c300be00bc051816508661cb46f9802524fe0a660398298804b17dc31882f3004a4e0c5614165a21e059488242ed80be00bc0da910f220a32340b2cfcd20da1e5442f88ad0ff22d0c231852d2222166c0eb855a80fb0bb4051816500fa017c0178433084e109419385e1036a3232193c019064e12a43964327836a2d4488742ed805e0594231844f058210cc0318425013a011c181425fa0da407419390f882cb017c01780a304be0594053425f88c6029c2d387c9036a16820fac7c50d3d01f605a939f05d9017e017805f03ea01f43e5823f05ce03941f280a30b862e9440880830a4210cc6f98cbb0e4e1b5412f865707a1097e31a825e83eb01f4290805f00fa2134357807d0a421a7403e851b005d01f6000807d086207d41d1c02f273e0ada188cac5187e127461e42b78b6a03d20fac07d0a3a01f41ca805f005e028c05382e701ca487404685c3174a07d426984c90e9611cc8fa83bd23764f243cb805706c2346c97841f5814e0b9c0728ba506d60adc26884c70e9611cc8fa81f4856f029c90e820d04a6189c09c830709be507c2318bf083eb46ec9c0407d872a017c03e843302c720cc2128b5104ed01f641980a3014e487411f82e701ca10cc04680830b8600bc64c82b70b66175430693bf005a0c1ca0f831080bf11241cc852109ce170c1cc807d005e0e3c22883a30a4a01f42738399071e170c1d1808d010600bc229802d0dfa1c3c0fa848500bd01f61cc852101460e642738c9f06d60e3c2e183a30dde00bc27a872102c6116405f8b1300fa14c465d83cb0d0501f603e842b0aed058e21985c307460234041802d005e058c25f83e901460f142438472897f12fc6e644f5871e0e6427385c30746023404183e9005e18a40dc852f005a13d405f821325a6029429a843324fe16cc33f93be8a6b32f437a452f871e0e6427385c302e210cc93f87130b65139e1cc8521005e0e641c780a30d9a139c28dc4510032146c292c433084e113228dc6fd005e06e41ce84330582018c04e8047090a19fc02f44e7814e14943e485a70ac6058a185c30b06c1112605a815f0731058e22488c102c5107e810833d225500f620f8041007a3e6a0fac38f0732170c1d1808d0866018c377802f0c5206e40fa84630bf2139c1b092f50dc9139e0318399071e1bbc1f486112412326407482e104264984097c12f0d7107d65d283e909ce4b8c10980e503ea0ef2273c12f09b1121e1d186ef07d218c42fb82f3090e0d84356809f192609942258d10890f184493f809f090e05f2254c45108990f162198ddb1026150413243bf8cf6450202fc05f077e1b1a0f9cc43078a2eea086d1bd074100be00081f3021a00bc89a8fd1223600f42f3841510c6207483a834f073e409423cc4d522710cde19b8ff9066a40ba237d1e90d3907ce0f9802f221611bc90e82e701ca139c97982ea88df043488d8fd1007a44d42f3841510b246ac2189127262a11bc290839488df41d41a1846f00b642f2237d26b06a2409419390fc84d3))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc1f391bd057a0a9409f814480133f4400480c50d3113d627a83c7235a127455a44f587a60f1c5ff4381878e351a15ecaab052a0f4455482bd070208b432e849d160511560518295074230cc88542a5814644147e682a520390f263048009079238fc1748454844308840518189052a13d421e433f867e027414442b38a4e0b14159459b8c662bfc99a42c3858644c2103c20700f5165e755918a8b2b49d43198afe8aef42041628fda8ac7143c3468cc68a4f3f749898fac85b70b6c985443d852a137c27084a70a0214440848cd516e633a417a8775276104260848b6b08f633421b5c5d10de650d219ec347095a0b820a0ca0902820cf41a4822d19a90af615e8294867b10f4643836b19a90cc619e832d06620cbc806433d8da2425419e8ffc87f7149c19883fa8a4b10cc21d806324d1075e0eb85248a4f0fec19d908c80df0224138817300dd13de13a84070a4e09cc2138612857b0af41bb8b5c89eb2f841bb8b3a8703335c1bb8b74867f10dca048288842b08543d3882480cb0a041c091bd09ee1234247806502490b0e812913920ea44d485e833f058503f67c980fd1fa9112e27a839082ff05fc261436d88960db484d85e5212d0b9630182e4825304a40a98562868b0d14837456b81de124a1f3cff92626407a187c3e7061d15a62e884d888e300b407784708a83150458b456387261b9449740998132025e04b801c8ab7118468685ca89b3136429a84c282832bd454d814115e1153e9098f8c800b077c00242e789a2134c173424384860a522a5c3e3084a0e82193c55515f5087e193849d043d15062378b148a7f07540eb8f9e8a6b27842704533a2720cec83a453184ea0c24907924c87af1afc11683d715c23d8c5e14327862231fc1eb8bc6843f0c9c18841438a6636e40a1829518f212741eb8d8c828710ec28885331b72087c21f83110a622d540a18c690cb6365a298c49d07ae2ed40a185308a672ab45e3849d178914c624e8c951af914be5f48aaf093a2faa1d2caf1074a2a6a292cbdd1676471c5f4405f80be2d6a1ffc37b07fd017e02f8c7a81f744cc7f580fb1f2d146e1f281f50ad60082171d20b05c514360f8820c813b027421b436b86d6335a285c28707065022191c323067241aa281c3eb0a4221aa27cc297051e43aa27bc2870702502227ac27502e913be26486b885bb09ac16e44eb84d60a1a273c445041913963f18d0e897f2b8c05c854b072512a6105820303cd0b7635e82dc84ff1cc413f44a3850e0e0c0bd441b850e0e62185c34705c10b7620d82dd04220c2c1a3448787ca0f9c304448599020f5c5e4446f892e12745884305860a468a201c40309bd117624d8d3685d3127417440f381e62d1222ac49d09d6335a015c3a1164223f40ee83cb0d7e11540a48d970056154469e4455971211546a48d3f11fa365a22cc43f0f621ee46c640f39846305464a8c1c81df03bc07940758f2201d221ec10919ee10f464540218f1e008222bc497156d05d62ec8390818303040ba444b86da17cc2f4917488934754478443d8cba237a20bc1ef2482015a201c1f106fd0ff61a68abb093630221f0c265080d0b9e17390a7067a400a1eed1a308650e9e2749250857b321c651837516bd081e31d83a7057a081a03ed3cb00f90b3e05b82ce82d3035406681688327064c0c7c18f19f905160a283dd167905161e6814486cb2b6415c407d8d2201f43e3843b06ca1f1c38c936886cb0d94394402b8f621d9c01543dd879e2d12195c22d00550a2e81290fd065644e203ec3dd00fa0a2c0da43df9f1e41d489a8b39223501f63e7828b07ba34d403e43dd8cea00048828f8b2172444c83680351add0efe1df8c5f078e310a1e2c3c519b50f461ee83df07a22e221efc37506e235221eec29519aa0ddc5b943d186e62eba1e2cb8f06ea3542002c15303b6001401643bf87aa0f3c61c41fd882a07f418042dfa2ae4c4c846424da2b64c4c84841f78d9e0932063c7cd249501f64ed807d018d05960b293e6835305b416f81a90f3e07dc64943bd84ea0d7a1dbc4dd09c215a472743b380f6099437d43a38e7614321c7c64d080d0ace159905486d31b8c93f407d80fa2d641b48b4a80fb0dd403e43658dd60d920b2c3b302c90dbe8e891a309ee13e43078f4286d7197458143678002443a1b2c6e907350c7e18f906a86a703a4985413182620c5219bc0010c450c9e56a83d715590c761d583ad0526100a17acb0f07e223f46c342f3a73e1d2a176c5d70a150b9e19d8ada829305245c441dd83ba0b9c598849b1acd0b9e24b849d16450b0e38181e285331db43b4830c842719c448e41f3970e140c5c64197884e11720a4ca9f09322e12088c20905e902768de927e81070b9c88940258c9e42fa00ec0250292007408880830f960fe2041c01d0a4207cc041801d0e5a1b4c0cb4083803a0524012810f0222020c04e8045071e1bbc06580190d1107ce14c8148838719ec8164149803a1484012804509dd027600e8521013904de9268076813b0074012804500c20274219810f0222018413c80452346326409b835302de2f4c1ef41379932093c0c7804f005a070c09b82c280bb44c41df913e803f028c1a08294803b007400f870500b903262e29292818f0a5461a836f1691017600081b5004a007400f83951d6a043c0888083008a) (ReplayFast.packedGroup 6 0x11b429a80f5017e043207ec0fd08e1043637f843a80af0024086883308d209dc2d280570a9610ca02bc46904ee00048c5837b0afe00045e6805705da156c20e83d50bb504362bf8581027e0502079c43101e504261bb88c481fb10a42b540fb87ea0fcc3c893d68183082410880c080bf0d341fe849d069a115c1fe4057800215da027cd1b05da13c2015c1f9159a127425940098056488402b804f039e5054004846708d200ac28884df088a04241bf82ed09864b840b140578012013c015823507ca144402b823508d207ac26f81bb04420424176404f821a0024027802b07ca0064288814308da04cc350805f0caa01d401087c503ea1ddc3a5873f032e4d9c249405f81fa03ec955813d06c636e4352845900be0f5c242413388da0e5400c84df026e195431f87c502121ddc91f91e7058204cc20593bf244a0a720a1c10d009e00242bf813780020d8c00e814319e504360158235037a16049a4818880af033406a801903b600141588436809f00ac004804f00ae3ba407ecc4307b22eea07dc21f0d49015e000918a809f48f4015c009073206d46d0918b0a3a41b42f882c51f9a119c9c6810d2215002628e80090056013c26986a119fa015c31f818881e70a0430940578012013c3508cfd099200ac26986550c9a006402b839301e6155c2e08503279214c427b874a81e7013c00486a119fa03d2056c3d30a1e0eec5fa4057809e002435084c90056134c0108075041e19543268641003202b42e092f30e8a015c18e86b9008e101c1378288815b1a8467e850101e603f40568b67056503ce02b9082815b387c1088a80809f00ac956800901e6077c066846703b60124320801901f60e4c1f4824d271a02b414a88fd009d03ee01580f308ce00240ed80cd0092161401080750caa04f42808641003203ec9c688e5026e46f4096851100de1bfc4468b6702920e8416f414987f606c41e3814902b60e0469b849b1629056e2378c951a8103ee00c935701f603f48de83a105be2d9c2048e1e81fb0af42f840fba106165c9c8890101e22a02079c019001200ac2c280f50992056c0a980ef82c211b2015c00901de1a8467e800901de1a8401585110992134c09e80f301ea170497993c902820dec14a83630e964c9412d8281048603ec0e8800101f903ee17b81d701f5050635a869881e7002407786a10056144426484d306c604f407a85c125e64f24079843105e503ce1e983d501e503be01582ed0012190400c81b30092076c06681df0382088c14a843f0436013e14a836300320e4c00083e908120934027813d003214440a9814101de0e820e0c1df03b601249fc938d049a0dec68681c0849b0e4c204856d009d088e00481b3019a119c01580ad04370f9406680490032054c00286ff086d02b61c981df07d2076c02480190812013c03780050ada09c475586c50a660cec05641bd837a07b20e0c62f0b8106ce07a802b00120064269846d017e1324269815300de464c23686ff086e01b42148ac305fe112447881b3072503161e383bb07aa349a037c15b02a600b2015c009018a00ac0e794148057002406284d300560a54280846d03820e84297844f03a209341e683d900de0f1494582d883a3197c17483268383134c23684c905d648fc05f85b527921d2c851939e818b0024062804903b6119c06681df05da006428881530dfe00b40e881c1067d07469fc8379051107062048271111a0d643cb88e2818b0314015800908da0064264815b02a6058417583a1273200b437f8ad682c348fc05f85b527922b0c0168429273d0316269800880570024841802b00af049c146402b8012420c1768d0d09a6015c096802b2516088c9c69348805700240ad82ed2106343409680190056033437f802d04e20a0a015c00905da420c1fd84d3025a1324224851100ae04f42808641082e086c236828d08621bfc4e38cbd03ba2c8439983cb00560dd40a44009818a058400487c50eee1cfc31f851109be04241108023039e06262e080f4818b0bb40b080c50012144426f84a703a20a5411081c1074214bc000818908ce073c8de84c3084210c41ff41c18382000481281d52265088611a814483a30dec201416188d2118c280857f0b0205842d283a10a5e46f41ec806e82c3118c2bf82e702c246f40bfc3d503b90586062800906f615fc176846906fe0c4c0118700818b0314004851109be129c198829502c23ba41fa83f305da1e343c881ff04060744146843109260e840bf81c083a3119c0e78afc83832f945f4847b167505fe29f81d082c30fdc11a82ed028b07ac0dd81c1098504261f280750a361f140bf40c588c600241fa83f30f22080c412800108a901be6488cff15f61e0c67d4009801203141c983630a02006428884df094e05140008109074201bc0b08467179a11148de83e7271a088400083c90b2a158a110c1cd01aa0334016811d08fe0d120b0c1ef0549042614a843d074a04241128b72828b002426f8511000205840a2846709cd05160f7818909e90026234857f0b02051400080090d6a14ba0a2c57f027f16042d440c58a02190428880c509be051419880010442119c222813f22160a2c88d422184420a960c4852e828b19040e681ef08ce0cc42228001065204fe1d091bd057a4e342f840c58c82118c2bf84690b020cc400080090742)) (q (ReplayFast.packedGroup 6 0x10ac3e7839b23d632b2043c02309721a8a03fc393263a0e6a035d07d00bf4c4c8904057810e449201ec00700ca022404d8019007a015c290807f1976095c36984331be619542bf81970175015e01e801900be015c3b687690c9a07dc0eb826480af001c0328089007a017c120805680bf00f496f800700ca026c00c843300d602342fb876d0ed21dc436784d5000219340fb80cf07260c3427b81b7038e017ca0093f10b7e0f1c0bc405f800e01940e3809300bd033e003806501260a0400c92ad07f2080c10d81c1038e017e02f91b50aad017e2df83d300bd0236035800700ca0234219406b8ca600f60038065012602241408019007a0e24290843300d60bb468d842f264a037c04f8215019d037e0dc862908e2008c29a870f25e616041d5860880d71f1c0d7403d800e0194044809b003200f428e843306ca0bb468d939b257e10bc09987910406027c412403d807a12540038065007a015e04d8132807b001c032803d0866024c0448281013600641108ad900ae17dc0648393097e10bc0b7847080af001c0328089007a10cc56c8d350442024c04d80190002068c02b8129005a0294238806b0b0215a42174057876e083201ec03d092a00f402b408d8136002201ec0650862001c140809b06c600f426a938115c6037c33a82050002023206fc67500ca10c400382810f9e4cbc90680df011a4a1c0f8408d8aa6072c0ec840d10b61f6430c9457011900f600380651a6a364c33a84310126026c1b1801901e607441028127000200f426984c9025203bc07a4127811211a41098127019a01ba109d33b06fd081614a895b000205cc2c0859d016a09741e7834907e233ec57d8cef0ac22de20e8c019000e019469a80f31b2619d4218837b0f9e4cbc943920d01be049c0f881d108d200f20f8d31504c609dc1ec86f919f500f61b6846103e200f4a1f41f1883e515c10b40f38ca20e6c24080f2835310ec28c843707060a1c285940b035201b4109820480cb37a403241d7a7f20ab2032c06508750696190901a80cb148c00c8065034a12540eb87690eda17dc1c983e90d9e10dc248812283af1da43b683e50c9a07dc132843680af001c291805683a3143426f41c787424c520d4c437057e13f20d2c43b00ca148c0994143841a050a0d1c3e30b2505e62a08a05093a11720bac22d045101960038065086e3afc2854065800e019414341738b520502032c00700ca10dc308839b0876087c6c98d350a461444281918f24fe05cc26a84ee82e7194c0b98467271a111c1d5818b0c1105ce15b846c81af006401681d701ad01960038437043e364c69a8ea90c9600642318f63086e10ec93f806509a21314111414b861e052a05ac0b5223d050e0a1906f203e215487d4143a626096c84040b5a62641ea043d3132101001e04380b50da6001a091c0ff07c1001e04380b50e46090c38d87210bee048c25084870b02001a091c0870032120a05ac087024614ac21d8433016a0e141ee8529052213740f88db7058608341884123810e00746f440bb8a6a138426c92eb014a10ea043c12301761db43b481430bee006400e9339034a021c219864d07220fa418681a91926084c3568c990895050e21d8523086e048c05d876d0ed20e641f28265027f006432681f6817702ec24a812382e600740d2819d1bae05cc05d801d033a068c0d281791a360bb421980b5027e1e4411e812309c610940539139223641d48989135204a1c0c01f83a282471e9c21988130916048a09fc173017600740d28433016a0bb468d819d003204fc21281430586147c0534143834a02440d1827924aa0df41b7851f09721f4c0e3413f82e602ec00e81a5086602d468d819d0122021c0bc8019102611c408e814305c604fc1b684e1076e11a410681d1082619620a1c195034609e4978814309f105ce21d8523026602ee00c80bb0bee05d43cf86650cce198c24086ab0d5a0a0c21d8437193205cc3614283803a510c0d2881282e71e7c452836102e62b620bac0bb26da17dc36c84050d4e4cbc1cc81750522148c38b88830866118c1b440bb8ca602ea120c7c1035f2b6434a40bb84820a2400c801d01b6068c0ca808701220e441f481af04820a0c144801d01b60e44048864b0ca202ec1a882ab076d02ee00e80db0722068c00c844b01ea04fc05d82cc8513067400e42838482069400e427797c62fa424c8aae84e30b446724241a7960e649a684370c961944120426389da2aba120c019072a09d41cc87cf038a0904184826302c5071e3988355094a00b407f807b038e0f6a0dbc6f7036d098e1e983bb1779096e98983971ff104be5b28b84824f026c093812e84a3148c00e424d8b1215640db4249a0ea0ce4812424385221492120c399072a4d2c99782010cca0c141b042238726463c93f86b909ed088656c932e843f4cbc33383fe8437109c25741f5886e326403e41d78ace04ea0e8c001055d042608484b08383006423b41bd8afa18720d9c20b0751062631b82da82c3094c255415b84a209220a4c5c90981050e01182408037006c348413fa7f2098a09bc58b0d2104ce02b8009021b007421d4057821a015c00484bd021a015c004801902660f9409b4133819a0064099839307d204de06680d509c214d400286ff086904ce00c84e10a6a01bc37f843500da0a0a086c00900ae) (q (ReplayFast.packedGroup 6 0x161431988e51ad1039e2c280e701d61a3c87140eb8ca6039e0eb858500621dec010802f026502de32986770205022e0f2847280e707640eb800119ea03ac018801925da462c073808b00e601240578653016e17042f885bf02220e840a780fc816f01249679357025a0d1c9c640738422006495680f52322168431980b726161dbc2e082d701e24b3c274812d029601cc0da40e783b606fc094408b81d600c4073843b023e075c07580e708764ab404585a081cf039c00e408b811607b40f08021005e06d20ecc58500e9075e018800719e90706003835e82d307340a14127a3ce4dca088d2ad036a0d8c0ec816481d733d40758231024e044407a928d0c660704150412781d633d400081350062006497685850ca605a40eb812704320e8410b85be81d733d4000813500624bb400e80eb0ca6075c09383a107bd08160188006823317dc3b6864d029a101a001c0010005023e965845a810b00640478085010d00ce019811881cb09bc07241bd837a08120e0c1bd059d00460de8010824706f409141b3837a0eca098c1bd026102ee0de80ba811706f40454189837a0fba07bc1bd01ed05f60de837882f706f4151414d837a099207fc1bd01fd04be0de817c821f06f40bd40e9837a46c2073c1bd029903860de80e0814306f4050407b837a01ea053c019019a0354069846701ce368488585f1271a46f41df92ed014d039e328864b00fa10dc036861123460b4c20340e58d660702007c1bd001d02ae003828c80f3000403c907c810f06f4118853a802f005c183835c810317dc12786ad15c6101c3b4876d0155014e23e801c80a3135421d4035a73e16d40c4403385aa0d4c2e780e90002043c0728203041600d483a907f20fa19ec2f18c130066021c56f81b28067043c7c2907d01ce039407c904b0102034401981611ff100d60008051021e00d41638f9480a317bc2f49148806b06f416a83530b9e000408780e901ca080c1058eaf058e00d40298051225242fc043828d0456089c8c78c12806b000409782c7006a44da097c00100f30b1c8a44035806a0b541a985d70b8e188400080f900f209643f487ef11a6218c4688795224619ec323858f0ea61afc37e86d9224900960008024821304240978b96837b081c0de412b80a200dc2f386030255079e2f681e6847348fc2da8543053505fe15a90108293175c0a4408782fe438203fc017010d00f601e859900fd08ae251828c83fb178c0fe4229a3de0bd2113c3ff051908961278304829317740a4422380320cf20c7c207031d087e2fb829884371b4c2ae421791ca307a10ac6d514d1075e0c58469095105ae18d81d682bb2d0c059846c823f001402481cf040e05ac0ae4005840e077c0ed8019019a012400284d326aa047c21b416da4fe0d6a09bc16d026d084e0bc83cf03b908361038049000a10e20f2c1e50ef5081e9fd82ac83cf0754647417f81d205fa0f1c7cd255106ee33c853d03cd031606281e3040d02c6118801903d607bc91680b103760114349420799b60ed466741e387860f3c66341ad840e0e3429581ad1d5e08c42d686fd07163684885913520ea4094177803f03c64d1485e85fb24a9081e1c6852b035a4f0c7578231035602440b38bd3003203f405342058032047c29c4189891a06242474187851a0da208dc099030e046c008921b1d5e37a41cc4187813210ec2888eaf051a202c0fb921b0afe01d400c864d0caa119c21b818724fe29cc1de938d0d3507de3698a6883e3080c10881aa83370a0400e416b833605aa0ecc6ef005d064e757814f039d05ae7578192801b05ac00641d78002440a09ac4410269041e17c8107045507463bf80870c55072e142801c838f026421d401f8e5a007a0dcc2a717e106be11385070dc20ddc1dc41a9813237a20d1ceaf25ee007408a417f9d5e007408c417780760b220b8c7bf0c3e1934216414185020a22034c2d700d103ae2c281ee802337a497b8011050e034c0b8837b1bea03ac093817280234bdc0a08eaf0092034c008823f048e03a41ff843680230504757839301a60124372818d09d6004416a416f81d64c940b74141828204520bac011037e4fba0a0c0d3028206a40ba8140819f033c66a41759d5e0a1c0c6921b231e49341bf856282df02cc6764141828205bc11f837b07f248048f88287031a1e34a1581b3075d05be21d81750e3a1c941c1814109fa0a1c136816f0ce20bea0bac1411d5e225a0a0c14106f605ca0a0c37f02e24ed40a041719d5e0e4c90084fc82df081c969416d8ec61d948a64137a28a1d848a3412b9ce2186a094c2cb047203d2093c467096e2092079c24f00da00b2077c6d31995037e28a816d0355033e1e68be881771e5c3c6812a815b02b42b1400da4e200342b7407f869205d201ec349007a089458a4065a2464c4c83f403d869205d45c44007800e17dc05d800100fe00f403286fd0dda1c8465d84a11b3a161c1728ed680cb001c2fb80bb00fe00f400c84950d9e10cc215838e800f00f40328007017606e4376807f073a1c9c3e485bb05da0e0c00081710626071c0bf85d280cb001c032809b00fe04ca05dc511007902360ec906f0bd2448203fc03d000e0194140809b0032023403f84830bee0e4c0bb931d026e12fa03fc00700ca00f428884330856023404d8db700fd023601e85110866) (ReplayFast.packedGroup 6 0x4001803b0ff2006c1d04009833e011c00384d5041e1a84290843119fa0024101813317ee194c0b940098a3a058400c802d014203ac29084d5048a1f4400440eb83c211b411c80f481cb1804a0d834e81c7175c3568564813f04bc04f40df81be2f241e9829481bf037c1ea829481bf0034640403380660452062c0cd0a2e08c40ed8193037900ee2b880c5063e420201cc17700763ebc01c8ffe81b308dc2bd81ea81af000402a405b8c0219ec180405581be000e95d80e32266446c83a80d90f2a216c3ec885f11aa010c89a91311d86190402a913901ae1c0c2fe85ff235e163c3ad87570005015688d90752626015419090fc80ab03942fb9075223644d43ca885b0fb221648d585e904a61ab402a9195217a0d0c0f48dc700b61bf433a91270db202ec08c40e5a0ea446c989832d2215038e88d90750f2a218c40e8043226a0394885839f01c5039683a913501b2446c3ca885b0fb24aec07290bd028210ea072d11b008617a406c860303d2371c06b86fd0cea1a1c89c40e389ae44e206cc0d92272135406f40d981b21aec29990751072446a06cc81b10c203647c78ca52235037e83a824904d1036604c911b01b2001c95d40d98cc2442c83a9313066a11e206bd11b034e44c2063c4e51741031619a816a80c3153400380c70ae61534030872d1d3e04ca030c43b0a3e072c336843b00c20314176939b0f924e02062c5f7003234d415c85af0f9a078c07f8481024a0804356856e816f0e2c00e40a78002407204ac2350b61006e1b18547001a006c0624087a3b210bc306816c8037006c04383630d22364c14282731a6a4cac3258daf0735006e00d83630a8e2d9a047c4990211022e00c80fd1025006e1b180190f8e006c2e885d70b92113404a401b80320d8c00d40878d220d8c04387c70a8e0594377868101c617dc37780e30032364c00d80d90d5a0daa043c3630a8e06d2042cb5b06ee317a03fc1ff0e7901ee00c847080e705cc58680c480b3028c2c8403d81664e12013d18f0835008627981b2801b009c01e801d08764ab40108027007a3c440068059036a0cda02cc6d3004100f62918027255a055c01086d3011e08c42c185b10d9e003400c935103de062c3398045010e04c40d58e8307210036018800700e600f411880210bee1dc401392ad02ae1b3c36980df26aa19cc0c5925d028a119c10c8131008a2394000822300b200340334073807a00843b8815703dd00f60108771007a07bc013801d00a100f6013801d255a081401e81b5014d00f6013801d087600842fb87690eda00643658719024610da015cff9058e40b2007c00f0509009e01080270bee1dc40188019005607bc8c980f50c6600f4356919502b6087c13a860b038100f601380210ed21db400c92cf0b3600f4289807a807b18cc2fb879f0d4e03940ad402b8042009c3b4876d006201cc01581df03b600f40c4808a805700ac01ec021004e00c400c8491019a035400385370632003a015c07f0042009c042803d26ae00040188019255a4bb42df80b70056152470d8075074100ae01580070be102de07b800f0117001c142407f8ca6009a039c03d26ae00840138771006201fc042803d0042009c2fb804905ba01ca03fc5f7003219cc0c582e11a0e12b413680cd01aa1aac35680d680e70084956807307262d9c2f840738bee1da43b680190c9a093201ec021004e17dc3b4876d0ee20064956938d11ca18cc12692cf0d5a056c13781b7050a01cc1c9402780424ab497680850da6009c03f83e3078e00f203fc02101160b2c16a80b3004e1404369808500324ab403f80b7066e2d9c4b68c9d01aa03ca05bc0270a02022c00c807f00420b5416586d30d9e161404292ad072647444b684cf1aa6062c05b92cf1a060a1a05bc0b327de09ac5b7408b8b0a4d4201ecb0b03e614142848d42804f00840138001016e1b4c36786d70b0a02140188019255a4bb495d817908d611440cb84f7006a0e4c0454027a5ea009c05b80210da6021401892ad007a2aa431281b1093a0ddc1b98b74807b008436786d70b0a4ab401e82d50c0a131c0e940038006235a073c00311f5037600188c2804f008436992ed255a02141e8802700421b3c36b8585255a00f600c82d50c0a0cdc1f5867d09ed009e04280210da64ab49768001016e16140188753039a009c1e383a0804f00f41e8822910a2236442988790fee213c47586bb273a23f49c780dd004e34541c98511221d037635d83b90f0a037455280e71725037635d8267077206bc3c286df0dba03ac6b18b2d1aea037499e880e81d71854584864301da039c592893f128603aa076cd5514ae296c075c511117e44f4454855e81cf037496840b7820616148af403f807e15e4837403f808600fc80f408582ae16140c58673010a495a03ac323034a3fe2039c287032a06740c58085050d00862c2877b0ca60084039877b00ea049c010803100e64ab47558bcd02d1022e5b3858c80eb4d5c9c681ee80430084045402f82c20d72010c0e7016e075c018802100ea00bc00c8133029e055407e40e780e600c495680b71d56075c08b803100e64ab475581d725da462c1d040738b0a039c039877a81cf039c1188585003206fc9ab8293062e07ac60684e880e703ac0ec80e703ae01cc00c824b05c209b410880ed01360e9a075c0e70462)))) (q (q (ReplayFast.packedGroup 6 0xc24a806b0eda04fc00180bb029a0022035c00714d20004071800714d2000c291805680d33a2481581c300a9006600c81d080cf006403f4063803203b2008c011042500f6008803c80c3004405540598022047a02bc0110265014e00881ce80a300440a3404b80220772023c0190acd00e600893848067004467e4031802246d2017c01115f500a60088aec804f004454d402580222b52011c011166d00860088b34803f0044598401b80222caa00bcb1b002300c401080170132006c008801f047e48049da837b2436063414380c9021d008600b809900a2006a00fc0170346026400d8287031a202c06580d100223abc00f81c701e61c8c01080270275008600b80990036004426381c68037008400d802317960f3462f4023802e001c04c8023047e00ca011c75302e5008604c823f01c1007e04c84368037005c0038eaf01de0e6200bc099051a026408a8021002e08fc04c8032802f035c53083ed002e0084075809908760004041852107da03ac06b8eaf01be1ac424b863d169d005e01083ed01d6000406b8eaf002e06d40414017813210dc21484270042032c068801b04f609f407992e90dde005a00dc6fd013203e40b78024802b002c0754013a0fa412c83f906f0cf635ba005c0030d21002602984368007192c3288019000e000c004800b051a026c14290a30126018c308840700260c64011807b0975004e325865107da006430884072812199c009861100d223fc023828e8027013c003865302e6006c2d0400b8012194c1f6800b0a4a013c0ab81728017192c32880190006001c128807d0c22101c0fa8667234601b400980091a6a02740058015003e0a841848091010d007e128800700fa192c3288af90449002e0178023017e0c2a004c0030c96194400c80070012002c00f825100fa07d4025861100da468c333840705a6008c18580bf0139007e00386510ca6192c00180090052000400c8181009e043400f8067012e4e02014c001003219d48369113220a192485c861100ae101a005c0090006002c009c2510181002e23484671b26192c32883ed0032001c21d810d00c6011413080c5039e361418140098006192c32883ed0032001c146809b050a428c04980630c2201840c0804f080e004c000805500ae006c0059385039e46d4057807b2582204c004808b0885004e32586510032000c00382850c22101c8518181051a026c00080390cea004c01480578b22097c3568058805302341f68675003600a420a91211f9e44743858185198500a6431885b103a1f640d0907920fa1c2c2c74013a04e029c7cd901f205632bc385832480070fb433a8007086e10cc001802908ce00e4000806b00ae407c8108013205501ae88391130026441202bc05720e22b7488c405780ae004c56e907c80af023489080e520dd00a60af8029000e10dc2198251050a0fb4001864b000e0004051808100e900a61f6866b000e10cc21b800304a2026c0af865300e200a4000805680530a542808d9307da131c2688545005200042c880b500d6006c2aa865f016e1c2413840918912114c23180190cca10943258651000e01f4308840700da19bc16980e9041208041ab809103ea027c3c683ad25d1027e5fe86510032001c03e86110ca6027c054908302c50246003864b0ca2006403e8611080e01b4169846301d208041048bfd0ca64cbc1c3809101b503a632586510032001c03e8611080e15bc1848217051a0a5a04ec46d0c96194400c800700fa1844203806d0ca63d8c2c0842f15b2027422382fd265e082c06dc08b0c110306233800700fa3d8c0c340b795f62bd42a88af280a3014400840a58d9e0bb2012c025053e15d4095868a81234e342ab408ba31a0ec203fc4ff08d5013e00383f30216013c11d843b046a01fc05280f70a6901fe77487d10929013e00c823b021a10ec03f84e109b61aac77485f70116346c101804f050a09fc70a849481171f3c0e2407f8afe03dc05b801d00fe07c406d823b0356024407491fd02ce1e4404540b787ea15fc3e78d1b08c602dc07d8812816f10cc3e7878f012603dc3548463016e00842bf883308d21094060863303f604ca060c019018213ec26580fc816f1f2c05b91fd0112080c219872f17a608ca07bc00709ae15fc266846301ee0084396810d0876022407d843301fe088468d85b281ff20cc8e881cb28122f6407ec0010d2e015207bc57f099a056406d823b02a247f43c787912886022e68d808a81eb154419540f182ae06b2075c0eb18fe0f5461f40ed8da61efc29080ef114e001c0b840eb801a2f1c1e98c3e81c3008401940078042001a069c67b00a9008601081a301a603ac0b940218346026421b81a9038e0fb408d80bb0eda038436780190f3e124401040eb81320aa2070c76d0dae1b3c3b480190245015e02c8057286601aa037ceaf033206440c74005819a00140ef81db02fa00ea002c0cd000a076c0ef80e1007700640374005850e03340ef81db02ae00ec00280190419038e1a080de806f00dc0218f84814318b42de85de812f1724071407b8cca01ea047c0371add011e37881488077025c0bd40178046005a016cbcd02850026566808f03f1000e1288089086200240cf84c9000e006429084d50a3a134c0378153023e000c22489c702ba1fe400d81328007271c0e4846d1686) (ReplayFast.packedGroup 5 0x14ca0a80010c0e41e401e8f910a9e2ce489f40198186005e001840e80232dcc013849d00e1001e0308001002204f403a832f001a005c836906f000e01e416a82cb007a014c7c2891b02260d0c063904a802f0ce4008c00d00221a84019806109ae000c239401180220004053832d1ff100460088001000e010c81587531ff2095480f806903f900460078060800b0014993800d0022015c00b8d8a80230d8c993800d0d8200446a5837119f500461b186c1000a0034008806b002f127402a401186e2001402a800d093a01ba002c00d004600443c78521000a00340128017264e007c0018581005e0dc41b38505003600642394011800a00340128017264e00bc290801f06e20d9c28282bb0035001600880030e4a1c842c084e1000a11ca008d327001a007c01080030a420044282801b0dda35940079401003303540668018804b00343738024802b005401b828c802b000c021803700aa0054041867b20fa0164027833300d100de003804300aa10dc03f8f8520de41f401b867b011e412c039907d000e010c837841110b61f6433d81fd00ba163c35f800f210101ce03f8055000e010c8378f8520fa19ec047904b006e104442d87d91c462e9c1b181fd0602163c3d685b70bfe17f404080a10eaa41ec07384d3108a3fe45bd906b06960d4403940818f5a388c003804306c61404840871111d203743ac84d120f501fe003807d858e010a02ec007008619ec1b18501082207f4180885910b616dc2ff85fd11121f6443f858f0d7e1eb4388813511de23a445c84c71de611d4082849f045a322407a875901ba37ec2cf8eca8023231c02e400b80160042025c00b009501ee005821c80ef002c22f407380163302038c00b16e90086005802080df002c67f406d80162ed2035c00b1a9d015e0058d8c801f01ac0368057001e01aa036c00500d7001c20040658b0204da030c0031995017e09081e6809f0154027867b00bd012602482ca808741fc891931320fe010c03084d506764532021d1412246010c8a6806100921002021d07f0086019485f91490c06069a032d07f00c201947ca81410c724452032c2cb265201640304049800a00c6024803105a90186816907f0672019202bc6a10065013e14680148053002c66b802901ae127466a93270016335c01480d7093a33545f092df0831006628880188057055c058400f82ae01ba004c0010055000e0308009009e000c00380a5001d013e003804f0012000c02b828c80c3013c00184950012018402bc09b00ad013e003852114d21b4c001821500ee013c00180bb00e500260018007001214840fb810d01e20e2c0b9400980d6)) (q (ReplayFast.packedGroup 4 0xdc211401f801a000402184d1098e0b1c837907b00be41da006c2cb0002010c01085eb0092002409a802300a600fc012802709be1384163906f001a007c35b852d0201009e01282d50596008c01e80530092000400c80070ae6119402a804b237a00d44bc84250bae00540264025800200843b08042804700040328581039a000402482d50046025411a81bb26aa175c18a802c8047008c0008049026a00a2011d32700460d8c0008049026a002416580c300860064003807b005e01bc67d822f093a060c08340238002012409a80430032001c19b923d00f600a42c08377026e0012010c00100860b1c840401fa0f60754178400d8822217c46a8e6f0019006e00980548033148c21d80030a460b2c16a80b300721604015401780620b2a005c00100aa0ad400b803d006a48f402380d90015005e000817f219a4354867804100b500462c084da801b4c4c8354007a5be005c2bf8003000e0034008802900321d1410d829500361424067401b879a2cea00cc011001a02b2008c0170a0215fc0018007001a1f0c031829507c606e4029941509b6129c25a80110a122fa41e08cc8802301c459d801116e62da405e8b70802f4b7c00380170002004402a40178032005c0018001001a15fc029805100ce005200cc0190006001c00680011fa6) (q (ReplayFast.packedGroup 3 0x1600c8007001a0b2c16a801d000a02cc37f803d02ea25e40968139017214840084005803200040218049000a066c01f8055058e004a002c2cb05aa00f400c801d0002010c0028645066e48f4142826b00ed001616582d501660064002801d007a022401d800100860b1c0028019000200fc004819b00350026000906f05960b540598019003a010c00386ff023a02240048045066e108c2fa86052146002a002c01f001a00640038001002e003c19b923d051a02140028b5a803f00040218019000e01e4004801f0c0a00847c2818301a601b2010c00100f9007e0048001003e00841998037066d00860008009003e) (ReplayFast.packedGroup 0 0x60004002843a8003001400080150595)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33113 : (runProg 6 (evenMask 217) (s33113,get4 s33113 0) p33113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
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
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [23, 40] [30] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h30 h82 h86 h88 h90 h94 h100 h102 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R Z7045 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R Z4409 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5145,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6118,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z173,Z3691,(R (R Z7214 u82 82) u88 88),Z173⟩,⟨Z1004,Z4714,Z1004,Z1004⟩,⟨Z1993,(R Z5312 u20 20),Z1993,Z1993⟩,⟨Z2875,Z6272,Z2875,Z2875⟩⟩,⟨⟨Z372,Z3884,(R Z7499 u88 88),Z372⟩,⟨Z1259,Z4832,Z1259,Z1259⟩,⟨Z2242,(R Z5586 u90 90),Z2242,Z2242⟩,⟨Z3082,Z6472,Z3082,Z3082⟩⟩,⟨⟨Z579,(R Z4122 u20 20),Z579,Z579⟩,⟨Z1428,Z4988,Z1428,Z1428⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5864,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3234 63),(R Z6714 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,(R Z7086 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z761 15),Z4460,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),Z5191,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R Z6176 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3729,(R (R Z7273 u82 82) u104 104),(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),Z4743,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5461,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2929 49),(R Z6324 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3994 u90 90),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u1 Z415 1)⟩,⟨(R u30 Z1293 30),Z4881,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u106 (R u100 Z2282 100) 106),Z5651,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3110,(R Z6551 u98 98),Z3110,Z3110⟩⟩,⟨⟨Z607,Z4185,Z607,Z607⟩,⟨Z1465,Z5045,Z1465,Z1465⟩,⟨Z2477,Z5968,Z2477,Z2477⟩,⟨(R u127 Z3258 127),Z6896,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7156 u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z793 79),Z4532,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1886,(R (R Z5233 u20 20) u90 90),Z1886,Z1886⟩,⟨Z2753,(R Z6203 u82 82),Z2753,Z2753⟩⟩,⟨⟨Z244,Z3767,(R Z7319 u88 88),Z244⟩,⟨(R u30 (R u22 Z1091 22) 30),Z4767,(R u30 (R u22 Z1091 22) 30),(R u30 (R u22 Z1091 22) 30)⟩,⟨Z2125,(R Z5518 u90 90),Z2125,Z2125⟩,⟨Z2980,(R Z6371 u88 88),Z2980,Z2980⟩⟩,⟨⟨Z470,Z4034,(R Z7559 u88 88),Z470⟩,⟨Z1312,Z4917,Z1312,Z1312⟩,⟨Z2329,Z5740,Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R Z6576 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4242 u20 20),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u30 (R u22 Z1508 22) 30),(R Z5065 u20 20),(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R u49 Z2522 49),(R Z6034 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3292 127),Z6930,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R Z7197 u82 82),(R u65 Z117 65)⟩,⟨(R Z938 u20 20),Z4640,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,(R Z5288 u20 20),Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R Z6227 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3842,Z7422,(R u15 Z318 15)⟩,⟨(R Z1179 u88 88),Z4809,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 (R Z2188 u98 98) 106),(R Z5563 u90 90),(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨(R u63 Z3024 63),(R Z6398 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4070,(R Z7671 u104 104),(R u15 Z518 15)⟩,⟨Z1393,Z4962,Z1393,Z1393⟩,⟨(R u106 Z2375 106),Z5831,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u30 Z3195 30),(R (R Z6644 u104 104) u116 116),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨Z710,Z4362,Z710,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5104 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z6080,Z2541,Z2541⟩,⟨Z3327,Z6980,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3452,(R (R Z7050 u82 82) u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),(R Z4414 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5168,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6131 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3697,(R Z7226 u82 82),(R u100 Z177 100)⟩,⟨(R (R Z1020 u82 82) u116 116),Z4722,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2016,(R Z5423 u90 90),Z2016,Z2016⟩,⟨Z2883,(R Z6284 u116 116),Z2883,Z2883⟩⟩,⟨⟨Z377,Z3930,(R Z7504 u88 88),Z377⟩,⟨Z1274,Z4841,Z1274,Z1274⟩,⟨Z2261,Z5604,Z2261,Z2261⟩,⟨Z3089,Z6488,Z3089,Z3089⟩⟩,⟨⟨Z589,(R Z4134 u90 90),Z589,Z589⟩,⟨Z1438,Z5008,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5870,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6779 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,(R Z7091 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z765 15),Z4468,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1798 100),(R Z5214 u20 20),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2717 49),(R (R Z6180 u82 82) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3742,(R Z7281 u82 82),(R u1 Z211 1)⟩,⟨(R u22 Z1079 22),Z4749,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2095,Z5487,Z2095,Z2095⟩,⟨(R u113 Z2943 113),Z6336,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4000,(R Z7537 u88 88),(R u65 Z434 65)⟩,⟨Z1297,Z4892,Z1297,Z1297⟩,⟨Z2287,Z5701,Z2287,Z2287⟩,⟨(R Z3119 u116 116),(R Z6556 u98 98),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z613,(R (R Z4198 u20 20) u90 90),Z613,Z613⟩,⟨(R Z1494 u94 94),Z5049,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2502 u104 104),Z5980,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3263 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R Z7173 u82 82),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4542,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5243 u20 20),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,(R Z6210 u82 82),Z2781,Z2781⟩⟩,⟨⟨Z275,Z3793,Z7388,Z275⟩,⟨(R u22 Z1095 22),(R Z4773 u20 20),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u106 Z2166 106),(R Z5528 u90 90),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2991 u42 42),(R (R Z6376 u88 88) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),Z4040,(R (R Z7564 u88 88) u116 116),(R Z481 u42 42)⟩,⟨Z1356,(R (R Z4923 u20 20) u90 90),Z1356,Z1356⟩,⟨Z2344,Z5748,Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R Z6592 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4248 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u30 Z1512 30),(R Z5071 u20 20),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u113 Z2527 113),Z6044,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),Z6941,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,(R Z7201 u82 82),(R u65 Z128 65)⟩,⟨Z943,Z4674,Z943,Z943⟩,⟨(R u102 Z1970 102),(R Z5299 u20 20),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2846 127),(R Z6232 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3858,(R Z7469 u104 104),(R u79 Z334 79)⟩,⟨(R u22 Z1185 22),(R Z4813 u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2203,(R Z5573 u90 90),Z2203,Z2203⟩,⟨(R u127 Z3045 127),(R Z6410 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4090,(R Z7685 u116 116),(R u79 Z543 79)⟩,⟨Z1398,(R Z4967 u90 90),Z1398,Z1398⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5835,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3208,Z6667,Z3208,Z3208⟩⟩,⟨⟨Z719,(R Z4370 u90 90),Z719,Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5111 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6092 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3353,(R Z7017 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R Z7068 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z4422,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5179,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),(R Z6144 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3706,(R Z7234 u82 82),(R u100 Z182 100)⟩,⟨(R u22 Z1027 22),Z4730,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2027 u104 104),(R Z5430 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6294 u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z390,Z3980,(R Z7508 u88 88),Z390⟩,⟨(R Z1283 u90 90),Z4851,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 (R u100 Z2270 100) 106),Z5629,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨Z3094,(R Z6538 u98 98),Z3094,Z3094⟩⟩,⟨⟨Z594,Z4142,Z594,Z594⟩,⟨(R Z1442 u90 90),Z5030,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5886 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6801 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,(R Z7100 u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z785 79),Z4498,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1853 100),(R Z5220 u20 20),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2732 113),(R Z6188 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R (R Z7291 u82 82) u116 116),(R u65 Z225 65)⟩,⟨(R u22 Z1083 22),Z4755,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2107 u42 42),Z5503,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2953 113),Z6348,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4006,(R (R Z7547 u88 88) u104 104),(R u65 Z446 65)⟩,⟨(R u30 Z1301 30),Z4900,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2301,Z5705,Z2301,Z2301⟩,⟨(R Z3123 u116 116),(R Z6562 u98 98),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z617,(R Z4210 u20 20),Z617,Z617⟩,⟨Z1499,Z5053,Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z5999,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R Z6908 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R (R Z7188 u82 82) u88 88),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4552,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1900 102),(R Z5255 u20 20),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2791 102),(R Z6215 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3800,(R (R Z7404 u88 88) u104 104),(R u102 Z286 102)⟩,⟨Z1141,(R Z4781 u20 20),Z1141,Z1141⟩,⟨(R u106 Z2174 106),(R Z5536 u90 90),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3002,(R Z6383 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u106 Z489 106),Z4048,Z7577,(R u106 Z489 106)⟩,⟨Z1369,(R Z4931 u20 20),Z1369,Z1369⟩,⟨Z2351,Z5752,Z2351,Z2351⟩,⟨Z3175,Z6607,Z3175,Z3175⟩⟩,⟨⟨(R u30 Z688 30),(R Z4316 u90 90),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1516 30),Z5091,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2531 113),Z6052,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z141,Z3663,(R (R Z7206 u82 82) u88 88),Z141⟩,⟨Z951,Z4684,Z951,Z951⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5303 u20 20),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z2852 127),Z6244,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,(R Z7480 u116 116),(R u79 Z343 79)⟩,⟨Z1192,(R Z4820 u90 90),Z1192,Z1192⟩,⟨Z2217,(R Z5577 u90 90),Z2217,Z2217⟩,⟨(R u127 Z3056 127),Z6432,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4108,(R (R Z7753 u98 98) u104 104),(R u79 Z551 79)⟩,⟨Z1406,(R Z4974 u90 90),Z1406,Z1406⟩,⟨(R u102 Z2383 102),Z5855,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3220,Z6683,Z3220,Z3220⟩⟩,⟨⟨(R Z723 u94 94),(R Z4378 u90 90),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1631,Z5116,Z1631,Z1631⟩,⟨(R u49 Z2549 49),(R Z6104 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,Z7029,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,Z7081,(R u65 Z22 65)⟩,⟨(R u79 Z757 79),Z4446,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1782,Z5184,Z1782,Z1782⟩,⟨(R (R Z2670 u20 20) u36 36),Z6168,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z186 100),Z3724,(R (R Z7255 u82 82) u98 98),(R u100 Z186 100)⟩,⟨Z1069,Z4736,Z1069,Z1069⟩,⟨Z2039,Z5451,Z2039,Z2039⟩,⟨Z2912,(R Z6311 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z3984 u20 20),(R (R Z7522 u88 88) u98 98),(R (R Z404 u88 88) u104 104)⟩,⟨(R u30 Z1289 30),Z4857,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u100 Z2276 100),Z5641,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3100,(R Z6546 u98 98),Z3100,Z3100⟩⟩,⟨⟨Z603,Z4172,Z603,Z603⟩,⟨(R Z1446 u90 90),Z5035,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨Z2454,Z5956,Z2454,Z2454⟩,⟨(R u127 Z3254 127),(R Z6884 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3560,Z7117,(R u1 Z40 1)⟩,⟨(R u79 Z789 79),Z4510,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R Z5224 u20 20) u90 90),(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,⟨(R u113 Z2743 113),(R Z6198 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R Z7308 u88 88),(R u65 Z233 65)⟩,⟨(R u30 (R u22 Z1087 22) 30),Z4763,(R u30 (R u22 Z1087 22) 30),(R u30 (R u22 Z1087 22) 30)⟩,⟨(R u106 Z2113 106),Z5507,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2961,(R (R Z6363 u88 88) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),Z4020,(R (R Z7551 u88 88) u104 104),(R u65 Z452 65)⟩,⟨(R u30 Z1305 30),Z4906,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2314,Z5729,Z2314,Z2314⟩,⟨(R u63 Z3137 63),(R Z6567 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4232 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u30 Z1504 30),(R Z5058 u20 20),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2516 49),(R Z6020 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3272 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R Z7193 u82 82),(R u1 Z103 1)⟩,⟨(R Z888 u20 20),Z4634,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1907 102),(R Z5264 u20 20),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2806,(R (R Z6222 u82 82) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z300,Z3829,(R Z7410 u88 88),Z300⟩,⟨Z1168,Z4800,Z1168,Z1168⟩,⟨(R u106 (R Z2183 u98 98) 106),(R Z5540 u90 90),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R Z3013 u90 90),(R (R Z6391 u88 88) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u106 Z500 106),Z4062,(R Z7647 u98 98),(R u106 Z500 106)⟩,⟨Z1388,(R Z4935 u20 20),Z1388,Z1388⟩,⟨(R (R Z2369 u38 38) u42 42),Z5827,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3185,(R Z6619 u116 116),Z3185,Z3185⟩⟩,⟨⟨Z693,Z4348,Z693,Z693⟩,⟨(R u30 (R u22 Z1520 22) 30),Z5100,(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R u113 Z2535 113),(R Z6064 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z6957 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3686,(R (R Z7210 u82 82) u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨Z964,Z4706,Z964,Z964⟩,⟨Z1980,(R Z5308 u20 20),Z1980,Z1980⟩,⟨Z2866,(R Z6256 u98 98),Z2866,Z2866⟩⟩,⟨⟨Z353,Z3875,(R Z7489 u88 88),Z353⟩,⟨Z1202,(R Z4824 u90 90),Z1202,Z1202⟩,⟨Z2237,(R Z5582 u90 90),Z2237,Z2237⟩,⟨(R u127 Z3063 127),(R Z6454 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z565,Z4117,(R Z7825 u104 104),Z565⟩,⟨(R Z1415 u20 20),(R Z4978 u90 90),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u102 Z2388 102),Z5859,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3227 u94 94),(R Z6703 u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4402 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5135,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z6111,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3399,(R (R Z7039 u82 82) u88 88),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3433,(R (R Z7046 u82 82) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R Z4410 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5147,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6120,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3692,(R Z7215 u82 82),(R u100 Z174 100)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4716,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2001,(R Z5418 u90 90),Z2001,Z2001⟩,⟨Z2878,Z6276,Z2878,Z2878⟩⟩,⟨⟨Z374,Z3885,(R Z7500 u88 88),Z374⟩,⟨Z1260,Z4834,Z1260,Z1260⟩,⟨Z2248,Z5587,Z2248,Z2248⟩,⟨Z3085,Z6474,Z3085,Z3085⟩⟩,⟨⟨Z580,(R Z4124 u20 20),Z580,Z580⟩,⟨Z1429,Z4989,Z1429,Z1429⟩,⟨(R u106 Z2393 106),Z5866,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3235 63),(R Z6749 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R Z7087 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),Z4462,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),Z5192,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),(R (R Z6177 u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3733,(R (R (R Z7275 u82 82) u104 104) u116 116),(R u1 Z201 1)⟩,⟨Z1075,Z4745,Z1075,Z1075⟩,⟨(R (R Z2053 u36 36) u38 38),Z5462,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2930 49),Z6328,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z421 1),(R Z3995 u90 90),(R (R Z7529 u88 88) u98 98),(R u1 Z421 1)⟩,⟨(R u30 Z1294 30),Z4882,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u106 (R u100 Z2283 100) 106),Z5658,(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,⟨Z3113,(R Z6552 u98 98),Z3113,Z3113⟩⟩,⟨⟨Z608,Z4186,Z608,Z608⟩,⟨Z1466,Z5046,Z1466,Z1466⟩,⟨Z2478,Z5972,Z2478,Z2478⟩,⟨(R u127 Z3259 127),(R Z6898 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,(R Z7157 u104 104),(R u1 Z45 1)⟩,⟨(R u79 Z794 79),Z4536,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1891,(R (R Z5234 u20 20) u90 90),Z1891,Z1891⟩,⟨(R u22 Z2757 22),(R Z6204 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z247,Z3771,Z7338,Z247⟩,⟨(R u22 Z1092 22),(R Z4769 u20 20),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2135,(R Z5519 u90 90),Z2135,Z2135⟩,⟨(R Z2986 u42 42),(R (R Z6373 u88 88) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z471,Z4035,(R Z7560 u88 88),Z471⟩,⟨Z1341,Z4919,Z1341,Z1341⟩,⟨Z2339,Z5741,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z6580,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4244 u20 20),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u30 (R u22 Z1509 22) 30),(R Z5067 u20 20),(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R u49 Z2524 49),(R Z6035 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),(R Z6932 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R Z7198 u82 82),(R u65 Z118 65)⟩,⟨(R Z939 u20 20),Z4642,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1958 102),(R Z5289 u20 20),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2837 127),(R Z6228 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3847,Z7429,(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),Z4810,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,(R Z5564 u90 90),Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R Z6399 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4072,(R Z7672 u104 104),(R u15 Z519 15)⟩,⟨Z1394,Z4963,Z1394,Z1394⟩,⟨(R u102 Z2376 102),Z5832,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u30 Z3196 30),Z6656,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨Z712,Z4364,Z712,Z712⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5107 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),Z6083,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R (R Z6994 u98 98) u104 104),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R Z7051 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R Z4416 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5169,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6132 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z179,Z3699,(R (R Z7228 u82 82) u98 98),Z179⟩,⟨(R (R Z1021 u88 88) u116 116),Z4724,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2022,(R Z5427 u90 90),Z2022,Z2022⟩,⟨Z2884,Z6288,Z2884,Z2884⟩⟩,⟨⟨Z378,Z3974,(R (R Z7505 u88 88) u104 104),Z378⟩,⟨Z1277,Z4846,Z1277,Z1277⟩,⟨(R (R Z2263 u36 36) u42 42),Z5605,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3091,Z6492,Z3091,Z3091⟩⟩,⟨⟨Z590,(R Z4136 u90 90),Z590,Z590⟩,⟨Z1439,Z5009,Z1439,Z1439⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5871,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6794 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R (R Z7092 u88 88) u116 116),(R u65 Z32 65)⟩,⟨(R u15 Z766 15),Z4470,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1799 100),(R Z5216 u20 20),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2719 49),(R Z6182 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3745,(R (R Z7284 u82 82) u116 116),(R u1 Z212 1)⟩,⟨(R u22 Z1080 22),Z4750,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2096,Z5495,Z2096,Z2096⟩,⟨(R u113 Z2946 113),(R Z6338 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4002,(R Z7538 u88 88),(R u65 Z437 65)⟩,⟨Z1298,Z4893,Z1298,Z1298⟩,⟨(R u100 Z2288 100),Z5702,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3120,(R (R Z6558 u98 98) u116 116),Z3120,Z3120⟩⟩,⟨⟨Z614,(R (R Z4200 u20 20) u90 90),Z614,Z614⟩,⟨(R Z1495 u94 94),Z5050,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2503,(R Z5991 u98 98),Z2503,Z2503⟩,⟨Z3264,(R Z6904 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3591,(R (R Z7174 u82 82) u88 88),(R (R Z87 u82 82) u98 98)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4544,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5244 u20 20),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2782 102),(R Z6211 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3794,(R Z7399 u88 88),(R u102 Z277 102)⟩,⟨(R u30 (R u22 Z1096 22) 30),(R Z4776 u20 20),(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨(R u106 Z2168 106),(R Z5529 u90 90),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2992,(R Z6377 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z483 u42 42),Z4042,(R (R Z7565 u88 88) u116 116),(R Z483 u42 42)⟩,⟨Z1363,(R Z4924 u20 20),Z1363,Z1363⟩,⟨Z2345,Z5749,Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z6595,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4250 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u30 Z1513 30),(R Z5072 u20 20),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u113 Z2528 113),(R Z6046 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3297 127),Z6944,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,(R (R Z7202 u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z948,Z4676,Z948,Z948⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z5300 u20 20),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u127 Z2847 127),Z6236,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,(R Z7472 u104 104),(R u79 Z335 79)⟩,⟨(R u22 Z1186 22),(R Z4814 u90 90),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2204,(R Z5574 u90 90),Z2204,Z2204⟩,⟨(R u127 Z3049 127),(R Z6412 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4098,(R (R Z7749 u98 98) u104 104),(R u79 Z544 79)⟩,⟨Z1400,(R Z4968 u90 90),Z1400,Z1400⟩,⟨(R u106 Z2380 106),Z5836,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3211,Z6672,Z3211,Z3211⟩⟩,⟨⟨(R Z720 u94 94),(R Z4372 u90 90),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5112 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),Z6098,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3355,(R Z7018 u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,Z7069,(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z4426,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5181,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2645 u116 116),Z6148,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u100 Z183 100),Z3716,(R Z7236 u82 82),(R u100 Z183 100)⟩,⟨Z1063,Z4732,Z1063,Z1063⟩,⟨(R Z2028 u104 104),Z5432,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6296 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z401 u104 104),(R Z3981 u20 20),(R (R Z7509 u88 88) u116 116),(R Z401 u104 104)⟩,⟨(R Z1285 u90 90),Z4853,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2271 106),Z5630,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3095,(R Z6539 u98 98),Z3095,Z3095⟩⟩,⟨⟨Z595,Z4146,Z595,Z595⟩,⟨(R Z1443 u90 90),Z5032,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5890,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6802 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,(R Z7104 u116 116),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4500,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R Z5221 u20 20),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116)⟩,⟨(R u113 Z2733 113),(R (R Z6194 u82 82) u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R Z7292 u82 82),(R u65 Z226 65)⟩,⟨(R u30 (R u22 Z1084 22) 30),Z4756,(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨(R Z2108 u42 42),Z5504,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2955 113),(R Z6350 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4007,(R (R Z7548 u88 88) u104 104),(R u65 Z447 65)⟩,⟨Z1302,Z4901,Z1302,Z1302⟩,⟨Z2302,Z5726,Z2302,Z2302⟩,⟨Z3124,(R Z6563 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z618,(R Z4212 u20 20),Z618,Z618⟩,⟨(R u30 Z1501 30),Z5054,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2511 49),Z6008,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R Z6909 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R Z7189 u82 82),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4626,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1901 102),(R Z5260 u20 20),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2793 102),(R Z6216 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3813,(R Z7406 u88 88),(R u102 Z288 102)⟩,⟨Z1153,(R Z4782 u20 20),Z1153,Z1153⟩,⟨(R u106 Z2175 106),(R Z5537 u90 90),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z3003 106),(R Z6384 u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4052,(R Z7617 u104 104),(R u106 Z492 106)⟩,⟨Z1375,(R Z4932 u20 20),Z1375,Z1375⟩,⟨Z2352,Z5823,Z2352,Z2352⟩,⟨Z3177,Z6611,Z3177,Z3177⟩⟩,⟨⟨Z689,Z4322,Z689,Z689⟩,⟨(R u30 (R u22 Z1517 22) 30),Z5094,(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R u113 Z2532 113),Z6056,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3316,(R Z6954 u88 88),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z146,Z3666,(R (R Z7207 u82 82) u88 88),Z146⟩,⟨Z952,Z4694,Z952,Z952⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R Z5304 u20 20),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨Z2855,Z6246,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3866,Z7481,(R u79 Z344 79)⟩,⟨(R u22 Z1196 22),(R Z4821 u90 90),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2223,(R Z5579 u90 90),Z2223,Z2223⟩,⟨(R u127 Z3057 127),(R Z6440 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4110,(R (R Z7766 u98 98) u116 116),(R u79 Z555 79)⟩,⟨Z1407,(R Z4975 u90 90),Z1407,Z1407⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5856,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3224,Z6684,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z727 15),(R Z4380 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5124,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2550 49),Z6106,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,(R Z7034 u116 116),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R Z7082 u88 88),(R u65 Z23 65)⟩,⟨Z758,Z4454,Z758,Z758⟩,⟨Z1783,Z5187,Z1783,Z1783⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6170 u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z187 100),Z3725,(R (R Z7256 u82 82) u98 98),(R u100 Z187 100)⟩,⟨(R Z1070 u86 86),(R Z4737 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2040,Z5456,Z2040,Z2040⟩,⟨(R u49 Z2920 49),(R Z6312 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3990,(R (R (R Z7524 u88 88) u98 98) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1290,Z4858,Z1290,Z1290⟩,⟨(R u100 Z2277 100),Z5647,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3101,(R Z6547 u98 98),Z3101,Z3101⟩⟩,⟨⟨Z604,Z4176,Z604,Z604⟩,⟨Z1447,Z5042,Z1447,Z1447⟩,⟨Z2465,Z5960,Z2465,Z2465⟩,⟨(R u127 Z3255 127),(R Z6887 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3561,(R Z7133 u98 98),(R u1 Z41 1)⟩,⟨(R u79 Z790 79),Z4512,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R Z5227 u20 20) u90 90),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116)⟩,⟨(R u113 Z2744 113),(R Z6199 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R Z7311 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1088 22),Z4764,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u106 Z2115 106),Z5508,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2965,(R (R Z6364 u88 88) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z455,Z4028,(R Z7555 u88 88),Z455⟩,⟨(R u30 Z1306 30),(R Z4907 u90 90),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2318,Z5730,Z2318,Z2318⟩,⟨(R u63 Z3139 63),(R Z6568 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4236 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u30 (R u22 Z1505 22) 30),(R (R Z5059 u20 20) u90 90),(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨(R u49 Z2517 49),Z6024,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3273 63),(R Z6915 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R Z7194 u82 82),(R u1 Z104 1)⟩,⟨Z917,Z4635,Z917,Z917⟩,⟨Z1911,(R Z5265 u20 20),Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R (R Z6223 u82 82) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3830,Z7415,(R u15 Z308 15)⟩,⟨Z1171,Z4802,Z1171,Z1171⟩,⟨(R u106 (R Z2184 u98 98) 106),(R Z5541 u90 90),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z3018,(R (R Z6392 u88 88) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z503 106),Z4064,(R Z7648 u98 98),(R u106 Z503 106)⟩,⟨Z1389,(R Z4936 u20 20),Z1389,Z1389⟩,⟨(R (R Z2370 u38 38) u42 42),Z5828,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3189,(R Z6620 u116 116),Z3189,Z3189⟩⟩,⟨⟨Z702,Z4354,Z702,Z702⟩,⟨Z1553,Z5101,Z1553,Z1553⟩,⟨(R u113 Z2537 113),Z6067,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R Z6958 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3688,(R (R Z7211 u82 82) u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z966,Z4708,Z966,Z966⟩,⟨Z1983,(R Z5309 u20 20),Z1983,Z1983⟩,⟨Z2871,Z6260,Z2871,Z2871⟩⟩,⟨⟨Z365,Z3880,(R (R Z7491 u88 88) u98 98),Z365⟩,⟨(R Z1207 u20 20),(R Z4825 u90 90),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2238,(R Z5583 u90 90),Z2238,Z2238⟩,⟨Z3068,(R Z6456 u98 98),Z3068,Z3068⟩⟩,⟨⟨Z567,Z4118,(R Z7826 u104 104),Z567⟩,⟨Z1425,Z4980,Z1425,Z1425⟩,⟨(R u102 Z2389 102),Z5860,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3228 u94 94),(R Z6704 u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4404 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1657 u88 88),Z5137,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2594,(R Z6113 u88 88),Z2594,Z2594⟩,⟨Z3417,(R Z7040 u82 82),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R Z7048 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R Z4411 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5166,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2606 49),Z6124,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z175,Z3694,(R (R Z7220 u82 82) u104 104),Z175⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4718,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2002,(R Z5419 u90 90),Z2002,Z2002⟩,⟨Z2880,Z6280,Z2880,Z2880⟩⟩,⟨⟨Z375,Z3886,(R (R Z7502 u88 88) u98 98),Z375⟩,⟨Z1261,Z4835,Z1261,Z1261⟩,⟨Z2249,Z5600,Z2249,Z2249⟩,⟨Z3086,Z6476,Z3086,Z3086⟩⟩,⟨⟨Z581,Z4130,Z581,Z581⟩,⟨Z1430,Z5004,Z1430,Z1430⟩,⟨(R u102 Z2394 102),Z5867,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3241 63),(R (R Z6750 u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,(R (R Z7088 u88 88) u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z4464,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1796 100),(R (R Z5208 u20 20) u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2707 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3735,(R (R Z7276 u82 82) u104 104),(R u1 Z206 1)⟩,⟨(R u22 Z1077 22),Z4747,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z2055 u36 36),Z5463,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2932 49),Z6332,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3996 u90 90),(R (R Z7530 u88 88) u98 98),(R u1 Z423 1)⟩,⟨(R u30 Z1295 30),Z4890,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u100 Z2285 100),Z5660,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3116,(R Z6554 u98 98),Z3116,Z3116⟩⟩,⟨⟨Z611,Z4188,Z611,Z611⟩,⟨Z1473,Z5047,Z1473,Z1473⟩,⟨Z2479,(R Z5975 u88 88),Z2479,Z2479⟩,⟨(R u127 Z3260 127),(R Z6901 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R Z7170 u116 116),(R u65 Z62 65)⟩,⟨Z810,Z4538,Z810,Z810⟩,⟨(R Z1892 u38 38),(R Z5236 u20 20),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u22 Z2768 22),(R (R Z6206 u82 82) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u22 Z261 22),Z3773,(R Z7378 u104 104),(R u22 Z261 22)⟩,⟨(R u30 (R u22 Z1093 22) 30),(R (R Z4770 u20 20) u90 90),(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨(R u106 Z2163 106),(R Z5520 u90 90),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2989 u42 42),(R (R Z6374 u88 88) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z473,Z4036,(R Z7562 u88 88),Z473⟩,⟨Z1343,Z4920,Z1343,Z1343⟩,⟨Z2342,Z5744,Z2342,Z2342⟩,⟨(R u127 Z3154 127),Z6584,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4246 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u30 Z1510 30),(R Z5069 u20 20),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2525 113),(R Z6036 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),Z6934,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R (R Z7199 u82 82) u116 116),(R u65 Z126 65)⟩,⟨(R Z940 u20 20),Z4644,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1959 102),(R Z5291 u20 20),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2840 127),(R Z6230 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3848,(R Z7451 u98 98),(R u79 Z328 79)⟩,⟨Z1181,Z4811,Z1181,Z1181⟩,⟨Z2191,(R Z5565 u90 90),Z2191,Z2191⟩,⟨(R u63 Z3035 63),(R Z6400 u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4074,Z7680,(R u15 Z531 15)⟩,⟨Z1395,Z4965,Z1395,Z1395⟩,⟨Z2377,Z5833,Z2377,Z2377⟩,⟨(R u30 Z3197 30),(R Z6663 u116 116),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z715,Z4366,Z715,Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5109 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),Z6084,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R Z6996 u98 98),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3463,(R Z7052 u82 82),(R u1 Z10 1)⟩,⟨(R u79 Z749 79),(R Z4418 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5171,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z6136,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3701,(R (R Z7231 u82 82) u104 104),(R u100 Z180 100)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4726,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z2024 u104 104),(R Z5428 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6290,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z379,Z3976,(R Z7506 u88 88),Z379⟩,⟨Z1280,Z4847,Z1280,Z1280⟩,⟨(R (R Z2266 u36 36) u42 42),Z5606,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3092,(R Z6535 u98 98),Z3092,Z3092⟩⟩,⟨⟨Z591,Z4138,Z591,Z591⟩,⟨Z1440,Z5010,Z1440,Z1440⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5872,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z6796 u88 88) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R Z7093 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z4472,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1800 100),(R Z5218 u20 20),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2727 113),(R Z6184 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3746,(R Z7285 u82 82),(R u1 Z213 1)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R Z4751 u20 20),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨(R Z2104 u42 42),Z5496,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2947 113),(R Z6340 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4004,(R Z7544 u88 88),(R u65 Z440 65)⟩,⟨(R u30 Z1299 30),Z4898,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2295,Z5703,Z2295,Z2295⟩,⟨(R Z3121 u116 116),(R (R Z6559 u98 98) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z615,(R Z4202 u20 20),Z615,Z615⟩,⟨(R Z1496 u94 94),Z5051,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2504 u104 104),(R Z5992 u98 98),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3265 63),(R Z6905 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R (R Z7181 u82 82) u104 104),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4548,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R Z5245 u20 20),Z1897,Z1897⟩,⟨(R u102 Z2787 102),(R Z6212 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3797,(R (R Z7401 u88 88) u98 98),(R u102 Z282 102)⟩,⟨Z1129,(R Z4778 u20 20),Z1129,Z1129⟩,⟨(R u106 Z2169 106),(R Z5530 u90 90),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z2994 106),(R Z6379 u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z484 u42 42),Z4044,(R Z7566 u88 88),(R Z484 u42 42)⟩,⟨Z1364,(R Z4926 u20 20),Z1364,Z1364⟩,⟨Z2347,Z5750,Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z6596,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,(R Z4252 u20 20),Z671,Z671⟩,⟨(R u30 (R u22 Z1514 22) 30),(R Z5088 u90 90),(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R u113 Z2529 113),(R Z6047 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),(R Z6947 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R (R Z7203 u82 82) u88 88),(R u65 Z130 65)⟩,⟨Z949,Z4678,Z949,Z949⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z5301 u20 20),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u127 Z2849 127),(R Z6240 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,Z7478,(R u79 Z340 79)⟩,⟨Z1190,(R Z4815 u90 90),Z1190,Z1190⟩,⟨Z2212,(R Z5575 u90 90),Z2212,Z2212⟩,⟨(R u127 Z3050 127),Z6416,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4100,(R (R (R Z7751 u98 98) u104 104) u116 116),(R u79 Z545 79)⟩,⟨Z1401,(R Z4971 u90 90),Z1401,Z1401⟩,⟨(R u106 Z2381 106),Z5853,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3214,Z6675,Z3214,Z3214⟩⟩,⟨⟨(R Z721 u94 94),(R Z4374 u90 90),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1606,(R Z5113 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2547 49),Z6100,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,(R Z7020 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z7072 u98 98),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z4428,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5182,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2658,(R Z6160 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z184,Z3719,(R Z7237 u82 82),Z184⟩,⟨Z1064,Z4733,Z1064,Z1064⟩,⟨Z2029,Z5440,Z2029,Z2029⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6298,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z3982 u20 20),(R Z7510 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1286 u90 90),Z4855,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2272 106),Z5639,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3096,(R Z6540 u98 98),Z3096,Z3096⟩⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,⟨(R Z1444 u90 90),Z5033,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5918,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6804 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3555,Z7106,(R u1 Z38 1)⟩,⟨(R u79 Z787 79),Z4502,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R Z5222 u20 20) u90 90),(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨(R u113 Z2738 113),(R (R Z6195 u82 82) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R Z7293 u88 88),(R u65 Z227 65)⟩,⟨(R u30 (R u22 Z1085 22) 30),Z4757,(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨(R u106 Z2110 106),Z5505,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2956 113),(R Z6354 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4008,(R (R (R Z7549 u88 88) u104 104) u116 116),(R u65 Z449 65)⟩,⟨Z1303,Z4902,Z1303,Z1303⟩,⟨Z2305,Z5727,Z2305,Z2305⟩,⟨(R u63 Z3127 63),(R Z6564 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4222 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u30 (R u22 Z1502 22) 30),Z5055,(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R u49 Z2514 49),Z6012,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R Z7190 u82 82),(R u1 Z100 1)⟩,⟨(R u22 Z881 22),Z4628,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u102 Z1905 102),(R Z5262 u20 20),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2796 102),(R Z6218 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3823,(R (R Z7408 u88 88) u116 116),(R u102 Z291 102)⟩,⟨Z1155,(R Z4783 u20 20),Z1155,Z1155⟩,⟨(R u106 Z2178 106),(R Z5538 u90 90),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z3005 106),(R Z6388 u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z496,(R Z4054 u20 20),(R Z7631 u116 116),Z496⟩,⟨Z1376,(R Z4933 u20 20),Z1376,Z1376⟩,⟨Z2358,Z5824,Z2358,Z2358⟩,⟨Z3182,Z6612,Z3182,Z3182⟩⟩,⟨⟨(R u30 Z690 30),Z4326,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 (R u22 Z1518 22) 30),Z5098,(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨(R u113 Z2533 113),(R Z6062 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R Z6955 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z152,Z3680,(R (R (R Z7208 u82 82) u88 88) u104 104),Z152⟩,⟨Z960,Z4696,Z960,Z960⟩,⟨Z1977,(R Z5305 u20 20),Z1977,Z1977⟩,⟨Z2859,Z6248,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3868,Z7485,(R u79 Z346 79)⟩,⟨(R u22 Z1197 22),(R Z4822 u90 90),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2230,(R Z5580 u90 90),Z2230,Z2230⟩,⟨(R u127 Z3061 127),Z6444,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4112,(R (R Z7767 u98 98) u116 116),(R u79 Z556 79)⟩,⟨Z1410,(R Z4976 u90 90),Z1410,Z1410⟩,⟨(R u106 Z2386 106),Z5857,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3225 u94 94),Z6688,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4390 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5127,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2551 49),Z6108,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,Z7036,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7083 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4456,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1785,Z5189,Z1785,Z1785⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6172 u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨Z188,Z3726,(R Z7263 u82 82),Z188⟩,⟨(R Z1071 u86 86),Z4738,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2050,Z5458,Z2050,Z2050⟩,⟨(R u49 Z2921 49),Z6316,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,Z3992,(R (R Z7526 u88 88) u98 98),Z406⟩,⟨Z1291,Z4877,Z1291,Z1291⟩,⟨(R u106 (R u100 Z2279 100) 106),Z5648,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3107,(R Z6548 u98 98),Z3107,Z3107⟩⟩,⟨⟨Z605,Z4180,Z605,Z605⟩,⟨(R u30 Z1452 30),Z5043,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2468,(R Z5962 u82 82),Z2468,Z2468⟩,⟨(R u127 Z3256 127),(R Z6891 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R Z7154 u104 104),(R u1 Z42 1)⟩,⟨(R u79 Z791 79),Z4522,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1871,(R (R Z5231 u20 20) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z6200 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,(R (R Z7313 u88 88) u104 104),(R u65 Z238 65)⟩,⟨(R u22 Z1089 22),Z4765,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u106 Z2116 106),(R Z5509 u90 90),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2976,(R Z6367 u88 88),Z2976,Z2976⟩⟩,⟨⟨Z459,Z4032,(R Z7557 u88 88),Z459⟩,⟨(R u30 Z1307 30),Z4910,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2319,Z5738,Z2319,Z2319⟩,⟨(R u63 Z3140 63),Z6571,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4238 u20 20),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u30 Z1506 30),(R Z5061 u20 20),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u49 Z2518 49),Z6028,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R Z6916 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R (R Z7195 u82 82) u104 104),(R u65 Z115 65)⟩,⟨Z934,Z4636,Z934,Z934⟩,⟨Z1912,(R Z5266 u20 20),Z1912,Z1912⟩,⟨(R u63 Z2815 63),(R (R Z6224 u82 82) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3831,Z7417,(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),Z4805,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z5560 u90 90),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u63 Z3019 63),(R Z6394 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4066 u90 90),Z7655,(R Z506 u90 90)⟩,⟨Z1390,(R Z4952 u90 90),Z1390,Z1390⟩,⟨(R (R Z2373 u38 38) u42 42),Z5829,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3191,(R Z6632 u104 104),Z3191,Z3191⟩⟩,⟨⟨Z706,Z4356,Z706,Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5102 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z6068,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R Z6972 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3689,(R (R (R Z7212 u82 82) u88 88) u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨Z967,Z4710,Z967,Z967⟩,⟨Z1989,(R Z5310 u20 20),Z1989,Z1989⟩,⟨Z2872,Z6264,Z2872,Z2872⟩⟩,⟨⟨Z366,Z3881,(R (R Z7494 u88 88) u104 104),Z366⟩,⟨Z1235,Z4827,Z1235,Z1235⟩,⟨Z2240,(R Z5584 u90 90),Z2240,Z2240⟩,⟨Z3071,Z6460,Z3071,Z3071⟩⟩,⟨⟨Z569,Z4119,(R Z7846 u116 116),Z569⟩,⟨Z1426,Z4983,Z1426,Z1426⟩,⟨Z2390,Z5861,Z2390,Z2390⟩,⟨(R Z3229 u94 94),(R Z6708 u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4406 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1659,Z5140,Z1659,Z1659⟩,⟨(R u49 Z2595 49),(R Z6114 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R Z7041 u82 82),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3437,(R Z7049 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z746 79),(R Z4412 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5167,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6130 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3696,(R (R Z7224 u82 82) u116 116),(R u100 Z176 100)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4720,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2015,(R Z5420 u90 90),Z2015,Z2015⟩,⟨Z2881,(R Z6282 u116 116),Z2881,Z2881⟩⟩,⟨⟨Z376,(R Z3918 u90 90),(R Z7503 u88 88),Z376⟩,⟨Z1273,Z4836,Z1273,Z1273⟩,⟨Z2252,Z5602,Z2252,Z2252⟩,⟨Z3087,(R Z6484 u116 116),Z3087,Z3087⟩⟩,⟨⟨Z588,Z4132,Z588,Z588⟩,⟨Z1437,Z5006,Z1437,Z1437⟩,⟨Z2401,Z5869,Z2401,Z2401⟩,⟨(R u63 Z3242 63),(R Z6762 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,(R Z7090 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z764 15),Z4466,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1797 100),(R Z5211 u20 20),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2712 49),(R (R Z6179 u82 82) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3739,(R (R Z7277 u82 82) u104 104),(R u1 Z207 1)⟩,⟨(R u30 (R u22 Z1078 22) 30),Z4748,(R u30 (R u22 Z1078 22) 30),(R u30 (R u22 Z1078 22) 30)⟩,⟨Z2083,Z5485,Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z6335,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3998,(R (R Z7532 u88 88) u104 104),(R u1 Z426 1)⟩,⟨Z1296,Z4891,Z1296,Z1296⟩,⟨(R u100 Z2286 100),Z5662,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3118 u116 116),(R Z6555 u98 98),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z612,(R Z4194 u20 20),Z612,Z612⟩,⟨Z1491,Z5048,Z1491,Z1491⟩,⟨(R Z2501 u104 104),(R Z5976 u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3261 127),(R Z6902 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,(R Z7171 u116 116),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4540,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5239 u20 20),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z6208 u82 82) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3774,(R Z7381 u104 104),(R Z269 u38 38)⟩,⟨(R u30 (R u22 Z1094 22) 30),(R Z4771 u20 20),(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨(R u106 Z2165 106),(R Z5521 u90 90),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2990 u42 42),(R (R Z6375 u88 88) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z476,Z4038,(R Z7563 u88 88),Z476⟩,⟨Z1355,(R Z4922 u20 20),Z1355,Z1355⟩,⟨Z2343,Z5747,Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z6588,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4247 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u30 (R u22 Z1511 22) 30),(R Z5070 u20 20),(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R u113 Z2526 113),Z6040,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),(R Z6939 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R Z7200 u82 82),(R u65 Z127 65)⟩,⟨(R Z941 u20 20),Z4648,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1960 102),(R Z5298 u20 20),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2841 127),(R Z6231 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3854,Z7467,(R u79 Z331 79)⟩,⟨(R u22 Z1184 22),Z4812,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2193,(R Z5572 u90 90),Z2193,Z2193⟩,⟨(R u63 Z3037 63),Z6404,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4080,Z7681,(R u79 Z539 79)⟩,⟨Z1397,(R Z4966 u90 90),Z1397,Z1397⟩,⟨Z2378,Z5834,Z2378,Z2378⟩,⟨Z3198,(R Z6664 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R Z718 u94 94),Z4368,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5110 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6091 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R Z6999 u98 98),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3464,(R Z7054 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R Z4420 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5178,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2635 113),Z6139,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z181,Z3703,(R Z7233 u82 82),Z181⟩,⟨(R u22 Z1025 22),Z4728,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2025 u104 104),(R Z5429 u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6292,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z380,Z3978,(R Z7507 u88 88),Z380⟩,⟨(R Z1282 u90 90),Z4848,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2269 106),Z5607,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3093,(R Z6536 u98 98),Z3093,Z3093⟩⟩,⟨⟨Z593,Z4140,Z593,Z593⟩,⟨(R Z1441 u90 90),Z5011,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5879,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z35,Z3550,(R Z7094 u88 88),Z35⟩,⟨(R u15 Z768 15),Z4482,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1817,(R Z5219 u20 20),Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R Z6186 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R (R Z7290 u82 82) u116 116),(R u65 Z221 65)⟩,⟨(R u22 Z1082 22),(R Z4754 u90 90),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2105 u42 42),Z5497,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2952 113),Z6346,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4005,(R Z7545 u88 88),(R u65 Z441 65)⟩,⟨(R u30 Z1300 30),Z4899,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2300,Z5704,Z2300,Z2300⟩,⟨(R Z3122 u116 116),(R (R Z6560 u98 98) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z616,(R Z4206 u20 20),Z616,Z616⟩,⟨(R Z1497 u94 94),Z5052,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2505 u104 104),Z5996,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3266 63),(R (R Z6907 u82 82) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R Z7186 u82 82),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4550,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1899 102),(R Z5247 u20 20),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2790,(R Z6214 u82 82),Z2790,Z2790⟩⟩,⟨⟨Z284,Z3799,(R Z7402 u88 88),Z284⟩,⟨Z1130,(R Z4780 u20 20),Z1130,Z1130⟩,⟨(R u106 Z2172 106),(R Z5531 u90 90),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2997 106),(R Z6380 u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z486,Z4046,Z7573,Z486⟩,⟨Z1366,(R Z4929 u20 20),Z1366,Z1366⟩,⟨Z2348,Z5751,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z6600,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z678,(R Z4314 u90 90),Z678,Z678⟩,⟨(R u30 (R u22 Z1515 22) 30),Z5089,(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u113 Z2530 113),(R Z6048 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R (R Z6949 u88 88) u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z139,Z3661,(R (R (R Z7205 u82 82) u88 88) u98 98),Z139⟩,⟨Z950,Z4680,Z950,Z950⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R Z5302 u20 20),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u127 Z2850 127),Z6242,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3863,Z7479,(R u79 Z341 79)⟩,⟨Z1191,(R Z4818 u90 90),Z1191,Z1191⟩,⟨Z2214,(R Z5576 u90 90),Z2214,Z2214⟩,⟨(R u127 Z3051 127),Z6428,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4104,(R (R Z7752 u98 98) u104 104),(R u79 Z550 79)⟩,⟨Z1404,(R Z4973 u90 90),Z1404,Z1404⟩,⟨(R u102 Z2382 102),Z5854,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3217,(R Z6680 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R Z722 u94 94),(R Z4376 u90 90),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1617 30),(R Z5114 u90 90),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R u49 Z2548 49),(R Z6102 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,(R Z7028 u116 116),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,Z7074,(R u65 Z21 65)⟩,⟨(R u79 Z755 79),Z4438,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,Z5183,Z1765,Z1765⟩,⟨(R Z2668 u36 36),Z6163,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z185 100),Z3722,(R (R (R Z7254 u82 82) u98 98) u116 116),(R u100 Z185 100)⟩,⟨Z1065,(R Z4734 u20 20),Z1065,Z1065⟩,⟨Z2038,Z5442,Z2038,Z2038⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6310 u98 98),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z3983 u20 20),(R Z7511 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1287,Z4856,Z1287,Z1287⟩,⟨(R u100 Z2273 100),Z5640,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3097,(R (R Z6544 u98 98) u104 104),Z3097,Z3097⟩⟩,⟨⟨Z602,Z4160,Z602,Z602⟩,⟨Z1445,Z5034,Z1445,Z1445⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5942 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6865 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,Z7113,(R u1 Z39 1)⟩,⟨(R u79 Z788 79),Z4506,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R Z5223 u20 20) u90 90),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,⟨(R u113 Z2739 113),(R (R Z6196 u82 82) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,Z7305,(R u65 Z232 65)⟩,⟨(R u22 Z1086 22),Z4760,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2112 106),Z5506,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2958 113),(R (R Z6362 u88 88) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4018,(R (R Z7550 u88 88) u104 104),(R u65 Z450 65)⟩,⟨Z1304,Z4903,Z1304,Z1304⟩,⟨Z2313,Z5728,Z2313,Z2313⟩,⟨(R u63 Z3128 63),(R Z6566 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4230 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u30 Z1503 30),Z5056,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2515 49),(R Z6019 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),(R Z6912 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R (R Z7192 u82 82) u98 98),(R u1 Z101 1)⟩,⟨(R u22 Z882 22),Z4633,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u102 Z1906 102),(R Z5263 u20 20),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2801 u86 86),(R Z6220 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z294 u86 86),Z3826,(R Z7409 u88 88),(R Z294 u86 86)⟩,⟨Z1167,(R Z4799 u90 90),Z1167,Z1167⟩,⟨(R u106 Z2181 106),(R Z5539 u90 90),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z3008 106),(R (R Z6390 u88 88) u116 116),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4056 u20 20),(R (R Z7645 u98 98) u104 104),(R u106 Z498 106)⟩,⟨Z1381,(R Z4934 u20 20),Z1381,Z1381⟩,⟨Z2364,Z5825,Z2364,Z2364⟩,⟨Z3183,Z6615,Z3183,Z3183⟩⟩,⟨⟨(R u30 Z691 30),Z4328,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1519 30),Z5099,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2534 113),(R Z6063 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R (R Z6956 u88 88) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3684,(R (R Z7209 u82 82) u88 88),(R Z163 u36 36)⟩,⟨Z961,Z4704,Z961,Z961⟩,⟨Z1978,(R Z5307 u20 20),Z1978,Z1978⟩,⟨Z2862,(R Z6254 u98 98),Z2862,Z2862⟩⟩,⟨⟨Z349,Z3874,(R Z7486 u116 116),Z349⟩,⟨(R u22 Z1198 22),(R Z4823 u90 90),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2236,(R Z5581 u90 90),Z2236,Z2236⟩,⟨(R u127 Z3062 127),Z6448,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4116,(R (R Z7824 u104 104) u116 116),(R u79 Z557 79)⟩,⟨Z1413,(R Z4977 u90 90),Z1413,Z1413⟩,⟨(R u106 Z2387 106),Z5858,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3226 u94 94),(R Z6692 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4392 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1655 u94 94),Z5133,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2572 113),Z6110,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R Z7038 u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R (R Z7085 u88 88) u98 98),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4458,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),Z5190,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6174 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨Z194,Z3727,(R Z7270 u82 82),Z194⟩,⟨(R Z1072 u86 86),Z4740,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5460,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2926 49),Z6320,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3993 u90 90),(R (R Z7527 u88 88) u98 98),(R u1 Z414 1)⟩,⟨Z1292,Z4880,Z1292,Z1292⟩,⟨(R u106 Z2281 106),Z5650,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3109,(R Z6550 u98 98),Z3109,Z3109⟩⟩,⟨⟨Z606,Z4184,Z606,Z606⟩,⟨Z1464,Z5044,Z1464,Z1464⟩,⟨Z2475,(R Z5964 u82 82),Z2475,Z2475⟩,⟨(R u127 Z3257 127),(R Z6894 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R (R Z7155 u104 104) u116 116),(R u1 Z43 1)⟩,⟨(R u79 Z792 79),Z4524,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1885,(R (R Z5232 u20 20) u90 90),Z1885,Z1885⟩,⟨Z2750,(R Z6202 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R Z7318 u88 88),(R u65 Z239 65)⟩,⟨(R u30 (R u22 Z1090 22) 30),Z4766,(R u30 (R u22 Z1090 22) 30),(R u30 (R u22 Z1090 22) 30)⟩,⟨Z2122,(R Z5510 u90 90),Z2122,Z2122⟩,⟨Z2978,(R Z6368 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z460,Z4033,(R (R Z7558 u88 88) u116 116),Z460⟩,⟨Z1308,Z4916,Z1308,Z1308⟩,⟨Z2326,Z5739,Z2326,Z2326⟩,⟨(R u127 Z3151 127),Z6572,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4240 u20 20),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u30 Z1507 30),(R Z5062 u20 20),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2520 49),Z6030,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3291 127),Z6927,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R Z7196 u82 82),(R u65 Z116 65)⟩,⟨Z935,Z4638,Z935,Z935⟩,⟨Z1913,(R Z5267 u20 20),Z1913,Z1913⟩,⟨(R u63 Z2826 63),(R Z6226 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3832,Z7419,(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),Z4807,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5562 u90 90),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3023 63),(R Z6395 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z512,(R Z4068 u90 90),(R (R Z7670 u104 104) u116 116),Z512⟩,⟨Z1392,Z4955,Z1392,Z1392⟩,⟨(R (R Z2374 u38 38) u42 42),Z5830,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3194,(R Z6636 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z708,Z4360,Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5103 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z6078,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,Z6977,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3690,(R (R Z7213 u82 82) u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z969,Z4712,Z969,Z969⟩,⟨Z1990,(R Z5311 u20 20),Z1990,Z1990⟩,⟨Z2873,(R Z6268 u104 104),Z2873,Z2873⟩⟩,⟨⟨Z369,Z3883,(R (R Z7498 u88 88) u116 116),Z369⟩,⟨Z1236,Z4830,Z1236,Z1236⟩,⟨Z2241,(R Z5585 u90 90),Z2241,Z2241⟩,⟨Z3073,Z6464,Z3073,Z3073⟩⟩,⟨⟨Z576,Z4120,Z576,Z576⟩,⟨Z1427,Z4987,Z1427,Z1427⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5863,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3233 63),Z6712,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4408 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5144,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6116 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,(R (R Z7043 u82 82) u98 98),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33113 ok33113)

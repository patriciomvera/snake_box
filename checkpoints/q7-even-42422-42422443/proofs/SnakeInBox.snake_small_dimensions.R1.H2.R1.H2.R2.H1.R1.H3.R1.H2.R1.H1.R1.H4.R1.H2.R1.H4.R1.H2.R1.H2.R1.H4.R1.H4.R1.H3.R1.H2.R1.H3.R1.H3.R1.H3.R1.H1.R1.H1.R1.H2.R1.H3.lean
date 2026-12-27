import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 8117513257211776352326) (lf 57349)) (node (lf 1900710) (lf 8322023440) (lf 1900710) (lf 1900710)) (node (lf 5973368901) (lf 963880279742267464) (lf 5973368901) (lf 5973368901)) (node (lf 1657395039200723048) (lf 972854491232010252) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9597722763) (lf 123158389325840) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 8265105198911463276568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 105013292859412) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389615731) (lf 972858891157831700) (lf 8389615731) (lf 8389615731))) (node (node (lf 810731505810817156) (lf 113262785364046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 125907840344261) (lf 1117010363385823278) (lf 125907840344261) (lf 125907840344261)) (node (lf 12987084341976450662432) (lf 1044942878508122180) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3293443) (lf 11141021734) (lf 3293443) (lf 3293443))) (node (node (lf 14832607381) (lf 113262784806990) (lf 14832607381) (lf 14832607381)) (node (lf 120410282221707) (lf 119858848039002) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129454227529) (lf 11140382728) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 120954064437304) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597575) (lf 3375473) (lf 8707908148962381332554) (lf 1597575)) (node (lf 129754989936780) (lf 963853888912736280) (lf 129754989936780) (lf 129754989936780)) (node (lf 7852498965) (lf 112158508449868) (lf 7852498965) (lf 7852498965)) (node (lf 16309182643) (lf 108861046964236) (lf 16309182643) (lf 16309182643))) (node (node (lf 1207006482650996740) (lf 918841536568459288) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 67623924883483) (lf 123157382692910) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626206978123) (lf 1564708) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558077) (lf 129749620293668) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14429642887) (lf 927848737836482614) (lf 14429642887) (lf 14429642887)) (node (lf 98531217785703672605851654) (lf 963870387895713846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 14966931530) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 120957688315946) (lf 3440913) (lf 3440913))) (node (node (lf 1319067) (lf 13087244400) (lf 1319067) (lf 1319067)) (node (lf 59929625468997) (lf 900819988549009462) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449976939) (lf 13153894408) (lf 7449976939) (lf 7449976939)) (node (lf 3195205) (lf 120958896275516) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 15838642284) (lf 4630683653)) (node (lf 102816619585683) (lf 1116991673835913240) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 1564767) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 8707836057283482812428) (lf 7986667575) (lf 7986667575))) (node (node (lf 113259295359110) (lf 107214866432046) (lf 113259295359110) (lf 113259295359110)) (node (lf 173731159187514) (lf 918836583665713198) (lf 173731159187514) (lf 173731159187514)) (node (lf 9224371956933029609626) (lf 14966669354) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 14093533220) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 972865490711134356) (lf 112155286831139) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 40136939708425) (lf 113261777895488) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 15839256684) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 990895278289027128) (lf 3178789) (lf 3178789))) (node (node (lf 4362346521) (lf 12079972368) (lf 4362346521) (lf 4362346521)) (node (lf 1062970472097464516) (lf 9150503897146556252218) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023324234301610) (lf 15838576648) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342667) (lf 7969903274725300846660) (lf 3342667) (lf 3342667)))) (node (node (node (lf 891803995751956615) (lf 3539327) (lf 1062970466124005468) (lf 891803995751956615)) (node (lf 31339772698647) (lf 1116976278525181976) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 860268902083624972) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077785) (lf 107762072190996) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013723795) (lf 13087244334) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705601568) (lf 8322023470) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 14832853197) (lf 111063492804664) (lf 14832853197) (lf 14832853197)) (node (lf 8658067569) (lf 7231889380094826070054) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 1117002666804314147) (lf 14698111123) (lf 14698111123)) (node (lf 127556839325892) (lf 981896881033134156) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449927719) (lf 9395339272) (lf 7449927719) (lf 7449927719)) (node (lf 3309867) (lf 13556596792) (lf 3309867) (lf 3309867))) (node (node (lf 160531180961796) (lf 112162266251280) (lf 160531180961796) (lf 160531180961796)) (node (lf 1071978770998018190) (lf 1117010363385823296) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 76969572335628) (lf 1957999) (lf 1957999)) (node (lf 3539287) (lf 8560262135479863541828) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 90119) (lf 3342691) (lf 1044943972986585158) (lf 90119)) (node (lf 10994736874783047434250) (lf 1117004865827602448) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852499027) (lf 1008916275210747976) (lf 7852499027) (lf 7852499027)) (node (lf 8255348851) (lf 7231970430594467725324) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624270987) (lf 107212584632344) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023577) (lf 9150593950447406153752) (lf 66524816023577) (lf 66524816023577)) (node (lf 136904298930377) (lf 12819005460) (lf 136904298930377) (lf 136904298930377)) (node (lf 8255135803) (lf 93462246801444) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 119859855130714) (lf 3691192343) (lf 3691192343)) (node (lf 1026932878649893058) (lf 1117012562409111598) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1013431976714764448) (lf 909835989198389318) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3383707) (lf 7305793452179133595690) (lf 3383707) (lf 3383707))) (node (node (lf 990895282853200020) (lf 117660831318102) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8634058124478226456770) (lf 136351522422896) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13282196222757368004680) (lf 11408850952) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506491) (lf 7748515319844572790844) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3482023) (lf 127557442535506) (lf 1335443)) (node (lf 11142328850567594852366) (lf 1116976278525034520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308438262711205908) (lf 981902374833176662) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8389599349) (lf 8117477196528920117260) (lf 8389599349) (lf 8389599349))) (node (node (lf 1155205) (lf 963877532842246168) (lf 1155205) (lf 1155205)) (node (lf 103916399648923) (lf 837769590141796398) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961290) (lf 120959097602084) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329235005) (lf 891820483057057828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31337759301641) (lf 1008913531129298998) (lf 31337759301641) (lf 31337759301641)) (node (lf 113812943986823) (lf 1116992775226589238) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925351) (lf 14966997074) (lf 1925351) (lf 1925351)) (node (lf 3391763) (lf 846774590507515954) (lf 3391763) (lf 3391763))) (node (node (lf 1826977) (lf 819738698689216528) (lf 1826977) (lf 1826977)) (node (lf 12249124504285601153092) (lf 9150593966940080570422) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449960491) (lf 1062957271447273480) (lf 7449960491) (lf 7449960491)) (node (lf 3162439) (lf 7969939299124273365052) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 972892976018292818) (lf 13221666949)) (node (lf 8929061901273753084066) (lf 7527091320773662916632) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8191327264458147414166) (lf 105015306240008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 1062926485658894348) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971784716) (lf 109964249595950) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1548475) (lf 1008908577555300398) (lf 1548475) (lf 1548475)) (node (lf 53332555817037) (lf 882810542271004722) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105567) (lf 15838576676) (lf 2105567) (lf 2105567))) (node (node (lf 118757994471572) (lf 113262784528448) (lf 118757994471572) (lf 118757994471572)) (node (lf 57730333745221) (lf 12080513088) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 1564788) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 891820483057057848) (lf 3309861) (lf 3309861))) (node (node (lf 6510092321) (lf 109955994992656) (lf 6510092321) (lf 6510092321)) (node (lf 8707854107422429315212) (lf 981894675969933376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478797) (lf 1044950569250865160) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440975) (lf 115461874925636) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40133315338245) (lf 109964249595939) (lf 40133315338245) (lf 40133315338245)) (node (lf 65424633258023) (lf 8265042148516679974936) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120967257) (lf 105012756152332) (lf 8120967257) (lf 8120967257)) (node (lf 66527500640313) (lf 108861583835156) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161436819) (lf 102266661527610) (lf 14161436819) (lf 14161436819)) (node (lf 581699) (lf 1008916274136809518) (lf 581699) (lf 581699)) (node (lf 778331) (lf 129755190755384) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 7453367402570055188518) (lf 8658034785) (lf 8658034785))) (node (node (lf 10403094669) (lf 109964250021960) (lf 10403094669) (lf 10403094669)) (node (lf 1663051) (lf 112162266644556) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 882786895388639240) (lf 16577798375) (lf 16577798375)) (node (lf 3457327) (lf 111058459639864) (lf 3457327) (lf 3457327))) (node (node (lf 1315106069256880132) (lf 12080513040) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7718232147) (lf 123153624596544) (lf 7718232147) (lf 7718232147)) (node (lf 7584210991) (lf 972854491231846412) (lf 7584210991) (lf 7584210991)) (node (lf 3473755) (lf 8707854102468317904964) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 127556905664586) (lf 1106053)) (node (lf 15771984011) (lf 136347764326416) (lf 15771984011) (lf 15771984011)) (node (lf 7852417045) (lf 109959485194312) (lf 7852417045) (lf 7852417045)) (node (lf 7986896947) (lf 846753703544717324) (lf 7986896947) (lf 7986896947))) (node (node (lf 7453250302387237781643) (lf 878301993096364056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1405189058732695576) (lf 1116976278794076184) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1117015867454570696) (lf 1062954525352886292) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846250171) (lf 11945787428) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 136351522422819) (lf 5838921751) (lf 5838921751)) (node (lf 1026932878448541828) (lf 123153624596526) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843877) (lf 945864786217418822) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 882798993238163498) (lf 3293449) (lf 3293449))) (node (node (lf 270363) (lf 119859854573658) (lf 270363) (lf 270363)) (node (lf 8634058124478159274122) (lf 900819985864589366) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712016103) (lf 108856349229064) (lf 16712016103) (lf 16712016103)) (node (lf 3350935) (lf 882808888842813500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3277173) (lf 127557845188696) (lf 872488965)) (node (lf 11289920815357227327522) (lf 98966247571480) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 48934106488855) (lf 1117010363654537302) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 118756651761676) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 107212585271320) (lf 1171471) (lf 1171471)) (node (lf 7010609527555859234970) (lf 963870381587218478) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439179) (lf 846767995786592294) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 972885277557686308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31338296188937) (lf 107214866481210) (lf 31338296188937) (lf 31338296188937)) (node (lf 8486466157489772093634) (lf 918836590645182522) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925315) (lf 14967046232) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 118759201898546) (lf 3424537) (lf 3424537))) (node (node (lf 1826971) (lf 918817891967762448) (lf 1826971) (lf 1826971)) (node (lf 130305886871749) (lf 918836583665762362) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 972886377069330440) (lf 16846266603) (lf 16846266603)) (node (lf 3408201) (lf 990895279899902012) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 1044950570056351826) (lf 2617319431)) (node (lf 103915996995733) (lf 819738703387082776) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 111063492804616) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 945837291111481364) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 113262784528430) (lf 5570207763) (lf 5570207763)) (node (lf 516155) (lf 109955995140142) (lf 516155) (lf 516155)) (node (lf 68725718605901) (lf 945860937054306354) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023663) (lf 115456506216484) (lf 2023663) (lf 2023663))) (node (node (lf 3959644171) (lf 123158389325888) (lf 3959644171) (lf 3959644171)) (node (lf 12101532535098123534404) (lf 927851486481334344) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638241477) (lf 1044956072647655516) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 972885277557686328) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 123151745138704) (lf 1335331) (lf 1335331)) (node (lf 12322920488879339945998) (lf 109959484866624) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68726792429645) (lf 120954064437256) (lf 68726792429645) (lf 68726792429645)) (node (lf 3375445) (lf 129755526299716) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205143286557491204) (lf 12080930832) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93696104730988573316399126) (lf 7600977376260437671960) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120901657) (lf 909832137485139980) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456473) (lf 120956211920916) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1677893637) (lf 12080144448) (lf 1677893637) (lf 1677893637)) (node (lf 1630403) (lf 963882476215304238) (lf 1630403) (lf 1630403)) (node (lf 1827035) (lf 12819333180) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 882796794214907942) (lf 8657838145) (lf 8657838145))) (node (node (lf 14832607387) (lf 1008918479804039244) (lf 14832607387) (lf 14832607387)) (node (lf 50033081278475) (lf 113261778272334) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911015) (lf 81371645247496) (lf 16040911015) (lf 16040911015)) (node (lf 3195187) (lf 15570108472) (lf 3195187) (lf 3195187))) (node (node (lf 10846928735012479320070) (lf 900819985864507408) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410953375891) (lf 8265060189303468556360) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 91268860657676) (lf 16040911055) (lf 16040911055)) (node (lf 3318163) (lf 111063962566726) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3260781) (lf 8117513259410799607882) (lf 1597573)) (node (lf 1941675) (lf 83567179055128) (lf 1941675) (lf 1941675)) (node (lf 5973254165) (lf 981896877275037772) (lf 5973254165) (lf 5973254165)) (node (lf 16577880275) (lf 7969876222341210996748) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206973497100812292) (lf 900827138058944536) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 67624059232299) (lf 109963242962990) (lf 67624059232299) (lf 67624059232299)) (node (lf 9150593986187843141784) (lf 122608700391460) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 68727732084797) (lf 458788) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14429659287) (lf 878304194132918326) (lf 14429659287) (lf 14429659287)) (node (lf 47833655336967) (lf 837769598329110582) (lf 47833655336967) (lf 47833655336967)) (node (lf 942187) (lf 108864469893190) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 891806192492920874) (lf 3244301) (lf 3244301))) (node (node (lf 221199) (lf 1117015865977405536) (lf 221199) (lf 221199)) (node (lf 42336231399437) (lf 100063074844726) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 7785086984) (lf 15638241481) (lf 15638241481)) (node (lf 3473729) (lf 8707773033276978577468) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 129757136912476) (lf 1409392645)) (node (lf 100617462112403) (lf 963869286505037848) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215052822) (lf 136347764326512) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147447) (lf 9396191244) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 100060054863918) (lf 5301739535) (lf 5301739535)) (node (lf 9224227823600260169882) (lf 1116992771199516718) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 882810541734133802) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 13288128548) (lf 1056879) (lf 1056879))) (node (node (lf 84628054252200188107210760) (lf 963877535123947578) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8486466157489704943750) (lf 1116994974249844794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 15570821224) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 990889782341763122) (lf 3408159) (lf 3408159))) (node (node (lf 1564815) (lf 1008889885857349648) (lf 1564815) (lf 1564815)) (node (lf 130306960629957) (lf 9150485882748046737466) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 14093533192) (lf 16040943787) (lf 16040943787)) (node (lf 3539273) (lf 7748524331441874059332) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 1044953868591235160) (lf 13355835527)) (node (lf 103366241173652) (lf 963853888912883736) (lf 103366241173652) (lf 103366241173652)) (node (lf 5973401625) (lf 127556167467016) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393785) (lf 91269397528596) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10134659219) (lf 13087146030) (lf 10134659219) (lf 10134659219)) (node (lf 1564855) (lf 119852807749678) (lf 1564855) (lf 1564855)) (node (lf 8389369933) (lf 105015977410616) (lf 8389369933) (lf 8389369933)) (node (lf 1958079) (lf 120954064437284) (lf 1958079) (lf 1958079))) (node (node (lf 1269899) (lf 963880284506996808) (lf 1269899) (lf 1269899)) (node (lf 128106595147973) (lf 1117002670831239240) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 666609712007053320) (lf 7449944167) (lf 7449944167)) (node (lf 3162411) (lf 13288128568) (lf 3162411) (lf 3162411))) (node (node (lf 417827) (lf 100067638165520) (lf 417827) (lf 417827)) (node (lf 131405532717199) (lf 1008918473160097856) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314358860) (lf 81373255860236) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3408215) (lf 8560235113882099269700) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2885787659) (lf 10939269136) (lf 2885787659) (lf 2885787659)) (node (lf 855784546461073558) (lf 918817894384107544) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426767385) (lf 14966423564) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905708339416) (lf 7969939277134040809492) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12147925139) (lf 112162266251299) (lf 12147925139) (lf 12147925139)) (node (lf 5167980613) (lf 1117005965339246638) (lf 5167980613) (lf 5167980613)) (node (lf 12987084341976450695256) (lf 13153894463) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3187075) (lf 891803993469665318) (lf 3187075) (lf 3187075))) (node (node (lf 14832377997) (lf 963883583041880142) (lf 14832377997) (lf 14832377997)) (node (lf 120410416455883) (lf 117659824783446) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 115454224138248) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 990907372917112888) (lf 3359031) (lf 3359031))) (node (node (lf 15503646887) (lf 109955995140112) (lf 15503646887) (lf 15503646887)) (node (lf 1089988771729391762) (lf 927851481917931592) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577380161132323242088) (lf 882782497342423052) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3473761) (lf 127556637229126) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 8560235114981610897478) (lf 90117)) (node (lf 1400875) (lf 1117002666804314128) (lf 1400875) (lf 1400875)) (node (lf 7852466259) (lf 8265123239698251857992) (lf 7852466259) (lf 7852466259)) (node (lf 1657395039200706664) (lf 990868890009927692) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10403029131) (lf 13087146000) (lf 10403029131) (lf 10403029131)) (node (lf 35737953558553) (lf 9150548914451132366872) (lf 35737953558553) (lf 35737953558553)) (node (lf 136903762043081) (lf 882810540257738772) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389615707) (lf 990873289667346452) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 117659825102934) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 117656066375726) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474265) (lf 1062972120760156228) (lf 141302345474265) (lf 141302345474265)) (node (lf 3318163) (lf 945847188998209574) (lf 3318163) (lf 3318163))) (node (node (lf 14832607373) (lf 113262784905294) (lf 14832607373) (lf 14832607373)) (node (lf 129206375243915) (lf 123157382824032) (lf 129206375243915) (lf 129206375243915)) (node (lf 66528037642313) (lf 945847186716147720) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309881) (lf 129750157590584) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204363) (lf 3408241) (lf 1062960570519355466) (lf 1204363)) (node (lf 25841409253391) (lf 981868287690653720) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852302357) (lf 1117004866096398412) (lf 7852302357) (lf 7852302357)) (node (lf 68727597867123) (lf 7969885229540465754124) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1155211) (lf 927831143637172248) (lf 1155211) (lf 1155211)) (node (lf 94905178124558541550665754) (lf 12080513070) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398212635) (lf 778276) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889492541) (lf 7785087012) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429905047) (lf 963870386754863158) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821732469624815622) (lf 981884786405228598) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 1062960575552520266) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 129753781469226) (lf 3457297) (lf 3457297))) (node (node (lf 1319063) (lf 136352529088632) (lf 1319063) (lf 1319063)) (node (lf 51132458639373) (lf 9150485880549023481910) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255283307) (lf 945863679390810120) (lf 8255283307) (lf 8255283307)) (node (lf 3227973) (lf 127555966140476) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 8117540285406610391122) (lf 4630814725)) (node (lf 133603213631667) (lf 98966248063000) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 105012755791880) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130803) (lf 972854493111320588) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 4295344163) (lf 9346855575561) (lf 9346855575561)) (node (lf 173731159212093) (lf 927843783054671918) (lf 173731159212093) (lf 173731159212093)) (node (lf 9224371956382669815962) (lf 1062954526829281322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 14496235556) (lf 2105595) (lf 2105595))) (node (node (lf 972865490711134356) (lf 112155286855744) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 57730333745223) (lf 117659824472128) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852630117) (lf 15838576735) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 1044938474622779448) (lf 3195173) (lf 3195173))) (node (node (lf 6509830169) (lf 100059182383120) (lf 6509830169) (lf 6509830169)) (node (lf 990904631520952460) (lf 9150566947541339553850) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941613) (lf 950280) (lf 1941613) (lf 1941613)) (node (lf 3391821) (lf 8117477227315245695044) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13745036271623) (lf 13086515216) (lf 13745036271623) (lf 13745036271623)) (node (lf 65424767508519) (lf 83571205734424) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106505241) (lf 105012755988492) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528306077753) (lf 7748515297854340235284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 100067639058486) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705568800) (lf 918844280247222318) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15101305037) (lf 1564728) (lf 15101305037) (lf 15101305037)) (node (lf 8658067553) (lf 7305676356389798494246) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627467) (lf 1117002666804314179) (lf 12550627467) (lf 12550627467)) (node (lf 1044953874296258756) (lf 1008918478797406284) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986798631) (lf 972854491231649800) (lf 7986798631) (lf 7986798631)) (node (lf 3359023) (lf 972888576092618808) (lf 3359023) (lf 3359023))) (node (node (lf 160535408844834) (lf 117659824472080) (lf 160535408844834) (lf 160535408844834)) (node (lf 8781650092016033906830) (lf 119855089664064) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211051) (lf 882782497342259212) (lf 7584211051) (lf 7584211051)) (node (lf 3293529) (lf 8707836088069808390212) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 155659) (lf 3178857) (lf 115462277578826) (lf 155659)) (node (lf 10994736881380117200906) (lf 1008926169741606928) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241804309) (lf 9150593976835685220424) (lf 6241804309) (lf 6241804309)) (node (lf 7852679251) (lf 7453331359479384997900) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 98966247333912) (lf 11476885643) (lf 11476885643)) (node (lf 1405158271937331224) (lf 1008889887736987672) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 123709622395033) (lf 9932890132) (lf 123709622395033) (lf 123709622395033)) (node (lf 16846315739) (lf 882798990016725028) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 123158390014048) (lf 5838675991) (lf 5838675991)) (node (lf 918844288368394372) (lf 119855089664046) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9445746397716005191840) (lf 13289119814) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178761) (lf 7453367404769078444074) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853200012) (lf 1117010368419266646) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8043708269824413548682) (lf 12080611440) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282196226605860044872) (lf 11945787400) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3244349) (lf 7969876248729490063420) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1597587) (lf 3506545) (lf 129756465823826) (lf 1597587)) (node (lf 11142328850567594819598) (lf 83571205586968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308438262711091220) (lf 9150593984532266614870) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8121131109) (lf 8707773006888699510796) (lf 8121131109) (lf 8121131109))) (node (node (lf 13758472325) (lf 1008913529116033048) (lf 13758472325) (lf 13758472325)) (node (lf 138001394393259) (lf 100059853537326) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357961242) (lf 127556167467044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 909834881834975268) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759285257) (lf 107214598438966) (lf 31337759285257) (lf 31337759285257)) (node (lf 127008023060679) (lf 100067638738998) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 14496235583) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 107764085456946) (lf 3293461) (lf 3293461))) (node (node (lf 1269911) (lf 837753097467133968) (lf 1269911) (lf 1269911)) (node (lf 12249052438445024641036) (lf 1008906380411404342) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8255266859) (lf 107759924707336) (lf 8255266859) (lf 8255266859)) (node (lf 3211591) (lf 945859283626115132) (lf 3211591) (lf 3211591)))) (node (node (node (lf 107762072780933) (lf 3416479) (lf 8560280157574954451026) (lf 107762072780933)) (node (lf 8929043885775664726162) (lf 8043600154838469885976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571222) (lf 12818251784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 81367618846740) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784712) (lf 112155286683683) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1548469) (lf 102262098051118) (lf 1548469) (lf 1548469)) (node (lf 68725987057755) (lf 891817741525762098) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105535) (lf 950308) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 117660831105088) (lf 1269787) (lf 1269787)) (node (lf 48933166948361) (lf 136351522422848) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564517) (lf 950367) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 909834881834975288) (lf 3326245) (lf 3326245))) (node (node (lf 1319065) (lf 112155286683664) (lf 1319065) (lf 1319065)) (node (lf 1062970472097415308) (lf 1008916274136809536) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930661) (lf 115456506216456) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457359) (lf 118760409858116) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40133852209157) (lf 123156241842243) (lf 40133852209157) (lf 40133852209157)) (node (lf 65424633159703) (lf 900803495874592792) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288921) (lf 882810539720867852) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955258445950943320) (lf 111060607123476) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7748434236364146507923) (lf 107214867431482) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 614467) (lf 109958679560238) (lf 614467) (lf 614467)) (node (lf 778327) (lf 12818743352) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 107763280150566) (lf 8658034753) (lf 8658034753))) (node (node (lf 12684845205) (lf 927853686511222860) (lf 12684845205) (lf 12684845205)) (node (lf 50033081294923) (lf 963883582035247182) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 9932275720) (lf 15638257863) (lf 15638257863)) (node (lf 3506479) (lf 14093533240) (lf 3506479) (lf 3506479))) (node (node (lf 1368103) (lf 136351522422800) (lf 1368103) (lf 1368103)) (node (lf 5839151123) (lf 136347495825472) (lf 5839151123) (lf 5839151123)) (node (lf 7449960527) (lf 990868890009763852) (lf 7449960527) (lf 7449960527)) (node (lf 3490139) (lf 990899677946413124) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 129755928952906) (lf 1138821)) (node (lf 1053944578863022218) (lf 98966247424024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241853509) (lf 1117002667073142856) (lf 6241853509) (lf 6241853509)) (node (lf 8255332435) (lf 7453367388276404027404) (lf 8255332435) (lf 8255332435))) (node (node (lf 1155085) (lf 83567178965016) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 100067638165550) (lf 1531963) (lf 1531963)) (node (lf 1008925627905540248) (lf 105015306240036) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16846119099) (lf 103358120001572) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893331) (lf 136351522422851) (lf 10268893331) (lf 10268893331)) (node (lf 1630279) (lf 136347495825454) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 1004418178912763974) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 108863060230186) (lf 3326217) (lf 3326217))) (node (node (lf 270359) (lf 1117012567442522202) (lf 270359) (lf 270359)) (node (lf 1679437) (lf 918834384642506806) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 458760) (lf 15638257865) (lf 15638257865)) (node (lf 3375425) (lf 108864268189756) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3342709) (lf 129756868477016) (lf 1409359877)) (node (lf 11289920813158002606098) (lf 900818891721736216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 65426781003847) (lf 1008926171620704346) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147507) (lf 120955675049996) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140973579) (lf 12080930862) (lf 1140973579) (lf 1140973579)) (node (lf 9224227824150620029098) (lf 981884780365135918) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139091) (lf 12819152934) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 990899676335603748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48932092846089) (lf 900827140340645946) (lf 48932092846089) (lf 48932092846089)) (node (lf 7896134315035445444742) (lf 981886985428484154) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990851) (lf 14765514844) (lf 1990851) (lf 1990851)) (node (lf 3473689) (lf 120958225186866) (lf 3473689) (lf 3473689))) (node (node (lf 1237135) (lf 927825091356721168) (lf 1237135) (lf 1237135)) (node (lf 112713566560397) (lf 981886979388473402) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 108859436351496) (lf 15906726091) (lf 15906726091)) (node (lf 3424585) (lf 1044938475428446268) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 1062964968565866578) (lf 4764803079)) (node (lf 103366241173652) (lf 7527109335172172431384) (lf 103366241173652) (lf 103366241173652)) (node (lf 6510288983) (lf 1564680) (lf 6510288983) (lf 6510288983)) (node (lf 16577650871) (lf 972858889278357524) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 123151745138723) (lf 5570256915) (lf 5570256915)) (node (lf 516151) (lf 112155286831150) (lf 516151) (lf 516151)) (node (lf 6510321741) (lf 1044940128856637490) (lf 6510321741) (lf 6510321741)) (node (lf 2023647) (lf 1062968266563715108) (lf 2023647) (lf 2023647))) (node (node (lf 6107127819) (lf 13087146048) (lf 6107127819) (lf 6107127819)) (node (lf 12101460469257547055112) (lf 963880283500363848) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676933) (lf 1062977068226936936) (lf 15906676933) (lf 15906676933)) (node (lf 3260711) (lf 990899676335603768) (lf 3260711) (lf 3260711))) (node (node (lf 303139) (lf 7516569616) (lf 303139) (lf 303139)) (node (lf 12322920488879339913230) (lf 927853678659469376) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429788193594314408036) (lf 127551134302216) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391829) (lf 13154287684) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205143287027277828) (lf 13087703056) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 100617327796375) (lf 7896125281440327368728) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 9395757068) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185305) (lf 127553281785876) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1243006692703223812) (lf 109963243708488) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1663171) (lf 1008918473160097838) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 891820491177246788) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 108862791794726) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805747853) (lf 112163273179212) (lf 10805747853) (lf 10805747853)) (node (lf 99740291179273090748661770) (lf 1008923976355545174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 3758391304) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 15838576696) (lf 3227955) (lf 3227955))) (node (node (lf 10847144907794593103878) (lf 1116992771199516688) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605092909203) (lf 918844282663174216) (lf 133605092909203) (lf 133605092909203)) (node (lf 131407344877774) (lf 8707610877302113878028) (lf 131407344877774) (lf 131407344877774)) (node (lf 3375457) (lf 115462009143366) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 8707836091368343273546) (lf 1138823)) (node (lf 1548429) (lf 900803493190025240) (lf 1548429) (lf 1548429)) (node (lf 7852466197) (lf 9150593979034708475980) (lf 7852466197) (lf 7852466197)) (node (lf 16577880243) (lf 8117450174931155845132) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797105876965343236) (lf 918817891967852568) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 32439015923739) (lf 112162266251310) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454455960) (lf 108864469516324) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 68727732019293) (lf 115454224302116) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282159251) (lf 107214598045750) (lf 12282159251) (lf 12282159251)) (node (lf 56630687948871) (lf 100067638247478) (lf 56630687948871) (lf 56630687948871)) (node (lf 876611) (lf 122608835002438) (lf 876611) (lf 876611)) (node (lf 3293453) (lf 111062083518506) (lf 3293453) (lf 3293453))) (node (node (lf 516123) (lf 123156242071648) (lf 516123) (lf 516123)) (node (lf 59929625469003) (lf 100063880151094) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712016073) (lf 12616957960) (lf 16712016073) (lf 16712016073)) (node (lf 3506497) (lf 909830486607085628) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 14764900444) (lf 2483134469)) (node (lf 133602945179827) (lf 981883685014552600) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038389123694614) (lf 105013293342740) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986896983) (lf 7969939272735994298380) (lf 7986896983) (lf 7986896983))) (node (node (lf 5301985295) (lf 107214597963822) (lf 5301985295) (lf 5301985295)) (node (lf 1548349) (lf 100063880069166) (lf 1548349) (lf 1548349)) (node (lf 138003407855819) (lf 909832139498405930) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 13556596772) (lf 1007735) (lf 1007735))) (node (node (lf 119307280507029) (lf 1008913531397734458) (lf 119307280507029) (lf 119307280507029)) (node (lf 1646665) (lf 102266661994554) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 15570108511) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 882808885621522488) (lf 3473695) (lf 3473695))) (node (node (lf 8191210140627507527822) (lf 83570400100368) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 121509793800333) (lf 900822188377571386) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250187) (lf 14496235528) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 7969885260326791331908) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 1062968267100749912) (lf 11208417415)) (node (lf 12617949332) (lf 981868287690801176) (lf 12617949332) (lf 12617949332)) (node (lf 53332287348809) (lf 129755190755336) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440295513) (lf 93468420816916) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10403094675) (lf 136352529055790) (lf 10403094675) (lf 10403094675)) (node (lf 70922862567481) (lf 123151745286190) (lf 70922862567481) (lf 70922862567481)) (node (lf 12839492374438441861196) (lf 103360468844600) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9445859000902036996286) (lf 1062977062656868388) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1532059) (lf 981894683016511560) (lf 1532059) (lf 1532059)) (node (lf 128107668906183) (lf 109963243389000) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 76968229961736) (lf 7986815079) (lf 7986815079)) (node (lf 3195179) (lf 945864778902454328) (lf 3195179) (lf 3195179))) (node (node (lf 1368227) (lf 102266661453840) (lf 1368227) (lf 1368227)) (node (lf 1071978770998051014) (lf 112157702848576) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15906726093) (lf 7748299120674179547148) (lf 15906726093) (lf 15906726093)) (node (lf 3424599) (lf 8707809066472044118084) (lf 3424599) (lf 3424599)))) (node (node (node (lf 5033271307) (lf 13086752784) (lf 5033271307) (lf 5033271307)) (node (lf 1107989974220161190) (lf 9150503878454858579992) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103972048137830297584074776) (lf 1004421473555382284) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153058410315186392) (lf 8560235087493820203028) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10268876933) (lf 112162266964044) (lf 10268876933) (lf 10268876933)) (node (lf 6778593349) (lf 981902372551442478) (lf 6778593349) (lf 6778593349)) (node (lf 12986944728738600517664) (lf 13154902084) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3219847) (lf 111061815083046) (lf 3219847) (lf 3219847))) (node (node (lf 14832607393) (lf 981897981551394894) (lf 14832607393) (lf 14832607393)) (node (lf 129206509478091) (lf 1008926175378800730) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642343) (lf 118753161674760) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 115456506216504) (lf 3424567) (lf 3424567))) (node (node (lf 15503515783) (lf 112155286831120) (lf 15503515783) (lf 15503515783)) (node (lf 1089990970752647314) (lf 8265105225299742343240) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13577380161132323242088) (lf 909804095509299212) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490145) (lf 129755660517446) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3228003) (lf 8560262136579375169606) (lf 155653)) (node (lf 32438747488267) (lf 109959484866576) (lf 32438747488267) (lf 32438747488267)) (node (lf 5973368853) (lf 981894677446475848) (lf 5973368853) (lf 5973368853)) (node (lf 1990771) (lf 1062926485121597452) (lf 1990771) (lf 1990771))) (node (node (lf 13624254603) (lf 136352529055760) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023607) (lf 963853891463200792) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441666201) (lf 891817739512496148) (lf 119311441666201) (lf 119311441666201)) (node (lf 8389615675) (lf 882796790993436708) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910035) (lf 117660831875158) (lf 1677910035) (lf 1677910035)) (node (lf 125907571875973) (lf 1008926169741606958) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709890961569) (lf 107764958265412) (lf 123709890961569) (lf 123709890961569)) (node (lf 3350935) (lf 8707836071577133973542) (lf 3350935) (lf 3350935))) (node (node (lf 846764701211852940) (lf 981902379597906006) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 120410416439435) (lf 1117015864970772576) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282196226605860044900) (lf 91267250044936) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359035) (lf 7453367414664683094076) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3441009) (lf 118761349382226) (lf 1335435)) (node (lf 11142112669538808283150) (lf 1008889885857529880) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308438262711205956) (lf 1008919574550937678) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8121131123) (lf 111060070252556) (lf 8121131123) (lf 8121131123))) (node (node (lf 13758472331) (lf 927848735823216664) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558541550600218) (lf 136351522422830) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072694859) (lf 1826852) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 12616957988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7896026202252887867526) (lf 963877534855512118) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 118211393167559) (lf 1008906384169500726) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 14094426194) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 11409457194) (lf 3490065) (lf 3490065))) (node (node (lf 1319055) (lf 83565970915344) (lf 1319055) (lf 1319055)) (node (lf 59928551661581) (lf 900819989354315830) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 972885277557686280) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 129754989428796) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 8560262143176444936274) (lf 10000375941)) (node (lf 133602945163411) (lf 819738699360550936) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211661586583) (lf 12818087944) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 8707854071681992327180) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143082815497) (lf 4496818222) (lf 18143082815497) (lf 18143082815497)) (node (lf 12685107381) (lf 963872580610506798) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 105014769909802) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 14764703780) (lf 2105591) (lf 2105591))) (node (node (lf 118757524684948) (lf 112163272884288) (lf 118757524684948) (lf 118757524684948)) (node (lf 48933166964745) (lf 119858847760448) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 15839518828) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 1062952873400696888) (lf 3227941) (lf 3227941))) (node (node (lf 4362346513) (lf 102258474074128) (lf 4362346513) (lf 4362346513)) (node (lf 1062962225558880396) (lf 102262903799866) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727060930667) (lf 972892974139195400) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490125) (lf 8707773037675025088580) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133852209159) (lf 13087703075) (lf 40133852209159) (lf 40133852209159)) (node (lf 65424767508503) (lf 7527172385566955733016) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526426882073) (lf 860280996711710732) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528305946681) (lf 7969876226739257507860) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013756563) (lf 107214598996022) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 963880277192015918) (lf 1597507) (lf 1597507)) (node (lf 123160135155916) (lf 1826872) (lf 123160135155916) (lf 123160135155916)) (node (lf 8658067521) (lf 11140530214) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111115) (lf 1117002671837872200) (lf 14698111115) (lf 14698111115)) (node (lf 127557845983430) (lf 112162266546252) (lf 127557845983430) (lf 127557845983430)) (node (lf 6912794663) (lf 1062926485121237000) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 990902974870536248) (lf 3408175) (lf 3408175))) (node (node (lf 1315106069256880132) (lf 119858847760400) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1728595) (lf 123152819290176) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 909804095509135372) (lf 7584211047) (lf 7584211047)) (node (lf 3359067) (lf 972885279436898372) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3211625) (lf 118760812511306) (lf 548875)) (node (lf 12550758539) (lf 119855089664016) (lf 12550758539) (lf 12550758539)) (node (lf 7852417093) (lf 1008916276016054344) (lf 7852417093) (lf 7852417093)) (node (lf 7852679219) (lf 103363488743436) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 98966247596056) (lf 13624369291) (lf 13624369291)) (node (lf 1405189058732695606) (lf 1116976278525575192) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 136904298930329) (lf 14966489108) (lf 136904298930329) (lf 136904298930329)) (node (lf 16846315707) (lf 11408850980) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175955) (lf 12080930928) (lf 3691175955) (lf 3691175955)) (node (lf 8412634141899923931268) (lf 123152819290158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564941984) (lf 13288333382) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211529) (lf 107763548586026) (lf 3211529) (lf 3211529))) (node (node (lf 990895282450497676) (lf 117660831416406) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8634004080183119200394) (lf 136351522455672) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196226605860028488) (lf 103358120001544) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277117) (lf 8117450201319434911804) (lf 3277117) (lf 3277117)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 14093811794) (lf 7158066364012550996100)) (node (lf 91277957943849737030778894) (lf 819754098428919832) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 1008923972597448790) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 909804098328018956) (lf 8389566565) (lf 8389566565))) (node (node (lf 13758472325) (lf 107212585173016) (lf 13758472325) (lf 13758472325)) (node (lf 102816351084699) (lf 900819985864507438) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 129755190755364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 13153894436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48929945329673) (lf 1116999922186387510) (lf 48929945329673) (lf 48929945329673)) (node (lf 118210990497927) (lf 102266661503034) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 14497079384) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 108863597101106) (lf 3375385) (lf 3375385))) (node (node (lf 1269903) (lf 83567178874896) (lf 1269903) (lf 1269903)) (node (lf 12249124504285601103884) (lf 1116992771199991862) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7181262891) (lf 13288128520) (lf 7181262891) (lf 7181262891)) (node (lf 3293511) (lf 8560262131081817030716) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 3441021) (lf 8707854110164899299410) (lf 1105927)) (node (lf 8929061900174174208146) (lf 8264961083723387158552) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061472918) (lf 107764957872136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 882786895388770324) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971768328) (lf 112155286855726) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1564735) (lf 1116994970222805038) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 909832140035276850) (lf 6241869901) (lf 6241869901)) (node (lf 2056439) (lf 972892974139195428) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 119859854393408) (lf 3959644179) (lf 3959644179)) (node (lf 57729259970569) (lf 12080611392) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 1826932) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 13153894456) (lf 3162407) (lf 3162407))) (node (node (lf 1843361) (lf 117653515911184) (lf 1843361) (lf 1843361)) (node (lf 1695823) (lf 109958679560256) (lf 1695823) (lf 1695823)) (node (lf 62129722662989) (lf 1044953867785797640) (lf 62129722662989) (lf 62129722662989)) (node (lf 3490127) (lf 120959433146436) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40133852274697) (lf 107212584452112) (lf 40133852274697) (lf 40133852274697)) (node (lf 93696104730989123407855638) (lf 9150485864056349065240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 1004410478438940684) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950812216) (lf 115458653700116) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1220629) (lf 12080119843) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 1117002666804314158) (lf 680003) (lf 680003)) (node (lf 778319) (lf 909832140706365500) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 7748515307749944885286) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832328853) (lf 963882483530252364) (lf 14832328853) (lf 14832328853)) (node (lf 58829174317131) (lf 1008919578309034062) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638257831) (lf 945837291111350280) (lf 15638257831) (lf 15638257831)) (node (lf 3522863) (lf 14496235576) (lf 3522863) (lf 3522863))) (node (node (lf 30239724199943) (lf 12080611344) (lf 30239724199943) (lf 30239724199943)) (node (lf 63227757748243) (lf 8322416704) (lf 63227757748243) (lf 63227757748243)) (node (lf 7449731119) (lf 7231871351402665394188) (lf 7449731119) (lf 7449731119)) (node (lf 3539291) (lf 1044942873474957380) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 13556940874) (lf 1204357)) (node (lf 1548459) (lf 819738698689396760) (lf 1548459) (lf 1548459)) (node (lf 7852499033) (lf 9150548943038434689100) (lf 7852499033) (lf 7852499033)) (node (lf 8255332403) (lf 107761535320076) (lf 8255332403) (lf 8255332403))) (node (node (lf 42332338626571) (lf 83567380529176) (lf 42332338626571) (lf 42332338626571)) (node (lf 33539064487979) (lf 102266661453870) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454570648) (lf 12818251812) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1130536563082215610) (lf 107756703383588) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10268893319) (lf 12080930940) (lf 10268893319) (lf 10268893319)) (node (lf 47834058006599) (lf 8322416686) (lf 47834058006599) (lf 47834058006599)) (node (lf 876647) (lf 990900782491205702) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 7748524317148222898218) (lf 3178765) (lf 3178765))) (node (node (lf 270351) (lf 119859854671962) (lf 270351) (lf 270351)) (node (lf 51132458688581) (lf 981884780365217846) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835899593) (lf 115454224302088) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408193) (lf 111063291478076) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 14496464984) (lf 2483101701)) (node (lf 11289920815357025861650) (lf 918833290231250968) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 103366625961301253300994070) (lf 1117015860944175200) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147495) (lf 127552744914956) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973575) (lf 13087703086) (lf 1140973575) (lf 1140973575)) (node (lf 9224227824150620029082) (lf 1008906378532012078) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439131) (lf 860285396771553322) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792886373586534460) (lf 1044942872669356068) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054144109948558278664) (lf 918841538850160698) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8486430125394151096454) (lf 1008908583192756282) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 14764728412) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 129754318340146) (lf 3490073) (lf 3490073))) (node (node (lf 1564823) (lf 963853888912556048) (lf 1564823) (lf 1564823)) (node (lf 130306960629963) (lf 7527172404258653405242) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726059) (lf 13556596744) (lf 15906726059) (lf 15906726059)) (node (lf 3457353) (lf 7453376426261984362564) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 990910673062690904) (lf 4765048839)) (node (lf 12617949362) (lf 900803493190172696) (lf 12617949362) (lf 12617949362)) (node (lf 5973401673) (lf 778248) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 990873288056274964) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 123151745310766) (lf 5570453523) (lf 5570453523)) (node (lf 516143) (lf 113254932676654) (lf 516143) (lf 516143)) (node (lf 8389402717) (lf 1062954527366152242) (lf 8389402717) (lf 8389402717)) (node (lf 2023615) (lf 118755041148964) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 136352529055808) (lf 6107389979) (lf 6107389979)) (node (lf 12101532535098123517960) (lf 1008916279774150728) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 129757943210180) (lf 127556167565416) (lf 129757943210180) (lf 129757943210180)) (node (lf 3309863) (lf 1062957271447273528) (lf 3309863) (lf 3309863))) (node (node (lf 319523) (lf 136347495284752) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 963882476215304256) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314408012) (lf 666609713080860684) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424597) (lf 7969939303522319876164) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1138699) (lf 107214597963792) (lf 1138699) (lf 1138699)) (node (lf 135801968418983) (lf 8043699234030272217112) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287234073) (lf 12818939916) (lf 53332287234073) (lf 53332287234073)) (node (lf 140754200477928) (lf 129752305074196) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10268876947) (lf 109963242963011) (lf 10268876947) (lf 10268876947)) (node (lf 1728707) (lf 1117004865827602478) (lf 1728707) (lf 1728707)) (node (lf 1827023) (lf 1004411581708681284) (lf 1827023) (lf 1827023)) (node (lf 17249009888) (lf 7748524314949199642662) (lf 17249009888) (lf 17249009888))) (node (node (lf 12684894357) (lf 1117004870861127756) (lf 12684894357) (lf 12684894357)) (node (lf 99740291233316286277107722) (lf 117659824685142) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 107756703219720) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 950328) (lf 3277107) (lf 3277107))) (node (node (lf 10847144912192639614982) (lf 100063880069136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970954113218) (lf 9150503904843137646664) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 62129856946281) (lf 93467883945996) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408225) (lf 118760544075846) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 972888577971781706) (lf 1204359)) (node (lf 1941693) (lf 918817891967942680) (lf 1941693) (lf 1941693)) (node (lf 7852499013) (lf 1008918475039309900) (lf 7852499013) (lf 7852499013)) (node (lf 16846315731) (lf 8707745985290935238668) (lf 16846315731) (lf 16846315731))) (node (node (lf 1207006482650996746) (lf 918823944382414872) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 67623924949035) (lf 113261777895470) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 111063492804644) (lf 1794139) (lf 1794139)) (node (lf 68727732019261) (lf 118753161838628) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429642899) (lf 900827140072210486) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821735768226848834) (lf 900819993112412214) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106994141370981130044981282) (lf 13557555274) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 7748542331546732412970) (lf 3326221) (lf 3326221))) (node (node (lf 188431) (lf 123158389555296) (lf 188431) (lf 188431)) (node (lf 51132458688525) (lf 7527172402059630149686) (lf 51132458688525) (lf 51132458688525)) (node (lf 1117020816129425608) (lf 891820483057057800) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522881) (lf 115461338054716) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 129757942218856) (lf 4630618117)) (node (lf 102816485367955) (lf 1008905282778824728) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441748167) (lf 12818571320) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896951) (lf 8117513225325939146764) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706443) (lf 102258474074147) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311931) (lf 102258876825646) (lf 68723839311931) (lf 68723839311931)) (node (lf 8191345281055680184474) (lf 12819185706) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 972888576092618788) (lf 1007727) (lf 1007727))) (node (node (lf 119307817394325) (lf 107214866874426) (lf 119307817394325) (lf 119307817394325)) (node (lf 48933166964805) (lf 109963242963008) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 15571083368) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 12616958008) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 1116976278524854288) (lf 1318945) (lf 1318945)) (node (lf 130305886822541) (lf 8043699252721969889338) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 14764703752) (lf 16846250155) (lf 16846250155)) (node (lf 3195211) (lf 111063828348996) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355901063) (lf 3473791) (lf 8707908158857985982556) (lf 13355901063)) (node (lf 1499191) (lf 1008889885857677336) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 12818743304) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295481) (lf 9932570644) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013707411) (lf 8321876003) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705601592) (lf 7516717102) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709890977997) (lf 107764957872184) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105473) (lf 127551134302244) (lf 2105473) (lf 2105473))) (node (node (lf 1794203) (lf 1008916280780783688) (lf 1794203) (lf 1794203)) (node (lf 128107668906181) (lf 927853685504589900) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 882782497342062600) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 972886377069330488) (lf 3244331) (lf 3244331))) (node (node (lf 1400995) (lf 12080119824) (lf 1400995) (lf 1400995)) (node (lf 999912930287337614) (lf 1117004865827602496) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15906676941) (lf 8117234002149041668108) (lf 15906676941) (lf 15906676941)) (node (lf 3473751) (lf 945863681672626244) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2885902347) (lf 109964249595920) (lf 2885902347) (lf 2885902347)) (node (lf 1107989974220161174) (lf 918817895189413912) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509769) (lf 1044940126306500620) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754200363224) (lf 945837293393559572) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 12147957909) (lf 112162266251331) (lf 12147957909) (lf 12147957909)) (node (lf 4899512325) (lf 1008923970718318638) (lf 4899512325) (lf 4899512325)) (node (lf 106390194929471084095537184) (lf 13154115652) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3227907) (lf 8707773021182350671910) (lf 3227907) (lf 3227907))) (node (node (lf 12684796045) (lf 1008919577168183374) (lf 12684796045) (lf 12684796045)) (node (lf 113813212455051) (lf 119858847940698) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129454243913) (lf 7784923144) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178809) (lf 118755041148984) (lf 3178809) (lf 3178809))) (node (node (lf 1035927981061849222) (lf 123151745286160) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 963880278936961096) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657386792662171752) (lf 9395699724) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3514795) (lf 13288505414) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 972886378948526150) (lf 286725)) (node (lf 58827831894059) (lf 927853678659469328) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241804357) (lf 981894678251782216) (lf 6241804357) (lf 6241804357)) (node (lf 7986913395) (lf 76973599031308) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476787339) (lf 13087244304) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136281) (lf 1008889886931681304) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762043033) (lf 909832138022010900) (lf 136903762043033) (lf 136903762043033)) (node (lf 8255332443) (lf 11140382756) (lf 8255332443) (lf 8255332443))) (node (node (lf 1677910023) (lf 119858848358490) (lf 1677910023) (lf 1677910023)) (node (lf 125907840311429) (lf 119854284357678) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564942040) (lf 122608700784708) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3482023) (lf 11408965674) (lf 3482023) (lf 3482023))) (node (node (lf 990879889287708812) (lf 1008923977362178134) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 129207314768011) (lf 123157382922336) (lf 129207314768011) (lf 129207314768011)) (node (lf 13282160193960349040712) (lf 882798990016725000) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391803) (lf 107764756545596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3457393) (lf 120960372670546) (lf 1597579)) (node (lf 11142328850567594852390) (lf 83570400280600) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12544200349672228290580) (lf 1117005965608026190) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 8389566579) (lf 7969903243938975268876) (lf 8389566579) (lf 8389566579))) (node (node (lf 13758472331) (lf 963859940656201752) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124557991190806554) (lf 12080611374) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 50033349713947) (lf 115461539381284) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 103361878130724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1253401) (lf 981891933365026870) (lf 1253401) (lf 1253401)) (node (lf 127007486189767) (lf 100067638640694) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876131) (lf 14093639762) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 990885384295252010) (lf 3522833) (lf 3522833))) (node (node (lf 1564833) (lf 98966247243792) (lf 1564833) (lf 1564833)) (node (lf 59929625468941) (lf 9150503894947532996662) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315742763) (lf 990899676335603720) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 12617416764) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 8707836095766389784658) (lf 13221601413)) (node (lf 6863008549520194945170) (lf 7379517368183718068248) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571270) (lf 105014769303560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 990868891620835340) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224988445433233416) (lf 13086752814) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12685107381) (lf 981886979388424238) (lf 12685107381) (lf 12685107381)) (node (lf 6510321755) (lf 846774592856358962) (lf 6510321755) (lf 6510321755)) (node (lf 2105583) (lf 15570108452) (lf 2105583) (lf 2105583))) (node (node (lf 118757994471574) (lf 113260637044800) (lf 118757994471574) (lf 118757994471574)) (node (lf 57729259986953) (lf 123157382692928) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 950335) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 103361878130744) (lf 3260709) (lf 3260709))) (node (node (lf 6509830161) (lf 4295344144) (lf 6509830161) (lf 6509830161)) (node (lf 1062970472097464460) (lf 918844280247222336) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722712141) (lf 990907372917112840) (lf 62129722712141) (lf 62129722712141)) (node (lf 3359055) (lf 909834884653596740) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13745036271621) (lf 10939293760) (lf 13745036271621) (lf 13745036271621)) (node (lf 30239992635415) (lf 7896107267041817853976) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 860285394758287372) (lf 6510288969) (lf 6510288969)) (node (lf 70926621024313) (lf 882786898610257940) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14161240211) (lf 102266662314042) (lf 14161240211) (lf 14161240211)) (node (lf 565315) (lf 981894675969933358) (lf 565315) (lf 565315)) (node (lf 794719) (lf 127556167467064) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 7305793449980110340134) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 109959484866627) (lf 14698373275) (lf 14698373275)) (node (lf 127557845983428) (lf 1117004869854494796) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040927463) (lf 81366276538376) (lf 16040927463) (lf 16040927463)) (node (lf 3440943) (lf 1062960569982206008) (lf 3440943) (lf 3440943))) (node (node (lf 1315106069256880132) (lf 123157382692880) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6107619411) (lf 1117015860944044096) (lf 6107619411) (lf 6107619411)) (node (lf 7584211023) (lf 9395535884) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 8560280149878373056580) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 120959835799626) (lf 77978150488493595035746308)) (node (lf 15772115115) (lf 123153624596496) (lf 15772115115) (lf 15772115115)) (node (lf 5570600981) (lf 1117002666804641864) (lf 5570600981) (lf 5570600981)) (node (lf 7986896979) (lf 8707709956493916209164) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624500363) (lf 107214464548888) (lf 13624500363) (lf 13624500363)) (node (lf 1405189058262908952) (lf 83571206127640) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 136903761928345) (lf 1044940126843371540) (lf 136903761928345) (lf 136903761928345)) (node (lf 16846250203) (lf 846774590507466788) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659603) (lf 13087703152) (lf 5838659603) (lf 5838659603)) (node (lf 1026930679425286276) (lf 1117015860944044078) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564909216) (lf 14966898758) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227913) (lf 8560172049193664806954) (lf 3227913) (lf 3227913))) (node (node (lf 990895282853150860) (lf 1008926176385433690) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8634058123378647646346) (lf 837769590544482358) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835915977) (lf 107756703383560) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326269) (lf 8707746011679214305340) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1089541) (lf 3178869) (lf 120960775323736) (lf 1089541)) (node (lf 1466419) (lf 837768496938434584) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 117656066588758) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936103172250681444) (lf 115458116829196) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1679501) (lf 1116999920173121560) (lf 1679501) (lf 1679501)) (node (lf 138001260109995) (lf 918834384642424878) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825607806998102042) (lf 12818743332) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672658419772) (lf 945863679390810148) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48932092846101) (lf 107214598537270) (lf 48932092846101) (lf 48932092846101)) (node (lf 118211393151111) (lf 900822192135667770) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 14496292952) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 115460666966066) (lf 3408153) (lf 3408153))) (node (node (lf 1564827) (lf 900803493189845008) (lf 1564827) (lf 1564827)) (node (lf 121509793849541) (lf 1116992771468492854) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040960235) (lf 945864778902454280) (lf 16040960235) (lf 16040960235)) (node (lf 3342663) (lf 972880881390387260) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 990907374527807570) (lf 1543577607)) (node (lf 8929061901273685835922) (lf 819738702581776408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 108864469516296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 9932406804) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 112163272884270) (lf 3422724115) (lf 3422724115)) (node (lf 532543) (lf 102262903357486) (lf 532543) (lf 532543)) (node (lf 8389369947) (lf 12819251250) (lf 8389369947) (lf 8389369947)) (node (lf 2056431) (lf 990907372917112868) (lf 2056431) (lf 2056431))) (node (node (lf 6107127827) (lf 123156241842240) (lf 6107127827) (lf 6107127827)) (node (lf 57730333745161) (lf 918844287226576968) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906709733) (lf 115461539659858) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 945863679390810168) (lf 3211559) (lf 3211559))) (node (node (lf 15100813465) (lf 119852807602192) (lf 15100813465) (lf 15100813465)) (node (lf 61028197556295) (lf 1117002666804314176) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 118755041148936) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539279) (lf 127556503011396) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9740205138888510980100) (lf 13086605328) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93696104730989123407757334) (lf 900803496679899160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 891817738975625228) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445145505848) (lf 118757188632596) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1677893651) (lf 12080930880) (lf 1677893651) (lf 1677893651)) (node (lf 1614019) (lf 109959484866606) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 12616982588) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 8707745999584586399782) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832328845) (lf 981896882039767116) (lf 14832328845) (lf 14832328845)) (node (lf 58829979639883) (lf 113261778174030) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 990873288056143880) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 14764703800) (lf 3162419) (lf 3162419))) (node (node (lf 56628540203047) (lf 100059853537296) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605361377491) (lf 136347764326464) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943823) (lf 7453232280287582666764) (lf 16040943823) (lf 16040943823)) (node (lf 3293533) (lf 1062957271984472132) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 7969939306820854759498) (lf 1335429)) (node (lf 1400973) (lf 837753097467314200) (lf 1400973) (lf 1400973)) (node (lf 7852466245) (lf 8265123241897275113548) (lf 7852466245) (lf 7852466245)) (node (lf 7718199347) (lf 7748515293456293724172) (lf 7718199347) (lf 7718199347))) (node (node (lf 42332338626565) (lf 107212584779800) (lf 42332338626565) (lf 42332338626565)) (node (lf 33539064422427) (lf 12080119854) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117012018962432152) (lf 107764957872164) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 68727732084845) (lf 111055640920100) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282175639) (lf 13087703164) (lf 12282175639) (lf 12282175639)) (node (lf 56630687899719) (lf 136347764326446) (lf 56630687899719) (lf 56630687899719)) (node (lf 942183) (lf 1044943978019749958) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 8560181056392919564330) (lf 3195149) (lf 3195149))) (node (node (lf 221207) (lf 123158389456992) (lf 221207) (lf 221207)) (node (lf 59928551710789) (lf 1008906378532094006) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712016101) (lf 118753161838600) (lf 16712016101) (lf 16712016101)) (node (lf 3440961) (lf 8117477222917199183932) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 127558113624156) (lf 4630585349)) (node (lf 102816619602099) (lf 927840489486008344) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 1117015861212676192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 129751768203276) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 100059182383139) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150619963546) (lf 100063074762798) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139083) (lf 105014769418282) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 107759924707364) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107210772) (lf 927848738104918074) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8486466154191170060422) (lf 102266661896250) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 14967079004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 11946328114) (lf 3359007) (lf 3359007))) (node (node (lf 1826967) (lf 981868287690473488) (lf 1826967) (lf 1826967)) (node (lf 130305886871693) (lf 900822187572265018) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 1062960569982205960) (lf 16040943819) (lf 16040943819)) (node (lf 3490121) (lf 108864805060676) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 8707908156658962727000) (lf 11208351879)) (node (lf 12148162708) (lf 918817891968090136) (lf 12148162708) (lf 12148162708)) (node (lf 8120901719) (lf 1826824) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 81371645378580) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 82814444134824463330082835) (lf 123158389325870) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1564859) (lf 117653516058670) (lf 1564859) (lf 1564859)) (node (lf 68725987057741) (lf 105015306780722) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958111) (lf 1062970465587003428) (lf 1958111) (lf 1958111))) (node (node (lf 1269907) (lf 13087244352) (lf 1269907) (lf 1269907)) (node (lf 119310502125765) (lf 109963243290696) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892455) (lf 129755190820972) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 107759924707384) (lf 3326247) (lf 3326247))) (node (node (lf 352291) (lf 8321875984) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 981896874993221696) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788191944845590604) (lf 7231790286609372577804) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3359063) (lf 8117513256112264724548) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1812045835) (lf 107214866432016) (lf 1812045835) (lf 1812045835)) (node (lf 135801968418967) (lf 8265060162915189489688) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526963769369) (lf 9396019212) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754200477912) (lf 9933062164) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 99516071190675) (lf 109964250480712) (lf 99516071190675) (lf 99516071190675)) (node (lf 1613893) (lf 112158508154926) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1004413780731969604) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 7969885243834116915238) (lf 3162371) (lf 3162371))) (node (node (lf 14832378005) (lf 112163273277516) (lf 14832378005) (lf 14832378005)) (node (lf 99740291233317385788735498) (lf 1117010367412633686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 294920) (lf 15503777959) (lf 15503777959)) (node (lf 3326259) (lf 972892974139195448) (lf 3326259) (lf 3326259))) (node (node (lf 12282290311) (lf 900822184887795728) (lf 12282290311) (lf 12282290311)) (node (lf 981902380672499858) (lf 918844283468480584) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926084186217) (lf 97865930522636) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440993) (lf 120959567364166) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 8707854105766852788298) (lf 1335431)) (node (lf 1941645) (lf 927825091356901400) (lf 1941645) (lf 1941645)) (node (lf 6241689621) (lf 1117004865827897420) (lf 6241689621) (lf 6241689621)) (node (lf 16846315699) (lf 882782500563746828) (lf 16846315699) (lf 16846315699))) (node (node (lf 1207006482449645572) (lf 918817891968114712) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 67623924949019) (lf 119858847760430) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398278219) (lf 122609103093796) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558125) (lf 120952453529636) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159239) (lf 918841538581725238) (lf 12282159239) (lf 12282159239)) (node (lf 98530627489893313900199942) (lf 918834391621926966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 13556768842) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 115460130095146) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614215221262) (lf 136352529055856) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551710733) (lf 8265042165009354391606) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 909834881834975240) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 118759872987196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 15570206824) (lf 2483200005)) (node (lf 133603213615283) (lf 98966247964696) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415315) (lf 107764958093380) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986798679) (lf 945832895347048460) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892706439) (lf 102259078152238) (lf 13892706439) (lf 13892706439)) (node (lf 1423205656265465914) (lf 900822184887795758) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 9224371956933029675162) (lf 11409285162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 990902974870536228) (lf 974959) (lf 974959))) (node (node (lf 87971199107220) (lf 107214866972730) (lf 87971199107220) (lf 87971199107220)) (node (lf 57729259987013) (lf 112162266251328) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 15838576703) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 972880879511109688) (lf 3522847) (lf 3522847))) (node (node (lf 2214797329) (lf 83571205406736) (lf 2214797329) (lf 2214797329)) (node (lf 130306960629901) (lf 918836586081779770) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 15570108424) (lf 15772246187) (lf 15772246187)) (node (lf 3293515) (lf 7748542345840383574084) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 1044956067614490716) (lf 13356032135)) (node (lf 31339772796967) (lf 83570400428056) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 14966226952) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621122617) (lf 103364025614356) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14161191059) (lf 8322048046) (lf 14161191059) (lf 14161191059)) (node (lf 96718788228421268288241696) (lf 136347495432238) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15101305051) (lf 108864469516344) (lf 15101305051) (lf 15101305051)) (node (lf 8658067577) (lf 129750157590564) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 109964249923656) (lf 12550627475) (lf 12550627475)) (node (lf 118760746303684) (lf 963882482523619404) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047274535) (lf 909804095508938760) (lf 7047274535) (lf 7047274535)) (node (lf 3260715) (lf 108859436351544) (lf 3260715) (lf 3260715))) (node (node (lf 1466531) (lf 109963242962960) (lf 1466531) (lf 1466531)) (node (lf 1071978770998050958) (lf 112158508154944) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 130307833233612) (lf 666609718449569804) (lf 130307833233612) (lf 130307833233612)) (node (lf 3490135) (lf 8117540277710028996676) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5033517067) (lf 117660831105040) (lf 5033517067) (lf 5033517067)) (node (lf 1107989974220062870) (lf 927825094444171288) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930391) (lf 1062972117002059788) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056315) (lf 8707836061681529323540) (lf 2056315) (lf 2056315))) (node (node (lf 12147925125) (lf 112163273736268) (lf 12147925125) (lf 12147925125)) (node (lf 97926681079912863791333380) (lf 117655261069358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12987084341976450695200) (lf 14966882372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 118758396592166) (lf 3285391) (lf 3285391))) (node (node (lf 14832279693) (lf 1008919579315667022) (lf 14832279693) (lf 14832279693)) (node (lf 129207314784459) (lf 1117012566435889242) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642341) (lf 882796790993436680) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211577) (lf 1062970465587003448) (lf 3211577) (lf 3211577))) (node (node (lf 1908903) (lf 136347495432208) (lf 1908903) (lf 1908903)) (node (lf 6241853523) (lf 9150548940839411433544) (lf 6241853523) (lf 6241853523)) (node (lf 1657395039200723052) (lf 945832893065134092) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3539297) (lf 7969939304621831503942) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p31902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1422283c4ef0a0d1436277850ca0db0bc483650c589e643120c7c1df031d433e16c90cea2c304dc8afc7f70e6320ec39847398e72067a8aec45109162e148adc4d5228d45660b581ba8fbf1ff43ef477b90761dea8abc15b030915d62ba856d0ce920362a9880ca2ab073c2458146a2a7017c1b1506d80be15dc19c4e7989ce1bc427e4e6582c641b2731ce650806106c20b8e629ccb39e4208840d1cc939e673c84231fa90fe617a83f883271ba4275915107ce1f943f3885710961fcc3ec8723032610da8a3c1c9228d45460aa868907ce12aa280c4e70a01453e238846908ae2a028a6c2d9022e09e28a5c4e70dd21c8c3358e678fee20e641d88389c5b0e5c1d28e2c880b399c7f284051fb93a0e7418feb081e413a1fcc62107f145260ac80a303090fe607483f8a28f139c37884fd21d20b828a2c2f30b7e14da865c04721950ad616b82b4a28706840d5813e86230ebc1885141835206dc09f513fa26e072c0d58188a27b037c1fd513b89e613bc24a51398aea15c436d423383b208ca89bc1cb027d44d617a80df07f144ce17a83f8a2631574029858900e2203c388c7f10e2142ee3008763a1761d8a897c0b70455429e2b1861104d214740fa870510110ade16b82b6a00b056c0c54fe18a7e1622722c1d700f2082a714ce291fc20d1c7dd4e29869a0d048024e1d88f22fea70dc46508be118c6054e139c26387470d83971c8938767098e29072a3872715c079073e429a714c39b1c2738ac71483a11c2528b6516912f16360a24594512f85060a1c5a54a2d948228b41428a30a25b1b34361867aa14f0bac2d690a7224944ae1ce83991fd144a60d0912783560502892c1d700fe082a3d2c7f10f4937460d081ab028d1cae3f8872a9b4f371c6e8840d1b4d448e89184210816372a891cdc7082237423aec5290a561a52391c46909f904360e386ed09ce17a416a80b705261fcc3fc885710521cdc3b188550e46209c890822b0192032c2ff86010406157c02880790062169c29d820b0ec21d743f888350e0220143a8800f0a3a07d4086863d033e1b040a5867f056d44862f482d5016e08a288fc6e10d06173c26886b30bfe21244258822a23b139c37684fe9bab028c6ea80570059446e2a19119806a079288bc5430d4e175a88ac5470b4e075c03c81e90412444e3ac8740a22301fc104476f90861dba0a4c1491fa2152482041498a8615147e94145828a068c0a4510f81d20ff2136c2d304d9439e16790e6a21b00dc17f4245805a422c122827ca2173f2c1d28e30a21302141c551078f26441642b8762a20704640a35101a1761f1a87fc5b70be543f6042838ca1f743e47e890f51f7943e687c8399072e38da87cd013074a3892012c5bb071a0e24012868b0a6d43de6d08dc1072e36d287ac39f072e3852879c085071d43c66d08dc1074a3582877d0ef1fa20e8c71b50ef87420e9c70a50ed9c6640e41d28fcca1d7139c0e490e709fe43a63cd87fb8ffa1fea873c1c905c5439634481550545438e27882d70d261b6a870c0490619063e31080e9049506360c681a1031d435628e90d50bad079e2a081e6a1bf159402a8322a1bb079486dc06f0e1b1d0c422870c8cfb074c3a081e68cf319f43628678a1b3205c3a250d78d4a0e9c2eb50d59026210c40041e383a6078a0f4c1d3007607a2869c1cb02851e8e17f85d70f46205e41a88168e071e9438190d18e920792867c653024609f2866c5330a46432e1dd8310a193187c349824ca18f152c0f450c58ca6048c22547bb813e1eec4218714a187011c18650c18cde176639a87fd107d143e277850e8bab19c433986da861f0bcc18745138bb2144c2ea50b58b4a0e6c2eb430f8b7e023c1c6400785de0d741874005800e001486040db81b603640dd474d8b1242d43a6430b85de0c2a6eac16902e6028c0dd80d903b600b40b481731ba9430630682328eaf045c09f43df89ea0f7a382c7050ead42fe3aa87ad8fe21eb285ec6c10c02215485dc857104142e642187ba8f530bbc18846f98df21ea285bc7a9216b210c40550b3877a3b22858c21f1da51d664218758a15f1eac3de50a98b4e42a2856c119037542ae2ae8320901b0ee418847758b121bee37d880c8dff1bfc3ba47ab8df61eaa3b8c2ef061d1d3e3a788450ee142a640985d6a14f0dcc3df8760a14b175c3dd88431025428e3708600a14321143a7509f806a42760188de68f7f1c0c3df509b90861d3284cc74d10861df284bc773212b20d43ae50938abe1622848c7f9211f20a4391508d823a0484016508b823e046c0165089822a044c0164709816e032a170c2cf05c11c1e2f486ed09d202dc0e384ff0fe61fe438487070fca1c8c41384ad01920e7c2ff508788d611a42298a82a10b068c0d5818aa107420c7a983991ec9420e1ce83a31e9542060e5907f822e051a83ec15902ba0e3a83dd07b1ece0e947a5507b873e0e647aa5079874a3e1283bc1db004214b40fe5075834a06b40c55073883a101c7bd4db1867e0d341a48db083cb074c0f2507183b614ac12181fca0df19a40998a7aa0db1b2c361820d056d41ae4b783e712d941a636586c302b60ad224fc2f505e60bbc7c88f9b1f563ec41ca849f12dd419e02b8dd580b606ea6acd0651ab200c401a8dd49ab341946b3803b1ab141960198039007e356a831c1c905bd) (ReplayFast.packedGroup 6 0x43728f2d16f0191478e05b80c8a3c31b8c27f51df85f23ef2856c4f32159477637291db85c21acc8eac8310f29468e07d80f5005945763ed8438948329044f54b778902440a520ca4116ce2e2415d8b8d0dc2173c5a581c5234529064f58a41038a2d2a5acc06d019529065c48b8d0dc20e4c15d8b4b23261e6c3c987990e4a44144138b5914822a942f491bb0e12448441d85ff0c02019c03680790b96157c38bc09f0b121bec38b4b59a3aa138c0e68b89171a1b8415d8b4b232614243cc88270f2644143cd872505922ce434282cf0726244c488915d09022d645bb84eb154a17a48dd8709224220ec2ff880300d201e410385630b9618ec04f871d0e7946760ae919ca3b307248c551d783920aec8c55179a2f217fa8eacb8d170a0aec4f581c7169613548c551d386d20f428e8c0470615473e0368475019a47368488500a397441438f51c9836604fa256c68906d612b28e3d08b04fd471605d83d2a3871a4c26151c18c82044421c51bf822e09f28c3c5e7230d46f605c83d3068e18028ddc0b723730b848c880c8a36f45f42ff51b582aa12b28d9c1a5036605028d8c11704fd452e8a584fea35f154c18451ad839a138c28651ab82ba13028d4c5e707a1469e2bb8336a34b1a0c25651a385c21e543cc8831104e17fc35e84d90d6546863db8850a33f100c21d519d86f213028cdc54722c6466686c85d6a32f0df404851959056180235cc37902ce1a4c2604603864a0f722fec6030d7217f28c9c6ef05c14646392879aa31f1bc4170518d8ff61daa8c5c6f105c2462687484fea30f02e41e85185843a086c1e55183a11e032a8c0c8270c0145fe2f3831507a545f63ce882ca2f7073c245850ea2f345cc28051778e6a1e6a8bac4ff22e71fec4155171a1ae032a8b7c7c70e3d45b62f6822aa2d71a0c255516987323ab28a8c1b3028d452e359913190621fd2897d1652257424406551118f4a1cea886c10b026d43be0ae8b7ea1db003c39d50eb833e201a86ec0c90bfe435e393882ca18f0d6422650ab864a1132853c0b90195418e07486210499043616b810c9bab01146ea48618a9219f2122c2d904891e8e17387a28e0f132438341938c6e064a42fc469229521760ea90a690b70d1c8984859806a4372202ce6308091c8e374872290af150c86b484b859e43aa424d0ef21d92116274915090870e7c895431185e60c4241dc2d5225d20d6173910c905316b488847fd85d242aa3f8c03f218d1fae2a581e483cf074c0f3402585e600920f0c1d303c10b8e16782e284530b54114420b83ae082a104c1d704110dde17583768e13071438444ff89ce13fa18ec2e906390c8e174832284df0b4c13741f583aa07d20f9c1d503e507c60ea81f084570b54115422585aa08921b9c2eb06e509c61698270845b0b54116422785aa089a11ac1d9046908c60ec82308f3f0b3c83142df859e0b7a16ec2cf05b90bfe17382fe863f0ba418f432185d20c82256c4e909590f4627683d0895313a425447298f3e1ca23cec79f0f391db63cf876c8e4f1e7c393419f8ffa067a3e2c7fd0f891f363fe87cc8f6f1ff43f547258ffa1c923c8c7fd0f6d1cd63fe87348f1f1e443c7474b8f221d2a38ec7910e391c4e3c887128eef1e443bb400f8fe2003a3f7c7f10fdd1f8e3f887e28e371fc438d48279052209a3e5c8290f951ed641487b48ed320a43b447d590761f523edc83b0fb51ece41d87b281af212c06b4831909621223f3c84b0fcd1f4e42587d28f87212c3e1478790961e1a401c85710051c0642b87008fcb215c3f247d790ae1f5a3e3c8570f8d1e1642b87848ef3215c3bc481f903e20c23c6c81f0f191e0640f87808f1720d43c54719906a1c623bfc8450efd1cfe421873e8def210c37b46c190ba1b0242ac8610d81202642c86c0900f217c360480590b61b02401c8550d811476402851c9003200c28e473f9002147239ec8090a391cee403851c833f1cf40cf47378e76067a394c73f033d1c0639b819e81af1ca406b400f8e02003a37ec6fd001d1bde37b800ea2cf01243d442a785a20a9a151c2d105450a9616882a4895f13a425744ab89d212aa21bc4eb086d10ee275843a886b13ac21a443989d610e21e9c4ed07a50dd6175837489fb139c27e44f989ce13e227dc4e709f52036177880c9cf3072473c50cb85de432a8a2c1dd228944f617a913ca2cb071c88e50e78de2439a892c5ad224944261799108a21f188488750f385e643ca8b1c54703d143260ef90c8a1cb0b4487250fd85e643f286fc2e921bd433602390cca1c30bbc87050c385de430a003c551000d0f8e27a83e2861b0bbc186430985de0c221c8c2f307210e2e179838a87130bcc1c443dd89ea0f721edc4f507b50f8627a83e084f70b6413d427f85b209fa140c2d905010fd617a83f485730b5c15c42b385ae0aca158c2d7056107f60ed81fc848f077c123424b83be092a1fec2f507f90fde17a83f6866f0bc419b444f89e6113a226c4f30899112e279844a84f30b6413c427d85b209f2127c1df049d09260ef8248849b077c126421383ba084a19cc2f106710cd6178833486630bc4198433385e20cca1c6c2f307190e3e179838e87f70bd41fd444789e6111a224c4f30891142e277850a898713c426144bf89e212fa25ec4f10979130627884c0a0fb0bcc83e450989de)) (q (ReplayFast.packedGroup 6 0x6e665992d905ae0b640dc851f0a72148429185510aa607f4026801b003a084c1278c4925c20cec6388d191aaa335c6578d57198a0ba42ae81d9006a169c0f287410df21cfc1918617085a44cc6a74c7186760b5c16c824f042632ec6658c9319a632d466a82e90aba074c01a85a703ca1d0437c873f0646182c6384cbb9a1634e4174860d03b20cec16b82130aba4b9437c873f1a461ff466183cd0b4a0e3465d52e58e823284971c03503cd348e2ae82e91a454b8665981b905b2147c0fe80110615348e37c873f0ffa16b42d383cd071a348a624cc5d18b6313c62c8c45188e31242d382e90aba074c306873f0e82078a96fd2230b114b762d3873ea5b707fc65951f994f634265d38283050e2f72668c1fd00221ea20dcc1b9196533362a091f903cd31be0ff836498cb13b405d819e98c726a414289ac83734b6416b86d903720b643d483090022004c00a802f0092011c0fe85290a56155c2c9821318c60f841c64c6385ae0b641278c6318ca0bac03d8c8918a6342c19d8ca100a60b5c16c824f03a631bc37c86f7064603440678c71885a44cc6684c6f8e824a0a632cc871a1232ec6288c9d199a0ba40eb807900a6033c96d928298c731f46308c6f18ce31c46218c6318ca0ba40ec80cf00a601fc0f392db801e1d2296cc2d925af15dc02f81fca5ab006c0fe481d903a4b4e3a581e2a5a304cc03852cf8aa2459a966c7490e36027a965c55d06394b2603f85ad06e94b1e03d809ea58b1d1c40f862ea5870b64960caab050e286295fc3bd0f514af61ae92bb8aa20c2295cc2d705b24ade0748621049d4ad62d985dea567086c12d50c38aa20d7486152b1808e1ea2003c049000d2fae40b85d281374a8c04d430d877a0c325cccbeb050e2e62957c5e9044e4ab63b68854a5570b340948131255a0a1c56f92ab13fd4ab616682d9155627bc955c0b722421da439b52a980f2027a953c295254b169c72252a38e321d12950c55307720c2294fc3470aba4a760298322a5370cfc2ae8fe0a53310f489a5297887a0d6c94ac56b066d4a4e06f8100a5232c74519828316794a3e2f485fea4d71194935528d85a21a14401528b834a06b491b5289967a0af459747798ef21e4a8dcc6ef038a46e2943c79d10a94a161f9844ea3fb187c8fe46b38d0a1aca941c03f03c1118631b84610cd54a062f48600a40302ec900527f8232050291ec1c7017248f4280527d806a152c93dc0710e1b1c340f2527982ce1a4c25f52318dc648c293bc6f30ced49d63798506a323464417152738dc6132c27f52718de249ba910c1c7244149be0e38500a4db1904088826ea4d7042c31b8436a4d31d2c39e5267845e096270ec8270d8108e6845802d047209f270dce1b151229a42308a809c37386c70e8c2aa4c311a42338a6ca4bf498423a925ea4cb048c22752638d06452a930d26117fe11dc533526188ba117c536525f88e6116c541525d8c6e19b280fc15703093f0e70988431f860e9480f501b81ce038c0dd4e41a03639041cc8fe2a4b7056c1638184a4b30b5c0ad81baa4af137c286525582b60ada1bfc15d06fe1302909c06d2425494e26a846b228d465e0ac80bd232d48b6088922ca4a30124080524f854a0b84926c7870f2947a68f482fea31f07248c751b58d1246d2925c1cd200949260e291210dde44143c982e2a417200c9055247a1220322907d20f0191491602881f4a48701b409c52418d061aca91fc6cd0c9a194c89a84bea1931b34864827c8237046c13c523d87a248ee3e587f8a47302bc1649004a46f02bc0c2523581ba091a919c123089948c627e91310d61452e371914aa45f0bd417984bca45b190413652298702059426052118bce1c7c39287c7105648428aec37924511f268ae87c8a4571ca43e7516fa2de032a914c6c30d8e13040d683de97871a143418bc2a44f07ac41d522580a2157c87652238df620023dfc3d307a215743df8374a3ff1c743d351e98b121e8637d87a0a3cb11ac73c50ef86260f725c6c04710192e26348820f056d2e1616b91fe96ff44c427e4b678e621e5c1714b4b82ba137c0c54b398cfe0ada594d1e507a12a9610182b6948339d4820842308223f448158047219a0c2c4f5c47d07e924465c68b8916961b9448880af16ce024c4f581c524322a92489c7e70fe924465c68b89169627ac0e28a4123d22e140e6922316ce43bc59c900509be2dfc34184e90b9e2d2c37289eb038a0b3c4898911154a02dc2f492190bfe025c04a882b104220b4392910510061e74384822b0c62158c171805103d6098c59481f504fe1d54081800f029e1c02911c1cd1482138c0c5900502ba2ce45bf82bd099e3e82910c0b90191487e882921da242486e1018220a433173c8f352178fae1fcc280521582ae05640165213821204e2908c3d3068618023dcc7270f71483e8478736a41b07ac13f520b904217fa383c1550d121c1a904c71d1039481e1098220a3d32e244f58aa5169613540e38a41122624448b2918b021a47a2877c6ef1482173c34282bd23b6131426890eea40b192c36d520386d648062f683d0a3ff1a3415a91fd8c361b6a8fdc5ed045147e62c491f78df61d0a8fac60d0e7d47ce3cd87fb0a011efe3df873aa3e300f404f51efa20a44828f6c5bd042547ae34882b6a3d30af459c50efa1de062a8f3c0b70bd2) (ReplayFast.packedGroup 6 0xdce1cf83729973169c0f291131c8932ce1d282fe9907194c9324c6b80f616941cf90a506e51e2e0f282c10f161d12633c03b006a3572630c20d02c60ac2621c1e503ea30fe8508742987712c489e48578dd60b7c420866c83db07b442b821b18d5215e0f68ca110ae06e4021854d0436319c63080cf18d2097c0f2874121361dbc119851703ea014462148e98a9a010c0f241ed99e2069c0d781ed03090b361cb85a50bad07b665088571876320c12988571992033c01f8c3f0372075416b82cd05b2085c65c829511d22a545968b190446099c0f692830e821bdc4ed807d1965337612f828e9877094c61d4ccf801608d261ec1c50de2473a61dcccf03720b5c16c8c3b187a097c58c8b1b057a2caa61ec217196d30ee2a6804303720b5c16682d9052a079454a8b2d16321d0411182670eb230f461d821f13b632440e285a7041601f49074c3d852a0b5c16c8b1903722a54133825f044607b459682e703aa0b3406786f700fa30f465989da90831e744204777846a1ddc39e4ccb8dd619b4420879d05c532ce0e2920e98fb426c0f94c4d8596096a624c52b0a461672620c285051228525c7c5cf21b92ca62c381b890af4ae4333ccfb0c2334942068d488b0f07ac10041e78e96079a14fc5a710ad06e6629829f1a82328466585411966078c3a086f919be1d0c37d87490f4a1c443ac92d91a16157430881d303720d1c0298c4d0b0e1624190806f19f61b9c2f383b1192620a468e4611853e350410c8cbc853f18446248cb325b2342c65e85a7053d184665992d91a1634742d2829f853e333c665855d05d232842a081d303c61d043a4873f0e2218146548c89007e338c629812b068e334a14fcca1199615040dc8cdd18fa0a7c1d983bb03ca1d1440b86111a3a34cc85a86a51a91184663e81b9053e0ef46a0429f99ce33746508ccb0a820b5c16682d903ca1d043a487430df21c4437d8b2905d215746208c5319c60d1c02980710c2216242c38323024e0a2414386550c6e199c96192ab171e0a7c9574b29965232ca673cd410372086465e8cdd1942332c2a0839303ca1d2438d92a918e931f667d8cdd1942332c2a081e51942332c2a081b9072632cc96c87490f4a31f417f4cdf9942010c67d8ca1007606e41de8c7499bb328401a8c52989b328401a81b907263132665d2db1a71313662682fe9977151c88c4caf8aba161a655c09f241242d264bc0110ee132163b08c598e364aa2626d2db19664b641a683411a2d312e099927c90c30d0468541b9996607fc0dc473b97220a1c5e747038a5e084a18ec7ad0e7506e60dc831d0e06150429f8c968e0734042a68caa863b34e465981b9063a31643818861008607943a186fb1896108c20e840d1899313e3e587dc989b4b64626855d190a345468892b903020952626c34d1fc2198c6714c4b863a4b646278c4b198521860dc8861189a0792430c7430df632cc96c81b919e615744308cbb0b11323e12d8ca904a91c0e65981b925b2323c65981b9063a1c0c64ed2d310211c0e38181b91a09313601a8c4c8e0732cc96c8d19196606e418e804303ca1d0437c855d1986161c64e80ed081e10643738cb303721c0c2e181b5034e0b6462281fd009a0c84191813f0bce18dc2ff882510421f6c882843724d60674088822b1429311628f8c44993b32cc0dc8703063a330c2ae804303ca1d2438887410df2170c64e8c5299530b5c16c8ca781ba093a64ec6e700a6334c03783210646049c22c81bf0bce324c64d82892585326e085925d192b176409b4c93a51e1d8c41d4c458a52177a18ecc9719560c7496c8c9b192a32bc331929a863b0c74654841d195d203e2d990fc863b32ac40787a518ba32044058caf25b2326c19f855d0df20b9c2068ca72572324c0ec860d0e7e0c7441a8c44863b4b6464d82d9199607f42959135227a10b4258831d06da3272665c59f009a006c19083cd06da0e3464e4c5d884632ba62ccc59195632bc66a89110cc6325262cd2d90d961b5462c8d171a3219d496c89110cc6337a62ccccb18ba335466e804303ca1d243888ce706823162673c12719a6316266ec2d9145a339a66ac6cb0daa19d2661c04319860792669c05300e1317619f80430d960b6436a86751222312c02981e50e921c440388127145a338a625cc5d0cc6312a665c6cb0daa34046828cdd0cea198c4884cc5807e04ac93d4cad807a0bfc8ff92a88ffb004400e81008e071ff496c870319e6340464b855d189a0d1c01a81e50e861bec2c488618cc63372381c7fd16521c0c4308cad008633a40f2866319871d0c37d929a90c31c0c4308ca08e074b6438148618086074c19f855d05ce079443087490e861e9437d82ff2536161c31285c70e7d1ff696c8d391a0a346462e8caf1aae00dc3fe81e4991f323c6798cbb868e3132647d2d918fb0cfc1a68c4e8e07345c6558d53008631641a08c8f18fa0e943818834991f4b6468b834100a6010c0f28ce70e921c443d28071106a04ac1d08c8f02fe3542638c70305fd2ca696c8d0a8ffb00dc1a387490f4a20d41d283970aba0d1c02987410e921d0c37c87110df61ff4038806f0b0e06fc05c85f51651312616b86158b7e023c10946118aba014c0ec85a703ca1d043a487430df21cfc38886fb0ffa0c8c30b86150c2201c42c385890bce49ac37387df100d))) (q (q (ReplayFast.packedGroup 6 0xe5c6fd535f8d561a9c7c0535d8d2e200a9adc16702be0fea2ecc1390bb219b29acc12304fd4d5e23f867a98fb31f43a047918f2220aa9aac035007635929a9cdc1207a0d1c7fd4f1786823c5a78fc40d1e3d4d4623a926e98e3010c6384beb97d61d129a7cfd106823fea0f9c56503e54d360d1844ca697068c2874f139e9a364c1a08f589b133c3478983411b114d261a28ff89a331f9c3ca4003807634640015347979a2e841418a6aa68b0eec18553439d863ab41a58d76950f2a1c546846b18694cde530846b17cd0ae60b382b8a18318e486091bc9b9b35dc99b8eac950f11c42348a869b6337346d88da4a68301742218336a4c311ac930533f8dd2070c23b8500a67b1d543d690dea6770e7c1e8533980be0cd299bc3411d714cd623290dea66700cc6ba5331a2c21402997c3150871028606e824a813b1c643a840038142000c04e502382b60ad2705c8391049382670583971c11383e1cc8e0e9c933fbc81183991c914cb630680cf04694c5641b866ca4c7055c0754dd583b6375267bc2ed19ed326e2328c9aa39f06fc8e742458a6609123d1c5450f450cb6325832c9227131c48947238dbe1c8a909c4cb24c5324e2f48c92998714fc66151bd837e484a8ddc1c52375064e22e8192a2bb159c98a514fa37a4572843d14f210d4c260e39308a42f117490b42cd8a8a0b32632c2d518c9480e05d9202895b055425651e3838a478a8c5c1c723154c4608f931098cf010c63352858c964a1292bc1cd24ad0dfe270837e969707345a54b77839e2dda8cec4e1233920a60eb88288fe3074c3f8479f8de21e7a995c55d0abe3bca64fc53f193d4ca6258838e865b14d4299908d005a0cb422651e5898e4792993c37d017a0f72919c65324654c962b385690db54c8e0e993218dee1d040f0472388d21c8a98fc63904d94c760ae84bea637073428443ef8d160fba98cc05d06654c5e0d581a3030d0fbe0ae83ef09c212fa98ac5af0a9e14da989c05903754c460fb827ea61f119c23589aea61b4c2c606846f15154c2e233846b14dd4bfe97f930b237a0d1c7e7530ba2ba368297fd2ff22ba367297fd1bd1f6d0cfe19f8eb8a37b0d341a08ff8a2bb36fc19f8dac9153070409b48a7914e22a429b4f9788ba4bfa7c2cf8507420e5c7cb4f859f1a0e6c7c25087a10e2a248438459185517be2f380b90f361e6439287cd104e46f406544dd8bde14da0d0c4dd06f2457428681a1034a130436783dea61302dc923916490971bc442553078172179c1e9530589924592981c5e723b5244e2298845122613ea980c28505062a2297fc6e924b94bce3068232a42f1ba40e1921724d54b963eb8836a227074c3f8911310514b763d68748992f325c19952db89e613d41ab83309a271034689470ba1361c2a887c03500a249ea7f0cfe1221e28f27f0c45d08ee28e2186c553008e0c3269ec0470ee134a60eb853b25b933de06a86170eed32366468ca48f431e847f04c8d9a5232346a24cc180a22162646ccc1191a34f467b83a7074a34dc96d8cfe99ef00ec67b8d5398b21d22660cc8d25ca330267bc03b19ed34a62788c8d09ea16cc1c880751aae00ec69e85411a3232661c9803b013d32366468d451932348403d839f259a329469e8d45193233de29d81e4993f0d3441a4c9980763292646cd29191a4bac69e8cf71aa6327c29f8c989aa700f464c4c9f9a52323467b92f30f4e1c746a98393013e01ec64f52f389de13c4979839309c94bce67b92eb1a7a4c0464c4cf7a5d634f427784f10a8200ec272839325fe1e9c9808cf700f6027c95192f2a6030bfc1a68c56a5ff00ec0f352fd83921bc417190e91cf147fe8ff82fe9a53323486e8d291a6e10246a6522ba4560f4297dc0b9038e47368e680caa5f3037412652f7a2e617fa97ac4d517014bce2a081e8a5e319ac41c8804a5df01542b28320a57f011c2a992be8f771eec1ba52ed89de13c41dd84e4a5d70ee4974c55322cd4b9e00a83f6a5cb13c427a92e1811e16fc1c852db875e4b6627884f507160e2400985210f514b4e06e8100a58709f413f823b255f07e429b51fb817647ea955d1a709fd4a0e38c870ea4cb1bbc2f381c52303460417151db8dda45948d3d1730c011bf638c86fca30346043cc470da3aa1ac2039c70d00e5443e2328b72a1bb13cc27890d181be0fda852c2f5221d355e27884f51aab16cc1c44d5389de13c42724d518dc61ad26a7c69302ce0ada69cc6e50d06476a692c05f234d1c8e27384d50c521c8c733866c83e701540f94d238ad60cd268cc71b21a112e602484b91ad5345e2d9838c897310446e143078b7e0e3a182c047009200bc00980110aa60c1c1828551097210446e18011002600bc25c84111d960044009802f097200bc29c81e50e921cac2088d1701a203ca68bc12b1ee9345609580f2897312e47394cf385da034c03b86f6897335ac29c8dd919e639d473b85210a72147c72784b91cd534460ae84e49a171394682c15d098512e61c7838d03ca1d0437c83cd19ce1024201860b097239a2680c49b0c8e124a25cc1e509e21d1c40f833707ae32247388e6f0972110c0dd850502f6072c72f849b0d4e19543174cf39cea393c1cf8cf180f64b340f2437380f616941b94ce78aba0d1c029832099c7198c74c4cdf8abe4912382c7050e7933262ae83470b11) (ReplayFast.packedGroup 6 0x51563e6876aa8a7073c24694518de6143a8dbc6ef236e0b72990c1d300a24c8282cc19907a1401e82c8347200d4e7e0d581b301212fb637686e317d94d662fc8e0b0cd5064e26381928ae316e42b84edb8a9a3b6a5d6c6e717594a16326939ea3130a1c8c451c58bda471248dc68d123548ae329935897ff0474942437f8d1e0dfa3bbc4ed245507660ec877697f72fec605845317fd5096a12936ea89f3dcc6fe83a51e993e3e0e18f8ea89b0e8c6fe4bfb88d22feaa25c98907ce2642a24c5b707115116a228fb706863f3aa23cfcb074638c2a22c33d06923fe2a21c5670be5510619292329cfb10147318419080239f2a1fc3951c4950f62088e16a86b50f4a1a8e56a87b10342118e50a6db40a47f983471b714bde37692f726d945d637691750bfd50e6a1c94228ae315c42f9543ba32650e68be941c9b9710742038dcaa1db01548764e559d9e39542088ed8a86f10047684edd8a923b7276dc5450a7e3b6a6b8cd710846103c7bd4d719eae10447a74d69a86e35a46b6840d1ae150dea1b8423081e372aa1bcdab0822368aa1ac40f1da150ce7578e4d08223ada5fdc45717f54aae24d84910232113a82dcbfb08b229a2829c6ed2555411e2a388589ca7394c0958e9c87ab0f5487f4fefa112051a7edd0471fc63fbc2018fdaa08f411c200841720a5411e82d840d208d50c6305862ea7f318849fc542f807e35a2a16c54703c950ae02980511de550a6532847117e929365418a4ca84f0a2453b54258dda469aa0fc48522054f4e09f8145023212429ddc1c10512508a99bd33708e2507a980d01b07ed49869b78583234d2ea62c18600949b4f4c238845917fd24b69808ba90512293244bc89712592a2693093bb14d211b454454238dde0b8aa10c54d18e1507e2348a5c92ab0a141448a48912f25541448896a83b1bbc2ff5173a2e617f28f9d1f321cd506e0ed8200a2f31bb48bc54198392505e378850121d2463aa0ac55f199917ee37785fb282745f48c952c3a75a4b0a957d3ad02464d649cf92aea8230bc41778362a81f0bc4177835ea81b1f0c3fa4ba9a6022ea2496c92d115d4df69be825a975f2a441418baea6c30e647b052318ade4d827e2c3411c313f0e0d581b301224222709c62908d2135491848439c263f0c42183a707463f12a05d0631905502602a81f4a80f173c359525d89be46aa420c84124b950167b886611ee9500e7b690350cc640c2a00c5af0bbd4ffe16282b697671a0c5d953fd839214029fdc8310d594fe607483faa7ef36641a08f56a7eb24444ee8289134d4fce7e98ffd0682370a9f8c28515254fbe4ee8911050a27629dec0fd226d4df6162937ca69b0b2c07e825a98c71b3c36882c5046e4ef415a49ffa69a143a4f9c2cb04a927be4f98c6305120a1c4f749f393fe26f414189f2a7db073428753eb95a6173c57053bb88e24eea9f4c32900c14f2e6dd93cb1ed94f9e16580f903094e4636786d12721255644b8285112124b64aa828312593186162823718c14f961068090a7c7126c7b653e18dd60b7a9efc5cf20c14f762e7914a97cb2d0c596884516892eb637486eb17c9293e527828514bd2e665d68b98a7b7151c66250db806a436c0f04ef780a6014477b53d99b763fd41a39030a7af2f34607828914d54f569888238a76713ac9d953d394ce115c5364a8388de11b422a8a82a7a316e410953cf9b763f2c1a08ff4a79b36ec7e5834d20614f2e0958e6ea79315bc19853c18a3e4f0292fc01f003600440fb908b00c1386e92f8e1a848b4c44122539da74a4e729e3c289146501ce2a38072a78314842f946d78db21b3c36b86c72781020e041808103754f1602c8334a7870d841b3848506714f0689c81fc81ef422407b802ca77f14d41fd53bd835609f287ec5b721f94eee235846f18154ee617a927913294ede1b59012a04718a464a491b858e08fc8114897912e0a1c48d53b5862a140491d91c481ef03dc09f48098a5614bc2f944ad89da12b43448808992b042431c8c94a76718dc9464cf783b233da9d8c1c30e454ebe163823705694eb60ed81df04f520263f38808a757159c2ce44dd8be213728afc23f05693e6636f86290cd93e3e8af81349c1f3e647078f8e8e9f1d3c11a53a98d8e1b4433a53a78896111c0908334a74b0bd41788446a747077c17a86210a6d4e862cd867aa73f08ec13e539da11a11329c7d38f15c14e6e0ae8186a7330af434293978c521ac29cac0c103754e4e89984c2a707070c269842327054e4626181ab089d1f2605d81110f914e3e3148adea71b18a448847c9862a19043e446b58dbe18a435a538b85f20eb29c4c10b0269488e9118caea70f057427084c08dfb1bf404f4c95992a19b29c2c6e90a014e0e8b084faa70308dc8674d5182460a025bfcb7f1aa14dfe0888436a6fb093c12b537b9c6a198c71c53799ac238d41a68e14a6ef1b8c26a84fc8f931f241e9537587ce10da9b9c47108de303a5d6c28905062eb219fc33f1d8d4c7e23e9232867f0cfc756518982124c7a3cfc6f123121e7a9b8c63708714dbe3768500a6db1bb427c4e29a0da0d82137c77b04dd36c67148db09d530d341a38ea8a6d735dc756834d1d8d4da609081fca6cf1574666534fa69e37029b2c0db02494d8e15681ba8d6b136435a4073806a01ca9b0c3250be541ee83d8e051bf2)) (q (ReplayFast.packedGroup 6 0xe647184ccf852a333c105552f876a4ad2a96d063219d54ae185830506114e1608c8647090e112a91dc0b908b645fc91d94829aa31f945f24c4f838e4e121e8c63708ca042c2f380b907a2313c21b4c9f8ca635423d0c34d0f42327aa94c4b127f1321664292a4aa4f04cc66952d180a24b42a92c05305da1be437b83ed253d548e2bb90cf03f954862dd84b7071d547e30a82150569547630c83faaa3712dc1c4551989620feaa8bc48f028941fe0e7907eaa2b19248d850bb8bd242ec8905513850650e2a05d40b219d5446057818aaa1f0eec8b354df80f60e7404f52a7a9be4a9a8e9c79b0f9a179c05c91d301721e6c3cc8725104e03248c880930b860f1a902c4f3240951fe8fe824e971f1b845c751598a46177a546c0db020204ec8ac40cd97322a32063c0c7032a0332337c6e70f2e1e6441c882728fe19baa86c2d302121ca2a85c1ab0569542627e842b0fa61fd2a83c0b9237145be05c916f260d457e346915ea80f1b84a035173a2e64592a82d1012405540e324867aaa0311d428054ff8bd2469e37691a7290553cea798e38a9fb4e345b454fba7f2320a450c8a1113a00b2a7cd0cf092d53de488828914692d9e0e08b669f0b3e147d254f587260bbca7290faa9570354a555169a2d23aeaa00d3c1280153ce7e983a5208153c62d9838ea9df16442cb8536a047225c4a2897512ee247c45081c10dbe408a9b2d365037553b66fe9361a6c23d32a39c3c328e60f2aa75d3f904a94efe07393bf24293b7629f8edca9d30e9476452a38802105c71f4099807607949518098a9cf40cc806839f1c613056a738c1508b229eaa73c45708e229caa72c5310a4a177aa71c5290a421672a70c64904f9537e3ac874122c553760e081c51371525623b86e929291f262f687c8a9b7169c2eb54d983ae01e437b50ed83aa43b233ec54b0cf92dfe3718b7ea9af154c95a4c718a9a0d2c63851f78a824b8c8fb8cc898fb31f40f250e9a90643a4a1154d582ba073426f8188a9a7133c42254d180da04d2a67c647088d53363f387d8a99702bc1e554c98ad60cc20b0c16502c14f8608c90d2972b126c24a83252991296e86793f92189292e52d8289050a292a52dcb9514b5475635891d527c15326a6083e0a98f085c6a754c582ce1a4c15a485390a61e7417050ab8c8e120c8554b95850e2e52a43c6c70d8a521a0b0c1610059430614390c0a9870f6c1ee86d1298306cc22751c382ce470aa5fc74b285952f6345868f0a6d52ee0248770a9734eac2ce856b07c152de21e84b1265214bc1fa54b580761faa1bbc4ed09d201fc2d68376a78b0f5c9e254b38e96458a96ed2dd259552c600e9132a59713b427592caa95f1be494f54ad8eb201f4105814d0ded52ae30b8232a95316941ba54a78f5e1d2c97154a58d4e150c2e954678176519a3cfc1c90f3d528e16c86490db5430623c90c0860f023c183549f80be527aa50c1cf0a11419e83381fc9e2f0d3478b4f0f9e123c3c1a38d86a93f15dc19a549da71a2d6a48bd38d122d186630e86190db5526e32586db0c3a113aa4cc4091d5d3b3e2068ece90830714375884105c516fe87986910b7e0adaa4bc683099e1ab28b6c0bb22d947ce37891f2a92b1e6c3fd926ea927153c2ce54918dde47ce0e491f2a91f19143218536a91b0b8c0ce87970e62490aa45c1c505062d9c8de54898bd220ea8c8c5e70bfd3df60e291909eef3ddc7be840d1ea1521e19290ab03660f828c8d1910195521608586370dd60b8c3cb87310fb620e4454926b082219b29b8c10b08ca4dc2921c1bf248545de8bb9422a9071bb493754818dce49bc3fb87f91072209c335947f8d7e1802a3ec28921cd1116222805d066d51ee323844ca8f30b1c92a54778aa21dc2a3ac0ff01560632a39c5b307214f2619893c928e315cc36d546fa252061aa36c3c7078651ae2a98770a7ef4fdc7af53b38de612342854e1d880e10748284e0b838a50ea617c6ef0dc22fba599c51f0ee112be0e684e30a12122c240848d015e138c0e6850d0dba1b0c91c8e0b1666387415d9185043a0f1c1b4891128d627b42578b4d178b071417044af8f361e643db8827185e12bc5678bbb27662f12a35c15d263a061c89a80fb0a461dc2617cc2f18022c0c9d9c583250112be5c0868902aa0f9c2574e1d891a24442458b8b16b62d2c0e6850d0dba12042c18b4d16762a9c5bc8b81059e17a494084eb0c6e1a2470e4e0b859603f40c64b3389c6073491c848b090202bc1c9946d276651bc0e6850d0dba2ccc54b8b430c52382a599c62928d640ec15d82bd099e2d2c599546f89c6073491c839316922cdc31482bd28d54ece27181cd2472143436e8b5725124ecc54c546d891a2442a35ce391f4e085410e8f2520823b2c01d8d5322c54ecea358b2f16a617a49d987929c17160c2f48e0b08c117be0e286ef0bde0b82a35cb3d13be07148c947638bd208ac3b18ba8a8d317a42ff876304552ea63738ba8a8cf17b490094550455519626783e7209d4ab627682d50bda4ab411554638d8a46b2a30d1910191517e17782f125fd517693083daa8b715ac2ce545989c64c6a705ce0b0c01515e26786291d05498619b805907bd310e1418c42a49f012418543898b760e223c3c6e724c11d9637785e90eca08a40ca8199249d1d963b291050f0e1e4c15281912325) (ReplayFast.packedGroup 6 0x4a3434194f491d70bcc17a86850d0623ac8e1890891cb0bc417a86370c722392ab1c1c722554fee162823704a54ed62f693b4a6974694a858473281e160c97851a585e20bd431b86392af941663e687b706d641648d2498589d613a44c24979816e235a490c2f105ea2484641897890ff0bc417a887e92a30bc417a810b021225427cbc6e908e60bc417a866d1f2e436e31c89509ef702bcaa048afa7f61fd2239c45108e622ba4c5c6f30a1522be228898b115e49d4ab18451115e49d4228845308aa56044ae498b93163dec86d934aa74b179ca1d534b85de0bd44a250db915e48bc17a80fd08ae264c4d1891728c93dee4c5845105de0bd4ac98987095e562c4c6498b915e114429985250a6214b4ac3934b114e261c93a898a88e70bc417a844903464e9436282ef0a1e0d7c239845121b655c4ac78898931711c44c54e439c86105c2008f7a9c83185c7205563ab02558a893c1cb224e0612ac9c4691315558eab18958ab0f13dc29985250a6214b4ac3846b114d56462f083daab1b1b947be550b85aa235aa7ac98f238624ea4b2c6ef0c0122be4b288af08a20bbc178956306be2572a07c5e911ad22be22988ae92cb1144a0788af2696115422b945312c9502617994f4a6974d2c22c845511314d2e22b950b08a25602457c4512b1a55c486d934b115e5024ac248af915e11c423488aa915f266423588aeab1f257423b8964a69756341c9934b08a20bc417a844903560bcc9d286cd098613929a5c45126965632239c4512ae211cc23a8479133111ce22890db2ae222ac23988aeab1b114429985250a6214b4ac788a708e211bcac6558fab1e261c228940f12b211b4a29898aab1f114423484672b1b262cac089589f370e647cd558b931253944b685cf1fb53eae7d584011f21561e2298459115555be485893b039655ba8bdc6f322f556162718974aadf03f48ab550b88b222baa04c45121b611c4450c02b0042009c00c84e311414d2e9d286c505e20bd49a58448a43b17a44c050e58d061b9435850db85e20bd4ab948e591ca320c48250b19c76386284bc64904f53f0684d89569c83035411ac295046a425c8924e2782b60ac26f4ce411bd23f041cf8e189bd30e5c1d28e269b4b0bbc17893cf281e0bc46d28de904ba36ec7618ff50a9a00dc0f2874121365084029895710b221ec4af88c90dde17a441d8c930ed60e9439291e2a02f08dc13d82790d9a542a6f4cdbb281e369448e90171bd23bdea108ec29bd30bc40ff8ef70af200dc6f490db03c221ec4af88c9038a1d2437785e90c021c4441680710f3a0a0ca115017804214b47ddc1fd040136961778f5110f60bbc75882ef1b4a0bc47dd8053281e00d486d81e112be23243a4871119a60a0c144891d12ca47dc32494ff24ee2572467c5e9119d3af62f488da9d030bbc17982f51f82103480b4e7d8d9a1b0c33b4de985de0bcc7588ebd07320e5c8588de892af1594a0449539d02103c8244951925e320c4c6494d85a60b5445d487b90f6255a4a4d4c107c525162288e7c926302dc463c1c7019121eeac3958510f613844a285cf12a521ee4a6956f12922544371887b038e13fc3fc908f0fe61e1488288c7016e561c90e85430d4e139c49882d505ca254c2f485cf0b8a4c2489080cb100620ec018805110ba43946425585ab0e5614ab7c94912a21314265956ea43b25244a886e3118e21ec05b81c709fe1fe4847921d0126032290ec94912a21b8c498887b038e13fc3fa88310d620aec3f99105118e561c2e1921d12a556162e1894912a21b8c46395850126562c43d5587ab0e254aac5c0b7248f071c92384feab0f25244a8958b098a561aac5c94912a248bc4a684cb2b0d56262f49174ab0f231c2f4958310f5252617782f312924ede271894b815e0f0a4a4c9452ad2253417882f305ea254ca7285cf276e2524a61894b07ce40aaabfc1192afd24c617982f50d0a24c2680c4931a02113aac2c2ef05e60f244218944ab07071c8ba55818b365042abfc2f105ea1204224557d9252320c4c3557b9906247a43fc875190621faabcd57913321bb44cf55798dce1ba44cb5577872e403aabac5e722f155ce08c8448aae3191c9d2556fa45e2532ab6c23704a955ae33f84c2aad3137c917510181720e641d291a9220246423c3c4730f0d559e17882f50232121422453b3839e4ecaab2c64708fe4e92821c4e1245d24c64988683238625327efd0431fbe103482a556385ea119c237846d08aa22ac4cc9385130d48be0ae922eaac313642668994aabf093c12a555da442472c8fd555b839603f40c45559846e5382926d24d21c9555e0ab80f9031132563148471192955568e8924f030d4b9631b828924d64b9433655538b9e45d2aa8c1cb24b14e6e0e5939a9c270af4709554f8232121c0a1479f966e2d245c582bd0f3d547636d84bb2a394f961da83dea2af0b248ab416382c64f92aa6cfcb206a108c737554b9cee103c8165549857a1acaaa3c4b30d290d4e17c8352aa8b16bc2d886daa72b020c9ca55438bba176c29b5541859606329b1c27326c554fe0bf931aaa7b03a4862553b8de64fb2a9ccb27147e0a0c5a45537810e02242e0411d823a112a721cf4f08063d5a71dd2a31c76103472155358c8e112a407c3b7101d54ce2348bd887e70bc4195811d08960fcc29b5531a01a)))) (q (q (q (ReplayFast.packedGroup 6 0x201a458c2f50e5a25dc27d90272b1622c44d1410f85ea0bcc49f91c3132a11cc17282f1190608dc4c683e71fe610dc797831b021e076249ac72d03260bcc17a8935238625ba4b9c4731b4925ae1f38937886e065c8b548e192d6064c27d847305de0bcc17a897311c23f4c8169035080e103c81d958513061b7c635893712fe470c4a4897b0fea05fc41883c50b86525a635c97308e60bbc17882f305ea0f741ed94c3035a06cc2f086cf092a130ca2593bd02fe0f142e192f71215260e17882f305ea24fc4c191c3298626541f3898c91c325ac0c984fb05e20bcc17a86290c5624f449f8983133a470c1ed899511c2221c4d085e1098e4c240e38c6b22e925ce396819309f60bcc17a893512ee25c48e1862909aa139481d496b8e5a0bc417982f512a2530c4b581cd09c625ca4a8c72d09f625443148999a18225da4a8c72d05de0bd47e9902d080e40ec4a884e320d525ce396819312d648e449b49518e5a064c17982f512e522c617882f5190624bc23984e301fa2674458959503862544143916092e713848e1893492db18e49d849498dd213e249ec2ef05e60bd47de840d2015247e17990148cdb18e4142866c91430f9c8164897850a21ea396c19309f60bcc17a872d127a470c4c888972af2265c450944b099a11cc17782f105e60bd4a61898106d63ef427c8e6705e20bd4641892b0c7211cc17c895f2ace22b40848287270619b2450c4fb0e5a228431489a091430bd4816489785ea0bcc0c9872d127a470c27d889728962684314902c912f1cb445088971301228639682f505e6064c49e91c3132211cc1b588a12896247c740901c923f0dac17782f308fa477c4af48a185ea0bcc805489785e20bcc17a94c28e5b0e4c27d94e50e5a18a42e790408e5b1cb40c982f105e60bd449f91c3132a50240c1817f112e260c1ed86cf042e495244bc2f305ea0dac80a8e6b0822402a396c39309f60bbc17994e510865584396821704360bc417a95611142064c49f93b907ce2634641853300560bcc0ad92550562252412589832ab60dac44b8f64919f420c70148a185de0bcc17a90191fae0e5c826472d8c524f7a256d549226239e224fce491c5a3f1c1cf8e1e832713ec25681930c520bbc7e982f3202a0e4c2928531072e177c820419389f612b434282d105e20bd40c99569093e25bc274872d190625b4a6987b7133225ca396c49f095a064cab4896f09f611cc17782f5123e18e49db896d2afe1cb4a2b80ed20451cb6239956912de247c31c93b712da55fc27486df0d0a0b4445082871f3220dc40188cf12e5127e8608193a43a48bc396921d032648bc27d84ad0a660a4c01580270a620bbc17982f50c5213547419043049e084c79c8f27052a3ec40be83c2832748bc2568533052613ec01580270a620bc417a896f098e18a40c9896d0426320c793824f1e720a5447f82cb093d48769a584fb095a48744b853b1850e4ec29a5c4e109f612b4396921d9c2621ea442c885243a2342709c6850392384a396c4ad09f61cb4821868505a2263c49484e9132e469431486df08e6503c9a5880512ba20e4ab38f99050e22aa396d043095a13ec239872d130e46944c78929276f252ca6694d2a0870bc417a8c83130a13ec25686df0d0a0b448218987234a263ca6987b7100e503c4cb504385e20bd4641872d8e5a11cc6d28495269a2412396c4fb03261cb49a689088e5b11cc24a8da4895b13ec17882f50e5a320c4c684ad12ee43044ce819320862652860c2ef05e64eda256c2f105ea1cb4641898d09d6564c27d90db05a20bccab090c1132a21143db89a10dce12b4403959113054306ab082f105ea1cb4641898d09d6564c27d90db05a211ccab490c1133a260c374957aaac313149179560895b0b4437384ac8e5b564c27d90db05a211cc3969569245e267426284e70dd243044c1957b89f21fcc40185ed11c1430617982f51a0a1b3c17883da8e5b24bc27d958f133a265486084e92b26436c16888e12af6200c39684e92b26436c1688473100e1f7c4a5898d1b4a55fc23e88b112d225441439243110d563e4ca84e92b2613ec86d82d10dd2131caca958f0fe55656374847309f1564e17982f50cfe1a246828994ab1f200c470957b8bd22682860c6e713414186373858321813ed60e094229d7b38544cfd0611c5d266637382f105ea233c40386370c72264eabd896c895b179c25649758da2113a4a5c3e726fd236e2f4886e910b179c2f688d889f7236c4428ebd129626644c9897509a611cc0e384fb0ff2209c43d86f1251e267a75ec885133e252c4cc8ebd132625d426988db23b617343768473038e13ec3fc908f05de0bc41799309016e0e941cf80cb247a3ed467390b7a16e33224c9c94b13320bbc179899f2af2410c4c984c72b261fe441388db110a4c24ac7928eab27252c4cc899f08e6520c442558f8b86024c1e2558b85de0bd47e484232059561673b840d1cc1268e17a8e6c9297252c4d15061881a38e24a5c2f520c253941778975133e173c7ed9409129655a40bf8a40a0c3252c1c9958492970bbc179894b12ea267c17782f51346539426c85cf209a3fa42069060ab0f2474036887492930bc417982f50d9a1b3c4a4533183864cc2ac0c347087155f616882d5118155c62f48888a1b70bc417a863721b553d617982f51006) (ReplayFast.packedGroup 6 0x21f44648959044606fc05b84eb02161c0438f80ca804f019417882f50042097401380190a62084c17282ef05e6517c0ff81531afe368c6ce8d9f1b0e35d46d581d500aa15940fa860b0b5a152c382415385e2054c6d98d7d1b0a255c61f88e882a7152417882f5081a0bf46c18daf1af201542b28c4310f5035e38491cb107501ae3bf874280cb0194437806d1191019606b802102a601b401380190a62084c44185e904ba21fc431887700ca01ac09882e505de0bc417a82fb040a07fc19f887b0dde07843a086f7062e1804a0e8347069a15f469483ed1f710c5e416879d23260af444342fb83fe0bbc1788f171e1d054e06b81eb025204c417882f50042320c00c957d126621f44ac84eb02a6257a111c15512b655a42494153816e11cc2f4822b0ed61fec0cf948302aa2574ab4895a81af04a4098812b021e008417882f51906097401380190a62084cabe8473212e08bc0a9806d00c6019c49988c910d2256405b84eb040215e418b895f0bd253fc4ae822305f6081406b84a710f50c5e05b8869021e195423982e50af2257c2f494ff12ba088c4ab87550ea61e0414689651056067c0a68151001d088e115876b033e55a40aa895a82a700640878021212e08bc0948131025609740138531042655f417282ef05ea21dc43f886310fa21bc0358065040221ec2bc88830446054c10383cf06820c5c7768e851de20784305854b24d10f3e17782f105ea3bd4773840d1df1088e275847305ca0f3c1028223094a035c253d2450c7e10e43f0879d0e520a5c8c940d789d60b943aa800f029a1ce41f580d6894b17a44ab875512ca003c415814d033d0f3e17782fb12ae0d0484d8e8b0cfa3c4217dc2ef05e20bd478a8f09081a3c620a9c2ef05e2054a010c02110f5054e77083411dc5008600c957d05062464ac3887511760f3c38481c1021e11cc38f908f0ff249c44949565124a13ac085870102aa55a4493401990f60a0c252801910ea22ec01089290de2054cac3891d26a24244384415385ea0bcc8e189270526043c239859b23ca131c3fb87f30fb644143f294110906249408583e7086e10d435d86bf095220ec11489570ea242548924021821e11cc0a9887b050600640879565124a129c17a82f32386249c010852d03fa0bbc178891d07ce360c6d78da300aa159417e82fb188635e2253c10f08e6561c0a9c4891b49006600c88e510e5006625384a510f6239400c414f8de612249d04019916a13f408782f505e6470c1788c83130a241408589090c9211cc396814f02a600648fd876b0ff61f3493787e9121500661498127021e11cc01582ef00320bd43b087f90c691d862f6886508e60b9484787cb0fd2242c91e91250e121d840318067001d1fa60879277091223dc8bf890e8e5b0bd40e082cf024e043c239802b05de006438087f30c6b49bc4858da50912040447b806d1ad113ee0f5822a894f129447288b51202043c25381b3078207ac27d44fd8dde243a27dc4a7034a0bcc08784730a4a14c417782f109f61dac3fd83db0d8e243ca41890b28a246b424488ff0bbe23dc03690f689f708ac2f4890e894f0bcc17883dc894b21ec0e08283079e129405882f105e602dc05c88b5094e2342252c887079e02c417882f310de21cc44188db094a129e63183e2894b1b94087819905ea0bcc8e180bb120225ec4909559046e06ac84b81eb099e0f9c8b587e90fda1da43ce822705c2080c15d82b0879f22ec05b88748783192413f41938dc613f2087c10f03262674396899883270f0449a90c103250f061e084fb0c521b7c47084ed0e5a0bc417a8683292e247c2538d47108e0f3c40186370c72264c27d8629099e40ec2718193878213ec31486df021e2384276819305e20bcc17a893b2a1646948e1898f292e3ff442394f5079e40521e0c2f305de129426285c3099e0f0449a44a785e23ff2252c4fb0c521b7c08788e109da11cc17882f3094a129ca8591a5125218d445582871f3220dc80a8ffd079e53d231ac10f0e5a25c40c980af2add129e25289512afe13ec314872d08e60bbc17a903b1fa640b420784e32045129617882f51906254417882f5190613ec314810f03260bcc49d8987238622844c7410f894e11cc27d84a509aa25243f986e909ee2384276887b059e18d408788eb116a17b4401410f89f611cc25284d512921fdc41c810f09ee129c31a87f3220a23840c988b103d62304472c237058e0952460d16d118122c627d86e908e619ac44bc5790401224626a92fc8c6b0bc417a8c83032613ec318863711ca24e44b98237237e1252253c47309f6129426a89490fee20e40c984a70c6a2462253c47309f6129426a89490fee20e425386358c72225c7cc44a785ea0bcc8e18927021e13ec37484a508e613544a487f51062525c34189730fe61f1c3fb87d50ff61ffc27b88e109da0084172852d05e20bd44a681fd117617b405d9201238a201c1b8836f0c6218dc319863525562494ab3844f1122040c0e18729094e053c21284291e06151402090ec894b043c27d847305ea0bcc0c9893f2386265426389490fee20e47cb82f1112e24bc64188a11319043e27d86e911c213b40c9847305de0bc417982f50c5218ac3128917127e436c8e18995098e25243fb87fb0fb624f41b7810f125e0b4c4a5898d116210342528fb7079e)) (q (ReplayFast.packedGroup 6 0x2d0458d87c9168522d634184cb10061fcc0c948b388a65062458c0cb0192014c018807b00e24a0c04f48ad89ae554a455c1bf00da45c45d4458d80924a4a2c5d33d12ad14462c685110b15229e2b7947087570eaca0684f8914b11c41f392e4867f0cfc17e40198032550a450c019277d226600c94ee911f0064a5e416180320582444c0192429221e00c948e910b00648e3488380323fba440c0191f8521fe00c92c290fb0064957487b8032497a43bc01927a903de00c80f689bb006426e48758032457211cc019047121ce00c91a290df00646ea486d8032422a434c0192111219600c908c805b00640164537803214da230c58308c1218e26888628bf3160c2fc86bf0cd5218e2f385cf0dc21a0c82c88510d590ff630e84b307f921761cf83a51dd120060ef81db22990766067860d03b10e461c883c4895b1b9425647e98dc248623d6c1c505c50db6372836c82a710540a947a58dca55223bfc5e912c91dde0e195008ec3017ca914753839243a2122c53504891ce637893fc8e5b122c83f470d8a9a3b72382c1c929b91bfe1d894d68cfb1bc45f642458c9a091231ac45b276917ae372939882af055c9f34581817e4fa21c8c3cb09c20e4227ed10510751016144847723e50bd68c7910704550a762f4943a84cf160447785eb05ea160417f81df03b60774372840510e2240c48681c5178a13ac2f4879b0f264414133814b0cfa0ac413d829d11cd099e17f8871016e0b540ef81db04ce13f40cf45eb8b02245217ac581122a077c2c081db193e18d42f582f503221b9420282e10f2619f688281df03ba052c15882ff05aa21c4471890d11ce44842f486850536200c41d82631e5117ae0ef81db080a331c6588cdb04be238a17ac58105ea2452133c2ff05aa077c43888e3121a02dc2f4819f0456099c1308f2885eb160431a84050dca077c0ed8c9f05fe21c4471890d178a17a417a87930bd64a3447346358b0223ba2f5c793220a1e6c16a80b7038a20ec2d6c26b033d16060ef8254854707342718532840f0a8c10382a48a671bcc286440585ea1012298c1df03b6425a296c03d255114962e18220840f081c42e44fd820609e214ec631251909a614e826704d243aa27dc46926ed129e05c8f7c894b0714a11447389c641d2209c0170a4e1dc2202c8ef122a0af447343ed838a4e921b6c2bd17890cfea668844862f19049db43158d0a477217fc1df13e622ca17ac1df03ba0b2471342f388ce5242178c1c308d61402118c3150f8e1f5c1e986bf265d04de08487310ef604c609b918901da499a037c60d068215942a4803705ce01440ea825f12ae1d543a990a10f5a1c443d286ff10024bbc669806f05fe4bcc11885eb06da02e40988129029a1dda177c43d1a490b967318405128a254a102c6e50e1a0b720fad3cf040a07d419e8dac840b36840fac34506963eda0a9c41708063f5a087c41508260ffc7ee40698dde4602032c54f0bbd00ae0368f7c8033081443d86ef02a6019400c810f05ca0bbc17882f503ea503c4ae88d7110249244bc81c528463df43cd87930f3201a40368725220a209c45580c9107618049c2802b00f23aa44c383eb264107d643d806508e636941028019021e0bbc17a9565091a07d4179889912b207040858d71067d0bce00c82ef05e20c5c1798f48862f0064177831682a7054c43d43cf83820cfe8bb88a8862f0d047a642fba3ee39a2102c2fb040a220c03681f485f721ec4b9810f115a12340a98996840b08144af42f380320bbc17893f7081a00aa102c4731b4a043c2448997003211cc43d92fd09aa26820fac0191b25054e00c847323e500ae00c82ef05e20bd47ad8f4f0682365200cc2f1003207d443d84731b4a043c015848d132e1bc40e482f5270a262446c93b513020bcc0a985e107c606cc9de890e82a711cc6d2810f0056123400c899710f6220c93887f3220a1fdc3ed88d9016e1bc40e482f5270a262427582cf05e620ec0f5951512560444320894b0e02200c4c8814b2ad5006643d84730dde054c0e4936f0ff2209c102888500321802102c87b02a60724239936f0ff2209c37780190c020bc417985e107c606cc01585e9277a22d200cc89703ea16042bc8019021e195417782f120ee0cfc12e820482a70bec2398da5021e00ac246940f05ea4e144c3887b0dde235c4409281104a20840a987db220a263c41d81eb2a2a24a417ec64112950bee0fa82ef05e215e497f4153904620c42398da5021e00ac246899710f60bcc17a91c3127648bc26284e1133a25c415e9406805721ec00c88ad0dde11cc17d8579111221b4a7f9281005622ac4158153114900ae00c8889115a55c443d86ef021e14cc01582f105e61804410882d220a1e74436883b22422f140f5820305760f6c1ee86cf035a06cc15b83c12abe223a17dd45f03e9054e05c810f2aca07d400c84730a661494298852d0f9a45fc0a988a6844717a4a82941c840b078c035828e83eb0064032889910f621f40878973091a25740e38473282e07d44b482bb057a23dc49980fd02b6072c91b41f5821e25cc246895d08e621f40e3941705760bd41798969057a23dc49980fd2386139489f4153891a369200cc01900cb0bc4177810f0b360d82013c5e909f5008605c91cc803311cc0938da500320bc417a957d0042320c03280271266) (ReplayFast.packedGroup 6 0x1c446698d0e83531b4c3648677036e06a40a384ef09e61d3a477c7430df632ba473c46908ae2dca471d05b1147114c2358a669143164c29b48798b36124a438c60b1a5113d627984f525b60d5c28f8c9690d70e94a10486798be341c1a08d1a90371d649524815968a2d1c2658b4c8f7f097ca5547bd9f821d023ddcc0d0eea29ba3d5ccff0682315a3c4c4f309ea0d6ca64477588be11d4600474fa10e34c238bc03f199917ee36484ef09e61b4c6468675210e44ec63d41b183620b2c38b84cf0bf613bc5c347178bf606c427784f105962dea2fdc4f109aa131c38b85fb17c51c5e27984f1185117ee0d882bb116506c62fd84c5035206c4a88471389aa2832343d4f7167d17ee2fd84ef09e2196e32d8687182d1a6e229846b14e51a1e2678c1c8cb713542638c188c2f042c99845fb8bf634841ca8cff0c2e17ec690839d257e31e22fdcd570bf5185e2fd8d45073634822fdc4f109ea442496c85fb1a060e9c63645fb87420e8c63f45ad86160c24008851f066912ae27192748947190491684310872185c3a781f2894302bc0c6445d90a21edc42687db12d510c6320937e885f11a42358a2886e342dc94f42ff8bd217ea135c7412859000613382cb122a099c43883710002099c165826a85031e6441386e10bd24a3c32d860084d70bfc05b82670576243447785e90dc207148c9879b0f261e74882883b059202bc473868504d6241c2708379078e170c705426b85fe0b540ef81db09d20554401819f04d618c4081828111c50dc647b8267059622821b7c5e9115909ae2d6885483a31b842e7928e80ab1c5495440298c8e19da010c0b70641000613382bb05fe23dc2f4802900aa23fc05b81d10002382c8dc91d9231e0e9c3cd87930f321c9488288270e1244843bf8031004107460e380b70dda17a43e787c70eda1c9c3f988212242032c06484ff251e180401883a70043169c29d85d718b2206a000c8f700aa23fc4a38029038e0bfc37684e70bd2461c983869b240600048ba91790942128c389400185fe1c5c1b7837105d602dc0e8800122ca0c8498493030fe600c4029853b0aba1f942eb90d510261a1ca5695250955000617f8717038e12842518001244210c484787f926dd000617581c705fe02dc37684e70bd2099c15d82d5000253fc9b780210a761fcc0188053220a1e144018c85040e08aa000c3130dda139c17f85e905aa077c0ed84510002180485e882b104218c42178c65220a040c135822a800314ec2ae8343216a204c40d88150df21c6c37d92a90b12000422e83228e2f0dc40e380b70dda17a4890955d0ed644143fd8725104213fc065928f0c0200c429d8caa8e27114418982ff0bd20b540ef81db192617fc905882b0c6210bc632810304d709ac140844d124510c60e382ff016e1bb427385e905aa4884907871f242210c48828803045609ac2c5469b91fe23dc02a8947230e00a417f86ed0bd21c4c3b5882b22424a3c300853b0d360e6c1cf93088e270bfc4a381c7016e1c9406480cb0dda1fec27f9483230e4c1c03d839d068a114c05b85e90e262084882912104564b2485790de8e2717a49478601295242bc94f469ba59242e485440558052099c15d805510f2158e26a91d880ab00a447b8563038e1bb417f805523ce02dc2f485ff10561c940658031104244143e682670576484c8bc88ad0e26251a02ac2ff0bd2071c45680b70dda251c38b919505fe02dc2f481c7115a1c5c3b5822b224217142e586ed09ce01543e787270196032402888670f11015617f80b70bd2071c45687170ed608ac89085c50b961bb427382d503a2461c98382eb00fe01543ba83470f124884984871f09961a6c40187bf0c7a18ec2c5477585fe1dac890918700fe0bac98380b70bd208ac2af85c50b96071c45686ed09ce0b540e8802106420d0c265869b25921efc40387bd0c661dd23c4c78904ce0aec17f82d503a200c464292a90d0a1c5440394ad040d1c5e2e281c70ff61c943e6927301960324018918700f61eea32dc5cb0bd2071c45680b70dda139c16a879b0f261fec3929105290613fc06580c9224208ac34d8031069e01e42af865b1005158e17f88f70bd200a40e388ad016e1bb4273826705760b5470591b923b250648c782f50b961a6c3cd87930f32200c3929105104e158c38491210efe00c41a780790cb7196c38b402985fe23dc2f4826705760b540e888ff016e00a44be886b129e266c27686ef1c1646e40e28bc50bde173c2e2879b0f261c943e691050e12461c9839121045622c4018805100f61eac04f8901033d00a647b88ff04ce0b2c01488a185fe17a413382bb122a23bc47d85cf1c1500a613382cb039a00a400f8017095e138c05788a3235a1bcc080931b030e11f448a815d1142240c9c69465120d228e2578267059623fc47b88f311de0bfc13382bb0dde2f142f7879b11461c940368708920352b438a48ff84ce21c616588708f570424085858a8e2748048e291fb22da0d1496487c10f7a1c4c3d58cd308be437a47bc26705962432475c869028123865a9845316a90e0627080a507020f0a2cac05d2625163e2ca858f0a6d236e0b38693275d23660b3869324f20fe415a48d789ae4472468c1cb22860612464c0bf005923060ce8138917702a405188648643071c897431d863a0c823e4ca97167a))) (q (q (ReplayFast.packedGroup 6 0x5860b084c29dc751e412745c18da21702770d4fb092934c61c9942081c303846984e6781b604026fdc6f32a05233e84188cf1cce0e546fd4edd970628fc22f8b749d574ca429795189d5316dc1c745bb9d5a53a46f345b78b6e16ea745c4b107ed3a1680a83991c713a0e70a839d1f793a067e994211d9539667e78e59202139e614489109cd7393c76584231d5931a663483a519d1399e8418df89baf010c6eb4e638d7a477272cc3991c69394e7758df107323bea725cfc908123f4a156c2ad0e071c0c12742398c9208e22dac5290a4214bc2da4dd7807600fc6eb4e49880e4122716c541000503a60ee80e9256e08340164e239dee3f2a704c4dd07c1381629791589bcb37947028eb3073a378a702c395073237aa6f2cde51d560e8c75f4e03834606126efc3452a4d185e22f8616914b1bac452445d899e11726eac1a522a1325636f8c949b1b07046c64d85838236126d8c54729b519b6375866c88c31b9c230487d8ca621f26d2c0472689367625883af0a420e3c011852307f53656000802c8d9307ac3644c95850e32526c6c5e92a25361e0eb94ac9b0b115ca42490585b2241211cd3ad04711c5e2af87169b073bac78084231cb135fe5ee862917bd26461c989909afb442c8194d7ba56e083c9d14d79aa662f726b8cfa71f0e108c72f4d699e9a39742118f749147119c4514d6597d213645ec427d84fa4eb44364d6384ce21cc4cd4d5fa01e38cc1cc8fcc9aaf1b7c8ea4d4da26a130a442d3ad110935166098a6f05122f42528c3451e91268e144828514a124b649689a297572d1c51e828316492e7e5458283175529a65cf8a6905062f2a69bc3971ec934c607281ba9a5339c4211903a9a430e7c7b2423d847a0ac268dd447205d1b5e9e8801b0dad344e30a915f2289343e432844a9a1313545ef4d078386295a681cd031abe0e5c6b24d03874a0e646db4cff8116084a67ac6e3115e13fa5f3cbe709e93396046838a99b71a9c6e14cc781f203fc01642dd8dd60b725f5cbeb03c91b260dc86c899630d1c6bb4cab82c212f2652c1ab012221b2481c8891205327e15b815f12960aca64bc1250375323605d92ac84b3096492d824e98ff0d8445393c298f745a46f34c79a89a3dba636ceb91d860d146bb4c6b96c64bf459f4c659d92379c1cf8eba94ab38241cf9078948f0184444473b8e7629b4523828514a92e8e30f82548e771cec14182891745318e8ec8c0a92ab47e449c895514ad24e649c8d0897ff19448df43f3809251aa196c32d07e62ffa62fcd631f8a388a33bc6d10d8e19da62cc65310ed1a3634686911131315ea9e90ce8b831b342e04c2d9e9a198c7e945c18b82194215cc6930571049600d812498530df41ef4c1daa5a431260cc1a9066d305e2d8868d0a6d2f9e902864f0a6d27664ee89a7050627625cbc98d17dd268e5cb89a317cd1c4e263871297db070c4d64be389aa452a1b8c53d0cc60dc25d3d0410cc640f25cdce051bf60e6c7014b998aba488a5c2c30710852c8620784231c7d1b6e36d9132951b375c6ef840d1bb524e649c828717251946328864d0a6d16ee2dd84f494cf11c47cc4a4f9f1e1dda506c6e70dd23022092c0230249268e1438a5c9343363479d834b1e7d267604380c09327264c4ce8fb30cca3eb24cec6630cd23eba4cdc1cb0309266655c82831451265e09d813d037526569bd8dfc93273d1c7a186611e7d264618790fa931f192433a498d97360a1c531498983d606e43c48275121614da4c3c6cd0d8619d24c2c17902de06ea4c1cf931b360d047c34981901221d24bfc68d056925f65688a1b05122bb24bdc7890a6d25e636481fc92ef0374016408385ae08f4041802c92e721a4869497193e2280c14289f892df0a14488496990ca113a4b2c161097d257e96681e0819b2e6452780cc92bb0f0413f85690b39256e35586a9208125665e58285173d254e5a18a3905062c824a8c8650891253e36a86cb0ced253632393a685530aa4156822092971e24125494983a60754743494788c630b24a2cec91d8a1aac75244c1911e130249fc45b168524f6046838e9277153ca97493985060a245d34935a88a36c2499c47523e524be0d291c89257353c9fc45b5a28a16d41e24929a48246848b5492786ae0bba492c6c50a15248e02d80570375248629e9092923f48ac1fc491d8046040248cc08b0375245e1c6838b0b7612fa48ac8890375243e4878915026604b472549159ae604bc6b3490f9ca635ea2cac54703c506a60d48594914f06a4453490d83524e52485c1a92a8924260d4951c920f06a4aa8490583524d8a481c1a926c924060d48a8c8bab06a42ea48ff835251fa47dc1a9260123de0d4949a810706a4041461983521862479c1a9279121be0d4906690cf06a4a5147ab83524c923c4c1a923f91d3e0d492588db706a480d46d383522e12364c1a9227117ee0d4886e81b706a406d44f583521b6a0ddc1a9037513ce36f939689e3072ca3744ef910e19da0dbc1a90b2a0cd204dd1630076026a0d8c5650e7d06a662b81b1067606a436484ef09e61b4c24884930cea45043c490dd000e219c0db87ab19e906de1a08d12836306c469b84ef09e213946528393284233fc0d48ce509ea17ec0db8d4c8bf706c469b92ed09de13cc093812b09260d742fd41b7994a00d42a581e50e92) (ReplayFast.packedGroup 6 0x3b2c7fe8dc323ee40fa75acdb91d823fcc8fb902894171354a8447138e26282a724d02f206a1024812470d9c921c3475b853d1d69469605e83e0a34738447c3840d1f393f9e7f389108bb318e408485d8a32b0b5c1234c29805a02f46144bf581162fd28c0c1cd030945fe96281e2834b0694287486199f62184629461793ce269c30b89e2a2fb3984739834d1ad543a6488938d21d145e60d2850ca2e31b9c85d5079a0f200b28b0d28b27ca12828aec6bd22e9282e50784cf141545662f48aa0920703fc4814fab8dce17fa774cee91f55454624583669f23073427192389c2338447c8514b839a062c8028cfea28b138c7bd4d67806e01046b351419e222d2247bc1eb037214ac9b488f6a27f028c054802ca277028c054913a9f7307ac0dc8fb8a277072c43988eaa273349486292d6898344d4868852b098144c621e83f8813b02749544d17835a06940c2434b8112345a1a4d3cd06960d241a78da086973f3c1a58dbea25f3e8c6cd8ea523ee3e4a895c5e9100d09660ab825891932eb437186ed187102f605e88c8a217015c1f05109a07e3f4c1a68dc2a20f0f8405e94f0a1ff47cc5c190d9154130ae2368455185543de2f491b69dab39ac2254141a1da0502766cecd081a3b527cdc46b146938467cd8e10a1db05dc0b681baa1d32d345bc8d8514852476009891ca1bb3f4c7658e852841187630e9546a1b72d2c6aa50c181222192857cc45256a2c82854c54b258a0792102c2bd0409417e7e79029081a40fa7f6c2e705da3f227f3c45708e228e27ecd02f206a10747e54ed9a15e3a92767c61f24a93ace5a38b25154228f46c68b829d4f063413390d1226a057429585231c0a18740c584c1233a069c87f8dd69b9753f46e54e498e1a152c2a08fec9b973a9ca108f90880f372c2038e489c3b122423f83329baf186489a41539c3a375a087c10f02a53926a4c8eb69baf3f642048fec9b973b647678eb29b57417c7f3840d2095368e6e58da3081236aa087c10f1c9210746eb4e49821e39247f244c7898e4bd25b0d0c116c2131c5b1504fa152508a5f3c6c517cd3fae5178a43057a28c27efcf03168d10066a793f921b5054e7ef81531fd6100482750db85660ac430e935aa1b317a4a1c50d5a04e40ec2068fcc9a13134c6844ef182ba12f2725cef11dda392a5f3c6cd0da22f9a860c4d3099a2dea85bd0b727f142fe0c6900525f142de6a790628657176c19592310f120062857d4211f0d101e20e84071da12e3e2f38b8ea15345f42fe42bf85260afa7ead0bf12ad39ae36686d10daa2f9a49ec5b31279375e2048fd4925724ac95b4d839cd6360c6eb9421282a3f3a849d18d22d942364399136a0b3244451b8289168124360bc816f12193cbe82c88d09643223c261495992b2302a546ca8d164250f470f43ef9e9a10347b5437f86fe0fbc29b4ca792222d1c1428b248da71b4c6538f2ea117021c4cb5077a0ee420a844c1a9037606dc05e802c97eb06a40dd808700592e765ce8bc7050a2fd2841c2cb20b541e64348060a0ef03f482c506b8ca246c2833c05327b53c7e7868f1f1e49416e07e88d0a0b302a40518869226d41367768f4c9233021c48c4b1d92222c741428b3c9e5f1b4c79745138a2643642ca50498b4a466a055c0ab014a21a2821c64726ad3d766e1840d1b713d4658f8b3116be2d8418b8b68881f40ac2078e749b2f11bc2368a7a921310fc484433d867a365c7ae8f50a04728244fd82891361407603681c722561dda80dd35f1f061aa47bf4be997a229bc1418ba4973f2e7c5f448af8dc622bc0c94695855e1a5280cd4c509c92e8e5d18a50a01f48ac2494fef967a4f1c4884f5d86823d727eec4d719e93f5e1e28954994b06cc6524fc7811206ea7aad2551a9e0e2260dcbd9284e306a7a5c911168e0a2451e4d379eaa3d2c1d08d369eab3d547bf83951ecd3f1641b866a9ae700dc0218d729f873d34a108e989f833d4ca108e9e9f5f06b4030411d849e4adc08e4fa98152028c4424f4b9ea60e6c7a54f779c863dda7c5cfaf1f1610347d44d8f841e4ffa653c20f0a6d294612a8ca704b50cf619e8a511b1d3ee607c85fa9f67004419b4fb1a4c253227d6c2151a25239e47389109f2f3dcc7b783a71bf93e3e488846908e228f279dcf3b28423a4a148cd93025a3972035c29100d6079234ac5bd0d293ce6a4f8f389f130a148f94f65834e06d40a34f5b8ad630627a4c4f50f5617ca7a1ce9d28423d4279fc65104fd3ce69158331263215cc13f4f2fa3d614da794c91f256d3c9e070824e9e330124a3b4f17820203747984d91845e433a19ec34b067a364278ac45b08ea28e2788c5e922f13c3e070824c98f331e47a64f0989ba0f6a61ad42305c62eb461a4f03966a0af45c34ee780f63c6a5e5cee7066d132e5e88bcb09962f2277dc2b9042a531277cd28916b53a0e26384d5180d2efe5df8bdb057a30822f5c4d90bd5357ea1a943286f7357c1bd8e829deb3964a0a8e529217242c0324ef19f9a50847624be19de22f5252cca5908ae11645304a5997c211c452c4ef194ae11945ee4eeda8423ac6760840d1d9539068138f21201e39047994eaf9d5e3ada70bc4031c2d3abe75884031d5d3ba620b84031f113b9e3ae88a69c071bd4485437b874650fa193c32706f614da0bdc1ab1c0505c60bd81710375)) (q (ReplayFast.packedGroup 6 0x87c40880db07260cec2e18a4708fa247423984e3169646b486894730dba1b1c1f0835b040207ac5df8fc121d2306e8398f56977f24449fa9113192647f2523c0db08a20e4c19d85c31f8628be4888f4b27ea444c8fe81c71e2124f60508ecf048d204640880db043e2426271818c815b02b4025481181b61bd40008495065607fc9158a2d1ad10cae8fc836105b20cac867479f882e50da329c12f026635aa30ec93d1f8e53c213bd2f90142045c48340db81b64d3413b4617a0ea4214523818a84ef036c12d8277043e2d2ca75821925d2073419d8001188a3814647861d0ca629440ad925523d621bc60b80650a7209e44aa8c7b03c6437482f8e530e861bec30b4653843e187470280db04b609dc5a594eb04324ba407c80ff039a0004652879f238e194c28790c50d8a1ef413f465384ba0cec23e87bd0ca60d6c40890dd0a92152c75648119212204486e49099212385475681e318ce1d2438d92a9013e01ec785490998f63bac0f187412136233e4ab8fb690233bb463d81e31ca61d04206909b12ae3fca3dec1ff1c511e7e10c821f0c3a036c12d80ff04ee4ba407c854f06ce194e000825508fa194a25bc4b704f1194e100836104ea41b491788768c3b036c7028c8f04b609dc5a580f901fe073400092b521b616cc83e94f10a9e02f400d81bb0c3a29444818e6508fa4fb230ec25504e6080230bc663124112de82f932b096e198c2c4880b1022426c3a581e31d0e255c75c44b79d963c047fe87bd03c50fbe652887e84f30fbc7ba4277843e09dc10c8e0501b6323c13c92e9067612dc2ef92b51c0616c492a8a510ca6421c24a837b1c4512de10f827720ea086413c80db25d203e407f80010a9e12dc591802d040207dc8fc44b78a9e148410f8277210a41d410c8e0501b6323c37a827925d203e407f833b00020da483e84b71a9e294491f827f10ee07ac1c28367280212544848e4b21aa13642698b1128ce309225bc2551c0a4ba4a758d55096e2944770810e896f08dc9ff86cd0d9e0f845ca8325210e3db468d895484ef087c10c8e0501b6323c13c833b000205b42728d4f14a209dc7028c45256a380c44786531a9909de70284e51a9e294464782550dea4ba407c80ff000214e4290854f04ee43b405e9401069612dc68284f50ca60fe225bce0509ca353c528825d0b860004366861d04fe21dc0f58075096e53b482644b7a0be437433190dd1e3e417c25b8ed92046306c5df8af50cfa324a25bcc7b2346319c0f28ccd0e821d1c28a85170eb21e04105917f057a0a3213bc27704e612dc436427984b6036e00080db04f23cbc97480011e5e03ec10c821f22aa4544842893b110117ee0f581b90bf509e610f80db1c0a09e497480f501f6072c19d80010c2e062c0ae888907f601340938da68c2f1bd407a80fb039605b427292e91c0a3114000941f226642bc2a78367040204ec0f581b9037621bc49180bd219231fa13cc0011e5d036e10f8a2f203e381430b8b4b0f3e036c974891d227a53c47bb8e4329da11f47a840db9c0a407c3cf92f9043e185c5a58911145e0cec86780db25d62474a7890e929da3f7206dd0cf05b22d2c0e6800120ea42140c580db04f2056449e81f7005a012446791cc8f3f087c30b8b4b039a28bc80f8e05200a4bac89e92411eed185e4888a2f203e03b470285c3175a42fc97c8617219e475475990f710961e7c54b925913b9185e7f0861721fe1c140e38b46a17f087c10c85c302b6353c272818b037a3e3c87f4fdd9d4650847ab4a2fa03e087c10c89111c0a170c51693f523fa3f7437381cd1696444c649928f03d620ac41687b70f3a28bc84290bf228128be91591fd0dce13140b6920517ca0a245e28a43057a28ba902d1eb00ca0802889d20512213f7648886871fba3d2c87bc4d7169a1014521501f843e05ec70285c3222607348ab901f049a450487b525f96d22cfc15e8b30a1ef24449208f6d08e228c45098a3f148628bc15e90f6a48311f48748f74a283244451693f523fa09e437381eb19264812889c21f031a13142e191130aa6490287fd0ff152e45045a35113843e063426282190b86177c95a85b124aa3f7474c8e5d1bfa3cf47ba8f071ec23f7c2a5807922261e7c04c92598bd2560a920cd691fbb24447a593f523fa1a1c0e391732b06198c35e85e91fba2a9a91bc6c51cd53b8624a83251dc10cfe4889237194e4fbc19f81c7050a486291bc33f109643fc0e289e6a463071c4ee522f817a2c8a911d403280a1994334903ea44307dc08f8580a43b305c15b521995263c445934c2d985a3f3a6d3c40718ce07843a4871100e2368e6d18da6896f09fc65284b7070a4f0427a5153a2a607f290ac92b021d484e08b92118ca221fa4bdc1ff245525e64bc82010b2626044bd520f8b2607e41005205952e0a2450951fd96920a2451f51f986c2479696b8200a3bf086449551dd891254ea8eaca35163e2cfc54d8d8d16c947365af8a351b0a2cfa8e5cfa11f4e10247ce517987b60f743639178a393343c9cf844a9647056404845f187be0f742f88336953f2df45a28b231476363454f5007a00e10842048e6ca38f02f48dfc4dd07bd380e70185dea373393c76084111d9546de8039027082239c219fcb2d168a2c6c19f8b42a00f39dc816840b20751306868815d0981373e8038dce9d6f) (q (ReplayFast.packedGroup 6 0x1e441a846db88821b6a34ac7890d2a13d26d4c2110441369e5b1815323b22cfa6cfcb5b16ae173c5a743ff87fe1054816479f8f3e3b347574d039c76385a3cfc79f1d5d229e453833698f7340c63d434ba89e0d2ca76409b9ee637f404d8e98908718544214d8f8a3e52ea599c333066200445994d85a9f6433a6c1cc1317a20a145d24d6583b6017c0164d5d84ce48726a6cc0d28322f4268dd22b2a2a1242684d237089d33fe1a08e6899a30d2494a81f492df25bc5934a5594aa383a64ecd250401325e2a0853d0a763b7a49fc93f167919be2c1866e97db0d0c1a784b91b5d03860dd80e1011529762fa935c93fb1c145f644c38e0a29740df89fc81d706cc07580bc82c3130c7d7816094bb1c145f68a5c98ff1c940644c7b9b52367c1cf8d5c986734246b24bed838e2fb2503d16d1076281a4a5d1951295305e48b84bc97ff004400e832888bf2de422f8b86977b33448a94091843a02421dcc3b920d52a7e0d99284931b1b240fe495f86ae0f724a9c10904e121fe34286831779203636f86ac8f7b48c45a34509a56e07e49d144c7842633fc0438c96877b488c48843b98c362ffa181c0f50bf5054e0a98b8709b22d8a0a9c4d309aa2da2071c1531b55036e61284488123024406d83030772038c1de43038122036c18183b101c6087c10c8001096e21fc7b28dd51ba222040e581ba81b7038c25b80da86bf150464e8588867f32941e04091843e038c25b812101b6176c10c8001067e08042c98c170002036c7b2835f012252841e186f507aa1864087409186be37446ea8f65028a0ed4048887300ba43b225bc59b0cf10cfe07181ff06cd06f62638b87099e2dea071c0e3043e0cfc2cd84830caa06f412a83f9096e0d5c2668eb508123ada266cff71b7a3b148fb9036896f087c19f80e3090606f4244859b130e09541fc931d043e086419d90d5096e0c5626984cd09b230ca0dec21f067e166c4c3821924aa038c842818d19aa123c24484830caa11442e1833b0002247418a85dd0f7a0c0c1ab83b10b1a14244c691ab037a43fc75a8a9f07ce254a3dec21f067e166c19d845101c619542418489091e261c10c9255062a0e4c0c687bd21a212da3ded19d0f790c560c685c31c0a4ba489a931d16c20c523dec7bd0401038e07183b90726346c2cd93a90906195410f833b101a45843de8d82901b346c07184e10772120c8688393043e086419d84b798fe257c195942100f23c32071cd1b0b36261c247848909061954228821f0432170c19d925509ca31146888e05096e130c9c983f9226a005400e80e304aa2034a7081fd23aa356477a8c7a896f00042cd8e05188a195426285c306761bfc258870d062a096c52880ff04ba19249888877070a1ef419c84b6862b1c3482f895f03c61d0c37d85110b12179497b89e7147a06fc5c38b47166a3f7c18a4d1b843e0cfa156c30f1ea9022e04582ac991f0a246c240a5814a465a527c4f71191262637990428d231a446c7497783be25da251c1110945081e35d820684d30b441344137850e04da45ac88f1a990cb6291832c89d313a445a431d85d20c7240ac6e70bf11c4e23a8a4e8107077c041461b83be262219fc0db0c360ec4181835d07720804090848b01b61bd424284510b8600040e5934d1d4e48e45238ef103ee244419f91cb102a1c4c7ef81c51f124862591c5e30bca1cfa30dc121090a122c19d861b0dea049c00088d1039603ec7538a47009a369a30dc0db098a048424582190bba176c24284510b860004468907701f6138409d861b0b2607fc408906b067d186e10c85dd23f2080428491970f7914262ed8f3f048a07e400c43ef8c9644f2090c61b0242036c284887f077b0ec418183bd0aa600042ed821907de096c83a908501f22c8c0168a4b06b207fc0304a4b84024b5c1b2498da0ea399c0c6487f81b614241d883bd0c3604841c985c326363e3c5178e9d1c02292c7b1450981b6048430d898d04aa0e4c19d85db0bba087c10c8c8f0a0e142436281a310fe24ac7254c8f81b617742ed82550c3604841c9833b0dea421400092111c4624ac76a9086982f153c450498d8242036c2e1945907260cec4c64a4b80f60caa260c4c10a4644d21f7c65107dd186e06d84e31496095412d80db0242086427080ff27f20efc1dc83b507260cec00083670b26006430d8e232392421a525c0db024251642e1833b01b60e4c09083b9131b3e3c5178f429023305c92a4121843e0864090881101b617742ed85c309c611f412a83f904b603741c98001039a46b42398b4b01fe421452386dd0d8a1b1c43f801b065251cc1ab806103d6263474c8dfd1e0e01e4195498d93de0334649899918822634525938f28ca2b5a4ccc99915bd0ca619491a498ff3854a108de6984b06ac0d990c0977f377472384111c7925e603c8ee692bf3ac4756432b8076257a090c81101b600042ed85dd092a21f405782550dea048473590850656477c227432b86ae0d6c195412189c253ac1da82550bb6177424a887d0dea2efc2ed85dd092a1bd473582010b260d6c00c844f2986187c0da812112f12efe1dc81ff0655291e444818a9023036c408830306ba0d5c1de83b9000208040f581b9148e1284928801d01b207342398914948f0ee42ee85db0002125437a8e6b094249442c680d9089d24f606e893c9023) (ReplayFast.packedGroup 6 0x27ac3b98813105e42542e9862f1c5215ec00681d8999f10f46674cff89620c1a667ce8b004652da527ca4f09fd327e80a9041073e38e24feccff1ad527ae3ac876f0c1a333a0d8c2e9036100ce8228e4f006635da137c26f0ecd20062f4822a8eb736743d48013002a3aaa2e3c089017a0e321cdc5c720220e5c7e7839b1d8e1d6c8188da506760d5c400817f1ce520066df8ff900a6151c6628f708eb70e6c81f817f083639ca1cdd011073640da11ac0cf0c1a08d2383d4d513d518f60bc86db1309171e7a98e34865b14bc19645318a6238fa28ec547200113262dc944286532004909427781fa09da00fc01f0651064e26a8192847b044c76c415f82be08f2261c4c301cb13dc4fe408b81ca022a254d3050fe6441489084c926121fe441386ed251e1c1c95290950b8e17a4300853b107607542af875b214202dc1908cdf05aa139c3fd88070c7a1f1c9018e2b0fca12a4176851c8947128c936490381fa240a134c29b04d130d68738c34881f0e9420746d384ce1b4a29ac2d7193d0cb629a832c89d31b8c274432980220ca2523c267148d23de96b88f69caf15ac7d84e559faa4bba6fccde1284237e2728c7f3220a1ffc16a87290456040c9064e3f8c9221da0e1c4df059223620c9c1c308d6064a6edc2670396291a450c599114132c67638cb11d712efe5df8ddb1cee102c71f4ddb881210846ed4d6d881235b2655ce551956395c2058ed0995710242108e508be741c429b81f9049507760ee92790c2a32aa17fc1c505fd16be2d785f28ae7112c22485730669411601a803f1ad528365068c0b0de22f3a821c21d04b5308682186ef0dca3082821cbdb0dc22f7a811c0771c3d40061cf8cf083cf079c3e04fff80a600d46ee81e510b247dc47781bf0e821b9c64d94ae9f0311fca3d47919ac21e4471a4dc59ffe37141a390449ef34e4468283e30d9a53026dacff1068e36d27a9c39f202112e625c904b068e40026a4c54f188a1672644cc890846352230dd0cf0c3648aa684c8651a113d3e1a68db898373d3c60d8f809e9f3d3c7bc840d1ea53d3e83984091e9d406e9c690089e8f05fc286494f82fe253c67d8cd59a921074699494f9e8e253c0038cd49e8f06e40f58201036a1b2c0d386d5000e34b428781471e32431c8434f41a0363d1c7a086a51e891d363a68cdea03f0b2c5a6500992222cac1428b4c929707e48354167800244ea0a1c1cb1296059c0a18fdd839600041649157229202a4434494b9296059c07e908105920ad24a5c1cb02ce03ec106893d8002220a15ac15b127a0ac20b3c15b05ae0004246848702ce3f7407a80fb132e02f415a818120320ab41fc91c309c90ad60008fdd01ea056c16b899701f602f407e81cb059240142fd95152012252c367880901420ad2804c6c3042e0ada4a5c2c91296085c7134fdd83960b248ab815b0312059c24694c709c9059e0e5800102ce3f743a780ab22ad401e73484111ff93f760b382c92515059e247815b05ae072c000813b01ea03ec4cb80bd02ce05fc7ee8dd31232015c107821907223f8678c82009fbb000416492550d1a261a0b3c1cb247105960b381651dbd3f1e79e8fa30cc63e9a7e0c4d9280d1d8e09289188b0f02dc2c387629f6702448d74eaf9d5e2f1a7d7c6ef059e0a1431c928709493e2623e8f6c9eef024c90d4f69a2c61d2438d803b258d35568838d5497cf2f9c2234f63852618523b0c7611a49334e01d90a90a32466a657c54b22310f466648caf19ce4a7c1e88cd29eaf15447aac359297533ce3ef819f19e610da477c54125c60d1c4774f518a820d1c0298ddc9e9301e438c809e8ebf1d7c3c682c09e3b169c2d28f1c9e87529c6734a5b88a2296c8434f3f923a4522700cb3f1c0228d278fcfa9210a09fa4c8c99104413c2e3248fa9210a0f02783c44b1deb099c45d817a9ddf052470f4eeda26e1252773c3c70c2a0882770cc970a8e40f276fc02d03ee093a76cc0f524c53b565a38b2d0f7a2d144898b429d9f02bc9584ecd95124f8a5f5c54717d53ade184830b0a3e3eca757c9fb15a62f745ed87e714ad185e133861699e300ec6784ea7a5524824a6d4e478bce391a5facbf5216121c607f804a8da30bb443841a58da2069274ec2f908da0d52735c66f09490dae1b591869ccb080c0f582249ca71fe40ce91829c97070423286370512332a3f3c0b70bd222aa192c6e10b9e46420d2c47d064a521c0d283e08fb306fc03684790dd60a24a468f7c846302e485382310e3d066e31b868307ce49ac3ec87db0fce20140cd916a9c8f02e40df8289277627fea1c879b0e4a1f3499d80c88da30c9436386d108fa27fa721d49528f938f660492fd179938ee2db8f489c53169c1054e1f807a47fc8f84e17a8261dfa683cd0717b2070453b4d078392341a707c54b22fd380e7038f5707323da24b4c64712d109ae84d826a9c030a0c58f4ceb9fa23ef41cd8fcc99af0e84abb4c9da52a3272283c4df0a0d30ae0dc8ceb19ba335a5fdcbfb08ce30aa6eec03524f5374e07d80f503ba00b4444908a9b8f060498d491f923e24aa6d9d2d7221607f2681c2d3059e2e4225cc4b91b8d2fd69518d031c3d110e6b2844317e936be6d78343069e36ca6e8c3991ddd36be80483451ba515be8e2945523f50f562b783d49b57401c8db4791868e38821a8c5831752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127e0a0848b0396120436d849f0a06137c0d48af107123f7448346db8712450a25fc6cf2a420f7a24fc1cb0a1a1b0c1c4814109161204257813f125e450c08a9341262e4c64294852b0be21b6c25f90f287130504245848d095e072c07e813b249e0e240b6816902b605ac0ae8b5329fa497c7d34389895e0504245924f01f603d407e8481091a072c0008923017a127c26f818102fe15cc1c4898310e62f2c044925511d643ec52a8d4925fd2956a4e8ef91c21260e2b9801b122a0e2c4c190fb29fa4fcc5a749839a9208021c4c141093e05fc07a80fb0002248c05e84af0916493c246848101fa072c26f83891306352497f949d21b9260e87d897291d7497c4c18b4e893f072c0a08481091623ac294894f000212bc07a80fb1246127c24680fd249e04ec28694e30d864bfc25f8b4f14aa2d4e424861d06f52956181820091d700042578141090203d407d8923093e123407e848b249e072c2e388eb0a1a1b144b9837b02fa087c1818fa9042e3e1469b80a12012256c7204973a9fa2d3c88489ff27e523ae2578141091603d407d892303961204295894f0002171c29184af0282122c92780fd091a072c28685df18921b1497f8b4f21f634dc1818fa91639127e89a84c10a5e171a1f7c011003623aa0a0c14507de0502226cde9093e0e7c1d284031f7d050664081412a7e1132396c1c528c1113600081410152028c4b94141a24e12bc0a081cb01f652840b6844d0e5a0504257809104422d2c1838a55067645ec6e5472d828212bc048822116960c1c39687a9041a43ec92f47a981f6072c49e472d8396050425794a102da03ec226c7a90a3e11349678200889b1cb443743ef830252820a0d4a109be113408c814107dd1136257844d249e2d4c0e58c71028d11365a98c750396137c22684af21a644a408a8cd106160c2495d952b0a3e253c5f69003068a37225a9d45318ea3204488845716a5320607e8c8098eb31d40a24c81a1a6045489481cb0596059c0c24c7598ea03f4840945318d131d625781cb18ea05b49278c8113fe0d22640c4af18ea493c0fa4c758396137c22684af225231d463890d298eb0c2495d952b0a3e253c6e24c71822a3342634cb1d1ed915ce0d48332889b43448d988fa87df1134ab983ef27c1050608c80010396434c0a080f501f605b402c80bd165215cc295913c98bb06743c54c5b891e0d944b2d08123c90fc601683f112c9314e2a3919903c931462a385431d4518f68918e771ada35ba005c00b0c79311e0058f269857002c733476380161d8a48cc00b12312f9e0058be69833002c71d48a78016229a221c00b08852f2e0058dd28db7002c36d469580161a520a0c00b0281038600580e08c3b002c30e44c78016131a5b3c00b1bad240e005890296b3002c876490d801624324c2c00b13092ca6005908895e3002c5e5490b8016242a540c00b1e1d27fe0058f5a932f002c7544171801605c22dbc00b0b6d253e0058c189247002c4cb49158016248a0dbc00b036d06a600581a89203002c48045d58016175247fc00b11fd23ee00588fa8c33002c30c48f3801623ca437c00b10dd238e00590ac8f57002c3d5478980161e2227ac00b09e906ee00581ba9153238c2378455150121ae1a793488ccf002c0b48cc702e606a220fc41f0ccd2186005891904251e2e0df8b588eb707142f380b913fe1292329c65327951d367b7903b099a198c81b470b8016072c48a46d9a9b20152120c015048209f236acaaf27022bc2193c327237d106620b84191ced1b2e01f878a872b335c80983952071199e20e8e768c2315443d4453f837e45dc921450f85aa44aa16cc55f0e9906e63858956801706e40f5800b04010b5e03d85a5244906bea5d85232531069e5b388a8801732842878547034e06bc16c803b22c61d24395871b0a7e4aec1c982d70076027c678800b19c2321c68a8c5085af0e4c16b8615255232f216cc2d918e914fe0d38f19035d143e65082d9034e06bc6298c751a8200d437f81e11a3a1d2438d94df254234ca16cc1af0aa2069c69e41b58a8e443a0d3c1a7035e06d436a8b2906b20d742cd844d1a5a3d9484341a78d9606bc0d3850f06ba2ca2119c3af0eb507b629f91e8835f2ca4650894f18ea06bc62940f3819e03ca0d7ccfb0db208cc0d7942118e20cec696886119aa199c644843d01be3a2c72b41af835e06e467d854d03da0b5c17c910f024e0b6466c8ce901223be216cc2d9145a166c948423383da184467d41af99f607b44a7823310d60cec1d291630e8a205c3a387810e921c6c2a681af000601b461591f0835f069c0d781848c23095495c861098570b5c30a807500f6084c676859f0a5e538c88b8ca90caa30aa119c5c303da253c11041ed99f632842a6804303da07943a4871b18ba316c4a7821518ea0e946348c4719f6153402181e50e920e9438d87410ede426c1198c81196d08ce0dc825f248a145c119800b065532061d2852c988f14b46234c698a9a010c0f28749074a1c6c2968cb498bb08746a04c5b85ae0b64128923493d710f4a6441ed83da33ec62e8c8083db087467d81ed129e27ac62d82151979316e2a681e90e921c6c29649eb8a9a06e463483a518b6324402882f91989253e049894f03d920be3318cc88ee7120c1b245d3817a0f72006c6a70a86183414a85a7265a) (ReplayFast.packedGroup 6 0x2e06f90cb0a3e43348e890c302e2002c04081b3017e03ac3b99133003a24349d483da81d7060c10b8d4f02de137c0bc817f125e4acc24a940b10de080205fc1b309be05fc68286cd089e261c7764081808e037c00580810306085c6a7816f09be05fc86585270a42433426290c3012605c417b845106d254841c6823307b202fc075823504b6092464184950caa219c36e912f24be0eac7ef4235810206cc846400b81be432c2938047130a002c04288690469002e06f818302fe43340bc82171a9e261412d8a810016137c8658527171a474419d90c302e20dcc11e8115227d0dce01991b91dea125432a912f1d6a497c8039367071108d606f8985008e137c86585270a42430c0b88085071a21941f093a90929079e7d28f351e4639d482082352025037e0f391670a4e148c861817123a2011c0be821701460dcc89a80df090a10fc928825510ee24aa1b9c15d263a305c36686c30d9e495c5ff8873198e0dcc5ca41e782e2086c86194d504b6079a1b9c655066f054c26641e782a61d320b8c357235e079c0b8902b06ae54aa0f3c357087a3ada0b8c6cb06ae54ac184851f0616004419b843d1d820d5c8e8952b257a16b41e683090a3e0c2c0088337087a40b49a0924f1ab238bc0f3900b278a05c46d541e786e61f043a581e70fe239ea365c3570612147c1858011066e10f4a95902d06ae54ac184851f0616004419b843d1f3a0d5ca95924f0612147c1858011066e10f4736835723a254ac184851f0616004419b843d1d821a9c00985210a72170c3658293240d34b63ef88069a4f09440504d1f8aa23b3a1ffc3ff204e100c81d48eb8d4a3e82346c68d0ba912d647592ff0db60c2c1848d9d096a005429193929a3b28fc2e78a42984f121c8994a7f94fe11c4613494b8002147c294894a807b116417e4037807a00dc0218d5a8c3748ac0fc861a9a2b40e4353903a9a1b459ca2c908694eb29d417e8a7299fb042c9ba4c4185fa2d124ccc99918824b02118c10b037e01b4118413988c6042c0e082830c823ed43cb87310fb6560409c45cb8b96171496f4cfb845e5312679c1c72ae933b6048822094ab295444c4ceb838a215a674c17f16ce43f42604ce18dd61cb266ccd972851335e27a888f132d12fe0d984be823b431408e4cd5806a50ba669cfa51d4a38347b48f949993095c16388fe998b1c54963440b8812102c73b4395872a33aa257c057095d32fe06e85fa865321f41948496997b0e741d38db687070e0c1e34c5596c2315265bc45128822a2265ad0912905143e008801b127a1ff218fc31f0a1d32ce18f8e5083370c7c0cd4ca9863e3eba651c31f19e5297618f8a5c84d30c7c1344ca1863e43aa648c31f2415322e18f90bc99130c7ca864c87863e4bc2640c31f2519201618f88048e6f0c7c39b419f863e067a380c31f0e011ca618f87288d830c7c3604855863e2152403c31f100d200e18f880298ef25dc13e4c758396450c0c34c7181f61c2a62acc6b1f362d8a090c1210935045e08b870a9767389c77c47af8cea261c3248ee30495142e00080df008a00b427681cd02fe142c33386c5273900ae141802a89db05043fe437789be05740e68186863f0ddc6a58c77063e13b467e84230f5d13b66a5837718ee0c7c02383bb21960c2c2a88ca31a761ebc276841b1a5e0d5c62a8f431a191ebe0bf8c8a863f34d418f8d431a961a941bb8c77083a10542108cfd1a5e322c6518c55000e34ec01a8bb3249e0cec1ab8d0d259652fc3d74bb3806a0e4c1d98d1f0b4a314a1bbc31f1a96350c1bb8d3519462ecc2108c8a97671054697841d19fa31d46938bb31a1a06be1ab81ae9767107467e8bb3082a34ba5d9c4ed000e34ec7a18c5486ef352c18f8d4318ea349c6388d2f1946320467e83a50846322c06f8bb31a3e3a2c21e8d0d06ee5082640cc751a4e08cc5d98d1e98e331c463a8d270466320468f4c75881a33f46408d1f081234d463a84031a5d31d61d78c74990313b45a98ca298eb4af469d952b18aa328c19d835725c64b746864c478cc6334a5f6c61916ce44f421f84b309e90dde1a08c54863f087c63b8d4b043e2fb404891af18e2352c6238091235e328ca5a8741043233f485c86f9081a32fc6978d2706ee347c6678d0d063e3152638c41719f9311e0488d4b235e34d420e8cfc97db0e4c10c8c77197e328c01d8d53296900a623f86f300511a4e349925c89d700f42a28cb2863f13b4275805306820c7a5d9c4ed16a70dcca5987c084df09bc41d44e78bd202dc2e285cb09ce4c24190916500621fcc88287852242200464292a900a24a3438a8d87040d2bc63428bb2841f0244107822094ab16f42ea49738e9e2a02257c05b03ee03821fbce95074a3a821c4c39b207905061c48141091612340e583f718921d5c52a84af24b624bc6238256895f0504246848b07ee12041c481cb095e4aec578914312e52bc652a838903960504245848d07ee1d5c25794e300ca4aeca79901b289d0fde1c483f709be535410d939a87ef0fdc1c4821d043e23421fbc3f714ab072c1c4849f800202a40518869027d0fde09384af02821234240848b0712127c1fb88eb11a20b2ca4e94f3169d260e76094211f910fde185952b002a0fdc8dc8db920523d447f948eba5fe1b6c973830a8db74bfca95936c893f127c0d98389226d)) (q (ReplayFast.packedGroup 6 0x28b40018049008a17a407186ef1cf21a6c7a586d10af208040f581f905ea51a415d8feb0b86056c2aa8b8907b11b467a58f8f29fd1a6e37785e9039a138c91c8feb178a1e4c882883b03d6080491585790da1038e07d91130bd24fd405b8003009201140718579040207ac400876b220a1fec410869b09c60f2c8d685c30dba17fa34dd33729063d2a071c0fb145a4fd488980030092011434d81cd09c648e407186d1a30a2d2c36840e3a456433c0ff906301c51b4627190d101c607fca318f1e8d374cdca7f8f4a847f07342719004800701240228003047e15e40ff887101f64fd4516911324561a5434d82c902b62e240328221040642ec8b88c2e8d3717a416a869b14b224443738b4d165a2d0c31486850c6e321a34dc1c51c2e39e47f54695969239e451f468181223522294c96f1691149619d8cd089bb080c29243db844233b4a494337952e4fc4488423f847e000c00b8013002203ec6638686847f03ec19b800300920114438823f09ba0f6c048884319d913760018045009208040f5833710e2131434a8b4b09ba1a042944695a7ea444c05b84c31e96293c3f9910510020894543820319da060a294c049008a137404890fa89bb01241ed423f800601140248201047e0cdc43881f902b62e241ec855501220f6e7f782f9185a24421ecc017002a004429b85f312fd0cde00b80130022331c19b40d185c2464c068433780060cdc07d8686866f087402480450302212211fc00310ce03ec51640038022000c11f820103fa191419b86f30ce90cde00880170026331c001823f07b2195410092d7066d0f66008820103fa14ac294851f0092011400985df09ca21c40c080a11df6481a11fc69b0ce619c4485859b07b607fc4a4869b0ce219cc2cb85910af2000c32a8049008a00bc00b80150026052434a884921f616ec36894f302da16dc66b81e109ba4ca42f083d90e8218147f689232152130c0c0823f2a7222d40bc469580060124022887101f638021edc69b091a19c433980030092011400988671c02495c485899721f508fe12a82210e06132411f84dc80071a6c02280130022192400181ff0b2e166c339895d2456545484b81a30366124c286818124ae242c4cb82210be2132434a40038c92000c33a43d7842a452a1b7c5cf0dc2324a001c20103f2097434d84510caa0124022802f00221b7436186f310ce21a438280fb000602441b085550e0e0dbc42490fb030234440bb83d710ca33b21b7cb632832011400b801500220aec92f9069041e17ca001c70d08a20dbc5a78b6325fe4dac9bc941905de074c00182bb24be3fb40c183db15350dbe38681eb08a2054c1b792ff26d6442418982ef03a607847f687410e8e1e04147890517062e1c55089e70b9e324a482c4ff0fee1ecc48288b513da01b41a94905830627a245ac8ad0c4e2c8a1b7cb5b15322d5c1b78b548e0b03ec382486990d203ec2614869967e2a5c5a68b4906de2d1a432c615120a547a429c59b06cd1a6e00b8013002212dc33c81ff10ca331c024801101f654ec7008b6324561a6c4294865808a012433c85970b2215e400b886701f654ec0a98865030205b4272886921e235f4a798133082e34747e848698b86086470292b51aba22d460e953913b245cc7594867802e004c0088cc690cb212495a837a90a7334471147c1967a2d5c70b8a988f571bcc4c7477d88fe49d23b9d1d913ce2e0c0198aa08ebb00c401d8d768ba700042e9474b8e9642746bb474b806a00ec6b04037806e319c6ba80311bc502369d491a4805b02f4016808d07bd1cfe762803b1c651cf62ae81ec87c707141f1408d811a06ea383c33509060ce2375ce1b09323db2368d0fb1092546c60c46cb86b627aa347c3ab0e7d1a2e24e92c885af0bac16b43e38dca214c872432f90ca00b405e832f12ea0f8a340c30719d9194e1af8ea48c670d3c49042d7806214ec16b40058266199412f828f0efa1e0c3b78711000a4b42312c39325510bb694c852b05da4a5c02c8b588b5b198c9b3458f8ab2156c64845278ad60bb2266c7370ed208a2148d3cb0ca60a42255c9af13f20a0c4f8445ba5ae0d82205c4830cf10f6e0869482875718cc34086230dbe200c98a438d930e1a3c345858e87172d847b743899e263f0a1b9cddd0a9631447c142ed86b64d0211ec47f095508d62cd8dfa83cf295c53c89b12a0e29c2020c0431acd00fe020803f266500960128ce507165124a9b81ba8307071c5c58b57154628fc9bb80b721221e2a0bccb5513ce2a845c38b83147a02dc85190d70f1505be4ee8b49152e53fc5a340eb8eba1eaa06fca8508b62a2a068c6eb0dca30e2060c2d50bd2322a019c1c51c2d00361cd905c8017086c00590c304b603e42fd8200801700cc00591d12186011c0b892b10a4243cc00681730e9a2d8424584ed22f224740608c2a801b002c958852121e6148c95f803323a2430c10d80d10e0e4fe40de821703ce39c47d0903720763c840068f3281a300cc6d54081881641442108e7a8067060c0bf800b219614848798539219a2e348e890c302e200cc10b84e50e0e46e40e981e50e821d243a580811482034420890291d6a402c7f98f1d0c4a0bac2ae873c81a339cc7368e5b1cd2157436840819cee370c7fe902d00a6020205fd38d1ee9020617680d10822003c80a807f1e49) (ReplayFast.packedGroup 6 0x187c0a18b89056a312410c80a107224062187c1bb0d3641d426281cb000203d407d80bd028206cc48c82210a9e26046ea8451061e35242728c45111e1752187c1ff01f651dc2a781bb0366072c48c869b0af203f40a080010702176c83582b50c3e17da0ddc69b0c7a03eca3b80fd0282072c49181bb11c6192c49e850f13fe028c6ed8385061e0e4c4708e22861f00045a7830f21f60864440430f92760c3c1104385a64e0f741c284e48d3708740be8181057603eca3b80fd02820f2c4248da68c97248c47189ff03e918f60ac80fb03960004325863d1105192e0ae816b02da03f40a081bd1f4118f60ae815b01fa11440a081bd0c3f15e47ef867d02de13e43fc88270c3e0af45c59281154d187e59b9281152917de0de877302dd0d56036878b0f720d52196c45919f908c62318230822b045409f42418a7a20ba0d8c1d50361010e325832c8047010c66a401f8046090200ec01d003d0ac692a815b0c3e0ac22f9c1db0be50ef633c83bc8a7f203c86d416583be05920cdc4cf033512e60ef8ede8887076c221434b87260d2a25ac5f714b911566d78dce87b3099c40843098d1a2e8c2ea42fb967a277c8c58b5485eb07443f488210126487a12cc5cf09b2083e731943a83f3135c9ee41e78bd2035a0c2c06d2b1a067429f418394fa295c0c182bd14a6287415d818501ca341c53b8a791136227c88e810d1361061653e80e509aa29da0c1c0e5136229f452b8a7709aa462a072ca57136228d453c8a1d0bd20b3c0e680e514ca29f4370889d059606145298685057a0db43b287930406200c6768631012602a4051887703ce29240d28182830b0b2c44e815b12361a44450820f19da061410681f9198d083e44e815b0d22246c45082cb042e057c89f81f9922a0802072ca571362071453c8a7d0dc228742f480e51c2e180415d82bd105620845298725220a056c8f1883b22422e2404981eb04060804032822081cb26c450e80b714ae071453c85790b0629ec4c48a7308aa083c06587210e3e423c3ed91050f3244848c980e504060aec0fc8d4f14ea2922107c57914f2160c53d898914e6115450e85e913620d1c1078a4923821f741008769244d083e50e8a791362295c43381f994fa0af451a88e514a5064669c81911251060e3208a7281cb295c529836d14f9038e029927c810302042cd80e5010219e4a0d80e302e21224241800b130e13946888c4d009203e48b38181011a148c9c9830f19d9039604086790912120c0b8800b130e038c19d86550306148c0fc865b263a44d407241f99d8a40dc39f93671fed060e04086790906038c8b380e584ae0fe46d540e381c6012430880e301ca049c2c68049010219e44c384510912494496980d929c238046358c55098a4c72072c0e30092020451a848f0c2219e2071c081167e038ca8b8a3481c7020407181830cf203940058d5883070d7414840e58676195433c81711b5a35dc9b38dbe81c7020432a829108a205c41ae848916c647cc0958e4f05f639ca040d2bb01c6261c040924f02e21144184830b0a46005407281831a0e07e412d8b6916c62d946d3937724be1fcc92a910504062a6c89089e083f30aec1658da68307309c36d40e5969e2fc4228825b05762fdc8ad8bc68103038c9278171001611fc379830925760c2c33a85232752261c00a86490102141425a8b4f19920962040c0e308fe0c2c00a83090a4644cc95d86f30cea1924a95848d0016493c0b88cab01ca12e49be8a35177e18f4040806d1c5903969be8b4e81c74aec33c402f8a96151c8204027919e3baa00bc027154e270400180fb008a012400b80e30306083c0138a130dda0bc43ff879d005e0aec17a828306da2a4c54a815b1712039410081f907b217742aa42f5804e2a5a072c1ff1132090c84b402fa31e2a5a013c0450092000c07d80e30306083c37680e5072617a417a802f0d3602dc43380270e0a032c099889509aa139cac1469b8d36158c4d6469ba4a6277217ac9ed09ee02dc013845110a64c320cbc0b7004d00be022800301f6038c0c1820f01ca19541c980ed005e067405b85e905aa1bb44d382f109aa11ac3fb87fb20a64bdc398869d0d4e04d440395090ab61e82017c045000603ec07181830bd2083c37680e50caa0e4c076802f0e0a1a6c19d884305ea269c4ec930f0eee192465984d51e2250940cb86a70afa1c4c3d095089087277423380268d37011400180fb01c6060c10786ed0e0a0aec07288430d36032c0138133112622547f5886589aa04348b24027a9fe520c2bc80270fe51a6e4d6869b13f1210e022800301f6038c0c1820f0dda1c1415d80e5072600bc17a89df134e1a6e34d918d05e10bd615e82bb0dda24c4065870702663fac446888b021a0bd2383d4831e221fcc64291ee841f000c07182a3170e1c1c0228049000603ec07181831086219443382bd0dde02dc38288690f160aec5d58b55166a02442cd920f041e056c100855507b121a615d8feb047e28f2433c0b7038a1bbc5e28e170f2615e4013d105004e0802432c2a31541210e00180e30546279a383c00301c60a8c5a347058bd21c7c39291051056200430086d183d6225a0c1cb49147e2e2c55189e9016e0a8c5c19253032611ac15d87f3220a060c34dc59b19da399410042f589aa13fa071c0fb0d2a03ec88993f5016e))) (q (q (ReplayFast.packedGroup 6 0x146e2a8835928b510d603088d083af1bbc2c48283086a1e645e2810b038a0b3c05b8737052e075a21ac0b70dde423c3b488270f161c24400928f0efe173416c41d78b1218d421a87d70e42075a21ac5890dde1f6c0eb908f0e4a1e64415864b1789075e16781c5016e042c31a870100fa441440087c703ae0a0c3c591e30e12025c09980630c7e49143aa8751212a082c892851b230e003c72a80d3086918fe31f8565087118f62e7863c8c970b3c0e280b7021618d4380807d0dde4a3c0e8863d8ebe38a231ac6ef0e3e1e4c41091e3178a4a3c0e8875f2549162605b86ef0bd20714252943924921cb47be80690f2e1e4c2e6806d0ef64414400855f05b21624916880b04d2206a30fc793220a1b4441d434f9b363e8c1a78f9e8bef024405383c68bdf31241c28f0887ff18841ff45d980c205122bec65d0ab6333211cc0a9014608e2278c06109e114a668c836c8a1f458c971903c89f313148eb44dd8dda1372273c70523c513763828930898344147bb822881cb050407244ad8bce1bb491e44a38a3a40421ffc43d29624a5a1f7cee91f15092652882488667421c7b6433186620ccc29594b0870b15aca4943818ad2524a1bec0dd00c24942102c68504090dce3ed832c8673138435c4327864e382219bc2870bb10356916843101aa128a190c0610396062218bc0611e5d0c3e0a0934d168d0c0e41c880485730184a8b427780c231d2121c5e90ed2209c89084dd283908b6577924917a1084e2cd8f18822f0ffc72440fd80020fba07dc4c11de103d682090151d96147471c4061822e050c0308213091e121c07a80fb01fa05040008b87169a2cec5538b5b16f21bc40e4863512262dc45c080bd02ba248a030c22d022e084c22880610dc6050c07e8141283227743de88f1165a2a5c5a484d50d0a3c440fc84e6845b045c0a18213091e1144030865501fa135477c86e301da05040dd84f90ff2423c413822d057a27743de8a9702de02dc78881d10afa0c8435387a1141508b659689db152a0724498870903a200c438341bb96920af459b4061822e01840dd84510cf106ee0a080fd168e1b9408b81431fbe2cd44f380f501f600040dd9515164a084c247848716aa2dcc18b8b8316f617bc0ae8b6d017a248a109c11700c219e20ddc0fd022e050c0a08fdf168e07ac0a080fd13ce2a8405b8bc50f2644144008b82822f03d407d80fd0282072c000837d037607ac13b821308a20c0c5d6830f045a2d544f38b4715424e34a0f8b730c6e210465381f7022e22244398bcb017a02245b68c8d0cfe1a0c3428b7b166a0ae41219392845b11440f580fd02820cdc4ee87bd152e4e3426a9377016e2dfc45787f3057619fc35e86830d0a44145a28b2d045a0574552433788a203f40e48337271a135439186bb115d0cde0e4845103d603d407d80fd00020a1419b81ad017a015c4ce8339271a13547098b7f115e276c15d8b38867307249c684d51c264ddc5bf88af0fe60aec33f86bd220a495441d8a94866f04ec22880fb01fa05040e5800112461c2c3a7815d03ee2c640de84ac861f05041818bad042604ec22881bb03d603d407d80fd00022e1c5a6830f017a47cc38581f720110c0e07e89108427084c03081cb22060d941c04277860609dc109837d0b8603f4093938d1ebe366402983731d450c0e07e8b4d01fa05045c3830308d209dc8f9430384ee0df40a081cb18262fbc61b941f1862114c8f94277837607ac07e80f501f605040008277210207dc2288117017a0c0c5c388c9061f2dc44f6850f154d0c0e0dd827721020c0c1be8141061e0cdc46480fd271a00040fb887301f6045c044830308a2170c64f800103ee21cc03a806101da0ce41c2450fa12649ba1c2c4d508561f543fb84f88673170c76d8e1e866f000407a80fb04ee06ec0fb8117017a07ac1be80fd0282072c4f3891116aa2db45a38aa1175a507c2f6916d059e2dcc88287690c6e1e4c360869d17890c3e07e938d1c7109de109837d01fa0184076814103962c749f78ca7283e071c46488e720124e3426a950905ee0d82109c0610396084ca0f833684270e041c2813b0a1e252c1878213229a46c419c864d00b209da187c0f501f6000402f830f20d9143e96b81ba8723497c6d3438580c225921c0c37d01fa05042488bfb210231a21bec06106760df419bc2011a4a046419b437d867603f4030814106fa12445fd908108aa406c7b6437d86760df4a5d85210a3e493c07d946b00c208040e58303070221bc0b5815902b6481a1c0c11901ea03f400081f71b0a21cc86484e124510df603092fe866f03d407d800100be527c187c0bd18e106ee10080618376072ca0f806101fa42040a0859b0af2239c7b693ef194e0cdca7f8528856b0df41e24061827606ec0ff8061042703d407d8001017a160438540618376166c07e8091000e0cec030818102fa461442494fd1d0101860dd859b0276001c24282b503fe0d6c2cc85930282072c67686f5099224645e58b6700c206b483a86d3042647b430a85b51a150ad607e8141000205fc05786f519d2054c86a41bb81ea03f40a0869b037605fc05785fb061e114468d821702a60ad430f8fa0861f06ec05187a8837703ec0e5830f127a06ec000830f10e6015c07a863d0d3641d426280fb017a0504a3b857901fa114468d816f0ee6) (ReplayFast.packedGroup 6 0x36046c58dad1aee358412f803b12ae30fc3f541b98372427c14d8e991d0e3a4463680048537152c0f287490e220a6c7728ddf1de50a6e2a581e50e8e1e043a487110e821be414d81331bbe3374796429b8a960d147ac910f08b2437a0dcc6651dca364c1a28f591d32427c3f5854b0e82443c37c933482fb15447ba8dc31e023cdc84f825f02fa195428d8ffd0372377a0bec13319ba1e0c38894bb06764b4206dc061053605f40c080490b1a001c10e821500024c6c10985510a36421c4bd895101b62f9c5168383070e0e2a14dc58d000e012477f8f6d204a40d46dd8ec3195e1d043b787bf1e2d0a5622f8a42851b1ddc2c641f39b82336c6cd40f381e63c340f98fbd0c2a0a4c14682091fa23ab40798f0d042e38548b187470f1a08541608f86851b03cc7868215041209ae7e88f870d4e3f4a0f9c2091fa23ab40798f0d042e147470a41f185ba1e5c41c866c836b0abc1558254804f3f4c75680270caa03cc78682150432085c7c38fd11c2a00dc35390a90a32182c8cd8fc9072643ec67f8848804f009c2b68eeb1b4215ac7db852b1d5a00d41048fd11fa603cc7868215042e32ec7c387410e8e1a9c84d881f0f1a255c12e8f4d03e209ac14280bb857e0922013cead1fa636841048fd101e63c3410a8f8722361d1c3c6881f0e82426c3538217006a15e467c802703fe16647a68eeb03e202ec5f585130a2a43ec9228615050a0afa05dc6652136152c0da85e9017619641a886090b4606c20f8cfd31fa23e1c3538ead0a962444854943104aa14647e48c5327f243ec25888488177014401a854b017649f48548bcf0a2e310a0dac051006a152c63e81f303e2145c2b0862f0cca0a1c1a881b4817717a43838821220a089c8908cc0804f3ab46d0803504123f447e980f303a633e42ce81ff06763bac0288f4d208e312c93e8caf037e3f2c094874106b61be484d8fb7004e159494e92ef03e6098c8fd80bb0ed6328c63f420981e6086478640f381e63f44104821d1f0d08260798fd10412087c70a42099d5a3f4c2a580f3007601e4a5a87410e921d1c3a187590e36207c37d82091c8a449428a85190b520a347e78c2d0c5e161437086a90bfe20ac3e283a9013d0a367568fd3296a1d043ac82091c8a167c3a4871b007603cc7e8862500c908267568fd3296a1d2438d803b01e63f447a682951e560244104828d0caa30b4a49862518890a360488293296a1d0c37d87470f02207c3a4871b00f200ec2a582bb01324aa41c98e0504920974146828f057a30443178b1508de145c05b858506a9082614a8f2b05320a4c7568fd3296a1d1c3c0881f0e821d6403c854b01e63f447a682bb19f20a6c702824904ba0b6c2d98065185a0a3414f85e90bc6082216dcead1fa652d4149829b05760a5479580f31fa23814124825d05321d1c3c0881f0e821d642a58f4d19f23ef441485e90cb20a3414fc65905b60af464886070c5d0a6e7568fd3296a1d2438d8079193103ce6d0829b1c2a0a7c0798ead006a151c0f287470f1a3f4c35382c085373ab401a80f30a8e32e2122c25d26fa063a079c29301e638542e6824505363f24959906285373f4c2088e60848b3f4c7568f4d0b9a0a4c2d3854703a633e406e8245246a4adc12782511fda18147c382990d4e165470787410e8a205c14d94a4848b17340798e15008a0a4c2d3839525f2028c12243959fa63ab42ca8745102e01140ef85c304a23e1c88b817f1f9a0e5420480851f9231643bb45cd81e638547958295053f086c7c3429b96461962079cfd30b9a3cac0798e611d5a00ec04985a70a8e170c67c8f4d03ca44543a087470e8a42e440f8817053e3f340c08f8705321a9ca5285e90cb250c414d8fc88cb3196432f86631915173675692a71f0e03cc730803b0a8e07943a28817053e06047e6429baa524fe47de90fb0d1503ce75682030b4e01e488a87bb0fe21d1440b829f1f9a1d0c37d87490e361d0437c803b0126151c2e1809908224aa47e4839321ea43ec0798beb016e3e1c80f86ef038a385c5e2879b0f261c943e691050196480440085cd19ce3f2c6678fb681e73ab414991150fe21d1440b829f1f9a080c03c87bb1f0e151c04c803b0e921cac2088fc90e364aa41c980930b8643ec25880b70e821dbc0768cf90d3e0b2c8318f2b019e0a6c97980f3021206fc20c938d0e021ca427287930fda11fc1708be48f77024c2e182bb044118f603c863d19091ee621a8a3e826307040848130873f3afc76b839f1bd51eb68d090e48f5331e42a7952f29d91e8649382008eef0fe412a4419aa9a10647e9841b1cc105e65c1915902f11dd668e818289cf1bbc05b84e687ef0fdc6f0475f9c423fec1cf8ff08e7f067c3b58800856b173c26b9172814f029c15a473785960882260c0b70f5a1cb426087928e47228c4544345868a3d62389c9bf141e11dc508470b8a061bd236dc5e70db500fe01f8e4c8e0f17a436dc6e70c0109ae6d08ead1dd63cac01a825f04d6009a369c42313f9128627084a08d7302bc11046b78126090a34dc5970cf1193603081cb0ead192e03091268c7f071c3bb8e530e2502b607f80ac8c6b1adc35e86008c6740fc8148409206d162618685532542162206fc7bb01be1dd44a3458d80c21632198c43d06611736330863288331064aa641ed8abe07b22c4d4bb0319)) (q (ReplayFast.packedGroup 6 0x45c7d2400980f603640798147001205f49758ec920663e940bf8e37208215040f487430df600ec69f833b0d421a643308ccd0b1e1442004c0f301b201ec0a3817502fa15e40f9817f02ca14ec97584c5067603d4093800919de264c7068ea51f4e00c48b18ddd00e61a5c34f8ccd0e921d0c02780c50ab2156c3f186fb1006201428887f30fb644748cf847a801315e429d86a71d9638e401a850f1bba1d243a180090e361bec2bc92230a22173c04f40f5a5d605f42bc81f302fe05d419d80f5075e08cc0fe86a71d9638e428787430df619e49118f750a22173c83741fd9f4e100c7ce40f581ea1a9c7068f950a3a3a920f9d2eb03e505f697581fd042605f41ac8f930d4e3ff20bec17d1f45084e81e83591ff507f6975804902ca40cc81e8551259e543c1888dc10726404c71b80311ee6377c3878719258d05f6353903e82cb0c4c1b292cf00921544188950f25d605920bacf9f0d4e40d20b2c39301ea1a9c669414781e6036403d814702ca1a9c1ae903f0a760d5c7fe8d4725d607cc351869d08a2131419d80ed1d9600d49b38fff11de19742fa88030fa210aa0b2c35706ba0cec7d18f930aba3e8c7e38652828f4bac7d2835725d63fec1748dc106ba40f469f833b028e0e4c0058ec92082325c0e981e326aa4d9c47786990d42188c32b8741164632420a3c35725d63fec1ae903d0676051c80983af00163b2482093550c524d9a0a3d2eb06ba40f40a385411d91051e97581650016051a0b2d2eb0776051e71b8cf11d9101ee06c80f3009252ec927946b0a720e4c0ba807b022e0eec1d781471c6e3b246789012828f1a9c07a407b81e603640ba80db0092493c1c994bb0a4614e4a35800702fa0eec1d7814702ca07f46f38ec71d76169403d91171026206485c881f06ea127489e8ec119c650c20fec0f301b2036c024817d28d6493c1dd816507260ebc0a394bb0a72001c2ca8745102e175c28c85a51c1e40443318f6082cb0124a35924f07760e4c1d781472976148c29c80071d9240f40f187410df237040b281af226a3fec216929e82cb001c7b98ba702c905f60ba80db0092493c1c994bb0a7251ac0be83c703fa084c8208ec9296a1d1c195878d00f20b047b18f228427036c0be8175249e0e4ca5d8539000e099c1098ecb1d8e08b414982c10f1a1e3c40c88330bae1464671862e845b0124a35817d1dce493a109d24f009251aca5d853903fa0f1c1c9916323361d1c2d3878d04263c947b182c08427458c3a3878d0e921fbc3a086f9249e0e4c289919b0b4616842d385190a2a52ec29180071c1e084c3198c470b0608b450242138726001c2288049035e44d489e842d093a12ec91483f1009a084c81b8ff70b060c8a109c2c10586136c168865923e507f61c980071c72379c71b85950e8a205c2eb8519132a383a0bec17d01b6001c024946b207a40e492790b3208252ec291853903c61d0437c8409205606bc89a8ffb085a4a7c6e0417d81b6493c1d983932976148c29c817d1d960ecc75d8ec5216a204c37c82af000e3b1c0d791351d7210b494f8d7682fb16543a288171b62175c2d282171e3505d606d8049249e0e4ca5d853928d6001c6cd8fa71f463a947d292e30e8a205c0ba817d1f4207f470683b3216a3e520fecfa31f4a311c79e417d87260eec1d78e0d20923e520bac04928d63e947d3924f07261a947d083bb075e334a06dc0db1fc10596707860b1c5e383c01d85190c16314c8154147a08238e480a90491d95045e4ad8d1481b73c640ba867900921dc429c851f01b6366c7528f3d1f3e3e9c7d1834f006a16b40998f9314da01ac20a9139088a051c0e78c6281b705d478c8679077a012418587710a46147ca3580db29d6045c12a80dd04ce012402f833518520de43679386822f0ef412a867901ba53ac0b2877724664adc43781cd022e4d4c9ec845508ce1a9c61b411792c625845768c0b181e280c4328c1281b70c2c89c8117098a0eec75a80db14062bb46078bcf048607143fc911d28b2302a06dd3d90806115206cc0f301b60a6c06c41758caa084a06cc17d01b240d47b6804928d63c643b8830b206640c491186791d86147c1c9891104a23cc430681751c62458c62387430d4a1bec81783af1b7640341208b531fea0f3499c41759d8640cc1dd902f0d4a383a06cc21b00c203620b5ccb10f2214746da901081b352ec28f8049249e06040b5817528da2454165837d24a2240406c93c503fa538413e429b81e6036c14d82cb053d0abe2048ec08557128c763429f83fe0d5c14f806104fb01241be858d24a224743fe818102ea036415584950a1a1b1413e8a2d1eea3dbc2048f6a8557320c22786c50d9a263214fc357091206042c68987263a06f43a6429b812203cc06d817d03fe40c4819853b06ca36ec7b68d2b067603b481a92230cf23b0c01a8caf199a15f448887410e8e1d0c128876f103e1bec79885110536145c31784b50d4a1f44213429ba956097496b4213a446076e2a8856d0b3906e62a8859c82fb05f403081b908a2371c84341b9837252ec22881db18de15dc8b3945906fe296c96b41b98aa2012422881b9059604020dcc0f9077905f622882130cf1036e07982010aa2001c06d82511a3e05f477f8f6d1b7640d47988ec3195e097c3a0909b12ae3d547fa417d800e05f47ab81b91b26) (ReplayFast.packedGroup 6 0x29ac9b98c110c523db424b849b179a070466581d50c720af45d08bb727022d5a0eac62914d60b740e08ccb03e21e4c3ca86bb1742441441884f32456136426781eb17e630140d08bf922da2baa0e9c2cb16ad06e68f98bcc832b06e404885c3192651a44fc89af032a0a746c689f12ada27dc15e8a048373024437786e117a101be03583930b1203cc3868cad00dd004e97f8fb307264bfc8a78cb10dfe004c4bc832a836352ec12d41af8c1e184c401412183aa0b5a071c5c50d1d036640e9116819f01e41d285451c3d02eeaa5840d084639b203fc33327b101bea108e8c80d737f403580131bce153417b803703ca1d0c37d87470f0201bc71a899525360a3c710825d23c901ae6b080131bce153417b80371c7207943a3878100de036420b8e211c620d6c035828f035e0bbc6f8825f226237da035c0131bce153417b80371c72079420b8e3100d61d0484d8655050a01fc211801280d7004c6f3854d05ee00dc71c806f00d619944ca8e311ac20364710835b1bce38e4009854d05ee00dc0f287470f0201bc145825d01b2388496b8df104be37dc03589950caa1e3462483851c6e02ec7068d27019d02ee15d86a7017503661a080e2819f108c6ec406f80de37f471c86651c6226540098de70a9a0bdc01b81e50e82426c14386551ac204ac03fcdd90242004c17b89571c420d6c62492991d7901be03f8e31024e35846fe812b1bb201bc00980cf1c66107471c40cf9c6a004c17b93791bce330c71094211d7a0e4c94c8ccf0a5e148c2ef90f880df37f40098e311c7203640378df7035e10747198181019d06be4cf8012819f38c40ef86731bce38e46578745102e004c17b862107f244c4a948bed10ea120c71083c5019e43ec1a08b4e80df38e400982f718e601ba06ccdfd1c72004c17b8c7301b237dc037c41d1d7a38cc1768e2100de04860ff8df081b338e400980d9083a38ca06cce391bce32bc3a288171222094406781df00261034717862129d60fe443a84b3087e13d42818120819f38340098e370d4e10341668e2f083a3894a7584b11c6501fe6fe81331ac1004e03f8dd9002638c420d8e3880ff38e406c8e0d1bfa004c71886650012385403d80911c6e150c19d80491bce078c70787450a32145c40b911706be0e4c3088e348027379c71c8e15002638bc03f80070822376203fce351c720bac70a834300fe37642ae835100f5004e71c8e15002638d417583431bb206bc710855d00ff38e471a82eb132a0d7a009ce151c72001c1ae94771bb2358400a87f10e82426c00983f927f2188421f807f03b606e46f885570ace491412e824f0842438c3858e3280ff3854003835d1c7237643f8874128ee00543a380130c4235843c086551bfa04ac122828e802735841ae947700224a5c710805305d21dbc0098413000e35646ec854b03a637dc0b880cf0c1a4cb471b86f708420a4c71982331c4a169403f81b11bea37c40ed93d10ce6186452a42eb8af20cec03d8dd90fe21d0470a854b082238bc0e984211c6608cc9508e251c6e0bac2d28791124e10f46f883f90abe47d46fb4343a0ca15e41a18e39083638c470a857908221e84717435186ae38821a7cc09028601840e58bb71822553c15e88b317f90d2e16a84cc82270d3c39d834b0e76072c030811500022c749de8113227d0d3e5688bcd0e7617a41878141069e2f244b881c7179e2e4431c8d031b06132c274866923b50d3e39d8971038e01842f48b1d1b0622b45ce84e11ef5098605b885519421db4130883a8697050421a827709f225621a1cdfd1c4238d46f385ad1c710cce4358dad068636fa188c94b07710c364fa8a01050626fa185d49f070a080216dc49506650aae1f98171812205c20c3c28324d905c610e92a1061a06320b5c1cb020f01840a2848f020e000409f9143030e02acaaa410782d6166c083416b98b6041e0838679020e1544a5d8144820f36942628451090e1234950810728ee001c95d8011002a24bc1d785f102e207fca8a84c90af2088440482bb26fa05aa0b8c487020e001c497947700224aec1d785f1002a004c6d281ff0ce6121c8a18579091a114426280012a2a1a3447f82571ac60aec0b5c7730f91041e243816b055624bc9d4810707c20ebc0b842aba976493c28f83af275251720b5d2a1090e369432a8b3302d60c2c155416b9b4a0bdc950807b1ab2121c59981270caa05ac7648eb90a76216c6bb416b9b4a0bdc03d8d590a82121c59981270caa05ac710885b1ac105ae6d282f700f635642a0848716664a840938655061605ac16d430b875e08cca958eb485b73fec42d8dc082d735640b5851d26ce3fc2155ce35055640f2083c3df28ba363c497410585ee01ea007c105020e003a161d49d235e380a15fcbfb09223db2157c639100d0a7e36993f285374424211917c823748ac1fc811b226509f61a5838884cf0bdc97f8e8128423b1c74c8eb90cc61cf2121cff3081a3ff2120d15d19e908b61639004842730242358e3c83fb0b2c73e925483e70a0c55d41e98b2219e20becf112aea2b520bad139088e4314224864f035621ba0b2c73b12f6125a0a3c64924ed039e479857301ce0ff209ecbf5089a3f6a09dca4d1ed903de036863e81eb04ec09e8919095e03da004c00900f60364048804f809e031608b88eb1f4d01ce8429534809f)))) (q (q (q (ReplayFast.packedGroup 6 0x9e48889ed13c627744d3938d1c9500566478b6a8023087410f806b0022024400a81b913be2d440198b3d0dde063495080f3220224245a740158022009c00a8dab043242da013c00501224a8407980110176009c14d4011812200541be807b0426004410c90b70142090c03d82791d6234c400140a19e720cd429580a0802b00540a0800501220aac0738015041214140d9818102fe125c271816d00d605c429f8c45036e4d841c441b381220aac07381b300290826073809101e608247ba841d1edd08265168fef1e724bfca4983810ada09ea0d9c005092e05c46b440e7802a1bcc07381b2804f0cc401340e7800a024495080150a0a00a4379848d01ce0a8c2768e1d24ae43440fa87ab25fe4a4413c41f58ce2242a073d2a103ea03cc05d80e7004e4bfa0fad2a101e602ec10e821908023be46b841b3839a14320b8d0cf090228b200ac17101220aac0798015000a080418594c91a461b2c24387fd01750056048802d055603cc019839327e63734474841d0e92005438d83bf043201ac2968d8882e30244a4f82ab006607fc97f4033800a11442e181b913be2d546798b50802b36f47fb839305563b1407983412841001604883bd02e20e1400a8033005a0aac0ff839303ea03cc7e194211d223b0c7658d77000a3a1a0d5ce5703e905c60f4817103560ef42a780331cfa08640ff8015212e170c2978403043a1b7415981b30412279c4ed89e9138227744f681c9057a0a72104c21f04122a8c5a48b27016e00ac3dc4209877a15e42e185fd105a1e741048aa7152a0db454b42098b860ef42bc85fd10561c9405b878b041217647f542098b86324c2f483bd0af217f441089a110ce2c6c5a68b2d04c632020d5c219002a06e410e8bb313be2cf44338a9882e300cc00c802c80670ef42bc8091043a08640d58e7d0cee051c379853502e206e459e8a9913be3be40194171877a153c04881ab24ee0b742d980290cee395c1de854f012206ac93b86450c8600640fa90e102e106ae0d58015077a02440ff838104f60e1410e81b3067a0c5c51641b381b605c20d5c3bd0122005410e82190af2170c0dc8b3d1532277c5d982fe831f244488993f50b0e1a5200ac1ab002a092c291852b048e087410c83d8802b024400a946b01ba06ac0c782e4835702440d581cd036609f413982091c0a25cc10e821f1a2d06ce0d5907f04fa09cc10481b31bf6381410f821d04320a5406e824d1a9e187415b8935227a44e215bcfef1eda0b0c66c42958aa6438213ec1ab03660802104d459035506ce0a394e300ca524c2b6838104fe068c62481b31f222a020d5c21f005a086410e85db0bba0bb41de857903fe257491591b10356068c4ff82091cfa0adc261806b02f21d7413e82951e2a4a243e0427d9eda3b0c81a8dbb1dfe3fd47cf816f0a9650ac2b28c431fd508262e186eb1c3628ba0fec4c30b863db406689991e2224b2044d563290500b60fe8091043e31147028219043a3ecc104806b059a1c3417d904304aa037410080ff00c2126c24989872752495452884b9024607dc03a802d1c3e0cac9b5402d82b200dc03583a307320c440bb8b59005a0d54044827d25fe3fc47428e590b5a45a217dc1fd012208740a9821f04320b347d98209062e126c4c3925507220be477c82fa8623063486a92990e990b367028c4500ca0f6c16685b10ba907f62e18fb30122087c702821d062239f433c85790a9e07fc95a81fd062e130c0bc867d067e131427f8d0b0ff2046c41391d50bfa54e43d4433f8b860dec78591d483fb0c4433c854f256a07fc10e82191c0a087c821825501fe0cfc0fe82488623087c7d98091043a086462283db2446170c100834903d606e45018a0d19262bb214fc3110c361262013c29f004d090e12183411eb9106e8af869104bd105616a80b70e51023682b8ed31cfe1c5c7824041a302139201fc5e90981008e0208023007d0006000808c8623000418840f5800203d2209c0010bdd03ee00080fa861300041844409800241e2197c001065d00b6000802c88070004277438d80020e321fec001227d0c5e0008316864f000419343f18002331a1ddc0010ccd0ee600085c68767000445043af800234221cac00117cd0e2e000896882c300040b043878002309219fc001067d0e0e0008c5886ff000490840bd800202f21bac00112050d7e000923681570004055435580022ca21a8c00116410d3e000895086870004687433380021702177c00119490bb6000865085d7000445d401980020062174c00111310b9e000888e85bb000444342d7800221da166c00110e90a2e000886c84bf000429b424f8d86263a122d3eb15b908ce5cd83a71a41084e03092d283e3188461d41e585ce44442754189859607340ae84df03be48fc0c441df8596062c0c495570bf63c7a0edc6290c6e115c42b41d59d06300c2678c0c83a7116488641b996ae074c0ea81b90de646b40ed8a6b03aa2f346088bf30dca06e4379800100522ff422c810b03be4d1c324867504b64c4448592bb0472331c110808f21f5077e0d380ed04b5076e0dc945303ab2f340ea834f037107560ea8c0914d6084c26a8c1083ab30240ea8c1109aa29ac2358bcd268e451c5ab82bd11ca2eda0eac1b9069e2f320dccc0f03aa0504604846903b606e460441db822619340ead3d7181e) (ReplayFast.packedGroup 6 0x179c0be83e502de34b421b416f821a2d140b384df015628c403e89dd0c6e24440b7927482fb2d245a686e109be05740558a3100fa179c4ee84bd263a0da436191870a0e1f2c3608637122205be24482311679059e0868b45015628c422c89dd169201f42f38b470dda12b417883690fee1fcc3ed87c7169a4c1c18d816707ca10cc8e18c811659059e03e8b4913ba2d1c91d8a31021606fc1e688ed11e2485c21b863b02fa172c0b7410d815628c421689dd169223b4478849d02ce2d1c76a86ed05e20b240868a9682cf059c488807d079a1274151813e82cf02ac5188b4900fa179c0c78b4c80fb01f40a2c14523ba2d245a387bd152e17a40b38b3f115a2d320b3c14502ce0ae45184167828a2d2454b85e905aa2d1c376833b0caa23b447889dd169a059c26a82f10c4e18b4ac191db0fe612d42e2855b25bd059e1c98b49152e17a44ee80b7168e1bb43de833b11e202bc035846b05e213540b780890fe6019c031910504ee08a40f686d901de54220a2c0ab028a1bcc0508b4d167a2d240e691ad167e059c2e782f909b2137c0ae95551fd1051651889dd167a2d1c23a806d028a2d2203ec07d167a24445a489dd152e1f9c0558a3080fb09945a489110dce2d0447689dd067602ac51881bf050e09ec5a381a5168618dc54b82d5016e17a414a928f0e0e15fc2bd827d0196018c03e82770ece1da43ed86c124d64dc42d18613063901f605b82d5021618dc0df8e5519be4dc43a887dd0fc21f6c84a8769082a2014114807d0b460a84105427d8e4209f438f4295904a208413ec7db220a09f213dc91104ca02ac5188287145a0cec99f87f70fe61f6c882827b168609f69b88e5504ef2d2413b89dc84f72d244ee922b03d609dea448a9684cb02fc5a640ab828202aa123c06d04f5059e59f8b49168a2d3434189dd02ce12a454b4167967e2d245a28b4d09a21a0c2e786e113ba2d1c1878a31152e0b5405b85e903a2324441588230c621c94418878b0d5a2cf40a7938c827f2cfc4ee8b49168a2d041b587c710420c945a640fd81722e3a055c0ab00c2072c09f80fd02cd02ae09f8b4701562cf43de864b09e213145a686e323c21fd44188247098a0aec358868505922cb2123cb4d00c2545c9c6413f968e02ac59e848f12221ba422887bd0a021fd441887f70fb612145a1863700c2072c47688f10232091c59f84d3027e10d408182bb086e10e41f48b4d271a1ad442f85cf0ba217245cc4247890a2d0c228806103961d5c13b8b1b09c2310208cc0610396127a055cb4704fa091c0e580610eae2c6c09f81191686190413287bd0a021fdc3ed810308720d0421880ab067654ac079427d867601840e5845124fe24fa123cb49168e27740a2c27d011102ae5a38265067601840e587bd028a04fc22881190156140412382770fe6050c26284e11aa109f605b8a9684f72d1c13292fb13b909963718b4c807f1bbc01f424d80ce3212125c5b9098d091e0e5814127a507d633981f484870b1420d4213815221c200bc0ff002d082618a865a83fb01847ee41b780c2266a0d9c34707a106ae2288d0c804b16cc01241a3842e0f5a0cdccb7210d063e36f819a82f3173c52f40eb85a60aba056c2d504c6099439f40a5848601ea039c0f32212417c2068f4e803303ac03980190cf100b61c383b5210900660b88073040203ac01685dd0bb608640bc898728f214240168219012205c410e821f0b1202b40398201189a03e405280eb130e51e482d80190716320c680815914a2068c295886e814b3594052949e80e703ac0168171043a087c0488589015a416c00c85db0bba0d7c10c81ff02f248ac48f8073031e0ed48428d0107aa0c220c7c02d0032086410f821d02e2176c2ee835f0122162405680eb189a05e40ff891f00e603e4915905b070e34042b583090b5e0294197407380e6112c1da838681d7087410f81710122416c016849b151217742ed801910fa07f200cc01902e1036e65a88c68033036c0168091043a176c2ee818f03fe096ca5d80ad269a124c39181ab00320ba42b486f503fa03ac6308884835702449a68493005a177410e825b2976036c0bc90a5021e063c048934d0926312433b8723005a177410e825b29760e4c1da81ab1c45063e048821d0b1202441008d25043a087c10c81b30059036e0c78219043e024410e80db040234940db802d05560f0a0dbc02d076206ce97f806e81b700b42ed85dd01b6063c2c8817927460b9c98e40db805a02440508219043a353c2ee85db043e063c37a81b307b631249d5825b14a2252c14f8e1b01b63f620d9c02d012202842ee85db043a087c0c782011a4a124415f825b297624d4089908506fd063e270802c82f3087412a817181220286050800502e2087418b849a82e305e40a080a1043a00447f78171031d05e6050800508a23dd4488817916b62e2c4f68e6b169905e69c680a1836600b40bc801104024ea410f874b0726087400284510b8602848b084c300f643fc133801704261d820bcc1b3005a02840d9802d0bb60ba42bc821d0432001422885c302f205bc39c82b128321fe441385fd03762e2a0d9c6f3235a06cc00286f303ea08020d9c6f30aea00440ff93a90f5636ca0b8c54f2972104ca7185df076e11ca073c3f91abd028603081cb027e02ac10e817a8067050403081cb27a5)) (q (ReplayFast.packedGroup 6 0x2d6c0bc8b4e83a71e2c86b941c836f01f437781b10caa02dc2f48d9f00da1e2c01580d70e3e423c0f591050f3200a48908bc504060aec0db8b5f163e497c0e682311e160f0492a8f3f097e2d720dbc5cf03ae2de20d8c1830bd201f40e2817114861dd40bcce0b05760bd208ed3f9219e23ec54f83f4815b2a3420780f2814b024481c40738bd202dc16a80ad04c101be5cb89a3175d00de06689990bd227bc05b82d5145a044c7c8895500de08a401b8203037e0714a3c8b9714c229140bc867f0dbe18e4648406f8bd202dc3b591050e4a20843c58ba903a22a4201bc955145a0b1406689990bd227bc05b82291002080c0f5806f012600dc3f48b9680df08843408200806f024c2734033800a0882009c2f707ee0e840bf8e9e800f5084079400581220aac0798007000a087400c801328b207340a093ed09be54ec10f8e05188a1b1436186c70d0200dc0ab821924aa095412d83fb02da04744a78a4d04ce3554a984013800e4c6c00c4007843a028405281b100e6087c10c8007002600645a5803300de125c8218e051b0a44f408982788363154c0d840a5843a001c10c80a100321bcc12a825b275203743c487ae800f02840398019043a095412d807b000e06dc01481f507f20e4c0528e81081a260a0dbc21d0142096c0ff82550432087c03981b729c6096c003854f059a0e4c7e18329022506de48f80a480e7028410e81b700e606e400c825504b644c403d82f704f208040f58d25090211fc0ca897c836f00641c286f3235a07d2039c2ab043a028412a913100e5060672f8f9320ce3cf2005c0af001504b607994211c9e108c76541198512060a06fc0df181a04640a08a6e823304b408c812717d223945ad413fa20a5222096cbbb01be303408c81271a8a00a4600810b17a22d6c1448be9140a06fc0dc818915de301c2f480b702aa0d2c0eb82a317ed046650281b917a212943cd87990e4a046457786b723c5046608c84511b2604b472e80df181a060493a8471182504665e88119182606e457785e9140a12943c99105107607ac3cb88390ef6492437780b7037e259c6478c0124562e943368109231207bc654862b034e09a42d581d882332d6c50281b9094a1e5c3988aef249206fc06f8c0d0caa3db423f8c0103ae074c5fb80ed2289037e5e8811914de28140dc813f17d2037c099819715dd037e08c81b9140a13dc0db80df011202dc57741b7940a06e491581eb03ce2bba09fc11917a24c2c8f94119827e17642438c01140a071c0a18bbb1226301c0ae845109ee353415d8119036d04fe609813f08d2082a09fc11315de304c0dc86ed140a071c27b85e9016e2f4461a884b1efa1014396943924921e4c1d39105027e2002105c25d140a06e46098c4f0ff2209c84787f3220a071c57780b7100224c438380cb00a2337c01887550e222f4472180708413070417187970e6223047be41ed88f219ba0e7cb870b9e2e0a0bcc17914c5063e42e8dd11df903ee07d82331efd05f66f78df3072e37b20b7c0b5019505168d5820881f713141198b9b073a3d9a064c30f143102761b18935037102167b6812d1b2500361cd8e35001a0e74810400f8192003c27b830f1d5e05144fd800f01ca06fc064809d09ee0c3c5f08bdb17ba2f7c36f8bd500fa05ac5eb84df02ba0b2ca6a8b4b01da03ec64d80850eee25541f89221122d05ae36f8637065a063c22e94970fae17d47e2414b89be23620a2cd7f019303245e391dd001d04862c886450cf50326007945313f62f7c04e8bd5030606fc085846317b630840648b9305a6190456980b70bd21e2c390871f0e6244143808803190246f4890814b0cfe2ec4700820327fd0326569864913f6003c0c18c2117b61bcc05b85e90f161c9441586010af219d204ec1210246003c04e86f308fe54d428393f929c102764fd800f09ee0c3c0c181bf17be048412e8bdd0dbe2f6c75781a5263e2f4c18980b90bce45bc1e980670f9e1f1c3b6872710420324300857b15a6281c8fd809d2489048600784f717262b4c18780e5028a2f1c0d28bd317b630840b58955021217b44fd8bdd0c7209bc0df8bdf016e0b4c6bf8c9508e2299c19b80ef075620fc41b883d0e4a1f3440188270192480431a8121232105ae0078145178e059e323814e828b003c01489fb001e039403681bf17be2e4c5ee86df08f235fc19b410d8062018c37e407988de5342007cad317b204340c189fb128625045ed846b0bd202dc16a81c726de022478894ff01b61fcc3ff806300ce4414890883b0b4e01e400780559b0e0152007cc890e02337c0078754827f01440a2410d97b204fc5ed8ad30bd227ec05b8127038e4dbc04494ff01b61fcc8829121107601440a28787069a04345ee4145806201c47a4870e827f114409f8bc71af205ac429413f88ce2f62086c08101e502ae0e7941e80fb04344ee80ab14622d2403e813f168e1bb423582f10fe644143e3930702ce2d340a2891112da162c13b416780fa091c4ee413f821a2d0c0558a3100fa0f345a489dd02de04fc271823d1222059c59e87e7152d05be0868b4309be1df426f80ab14622d2403e85e713ba02e4488816711562cf20b3c0ab146224442388b4d271a04345a1847d28b2415426c8b3e821b059c5a6810d168a10b40e18b2d0d0a0b445a486e1015628c422c810b00fa) (ReplayFast.packedGroup 6 0x1bbc5e2805116d2138c8e940158022009c0e2803116de005412c8b5c802b00c40108141146e012c488801f28b211f400a4031809624443728011003e0cec01381c5059e02e402083ed2a0e2f142e7879b0f261e6439287cd104e429c8d493070db600c402988b1258e157438a86f9064618dc25a8e4a8083012c48880110042050400f8027038a47f40208b6528b211f40ed8b74808300443728027038a00840a0804b122247f416f879510620e4c02085eb166d012e01091dd003d01061648040802300440108141003e012c5b78b7100562d742e791dd004e2dbc0e29059287217a454e404b8042050401381c500962e2c52186ef00a22da415184e31222474c9dd405180422e2c00f80271c8e1d6c48882830912051c595404b802200ac15d80418042007c8ee86e5004e02e40108141038a0b3c48880410bce012c252875b24ca129c67094390f3623e447e81830afe15ec03387cd08e2038c66291a88097009c48880210282071473c86870c5203f44318093169628ea020c021028224448fe80be805700842718116803f0104488801f0546008200fc02100822444015801f28a6012c553401f8056010448880210282007c025c02702e2008200fc021008224440e68141009600ac3778027038a284c54d846f04b20614a4582bb057a2a4c79f8a950c924c4400f404b80822444013802b0096008402082a31221012e0838a988083009c010804101be1f640a08a42808300ac377802700822f143cb87991072209c025858317521afc32a938d08da19aa025c021028228cc47a802b0dde009c0208bc50f32209c3c98785220a1e6c392804b165e1a1454c85e90e0e4a3c0e8870923761d9441d8c810afe17140318051040d012e519802b004e01041498a990dde2f143cc88270f2644143cd8725251e074438491bb049a4482020c655004e00ac0e2802100823be40a08f911fde367c86c8a988083009c01087d902820aec013802b004202840e28feb1f22039417a8a12805706e40158911008228fc3ec802680830504010402b8042514c01381b9147e01b40108b8b0dca073401595390c922a8c9888709211e1e645e282bb03763cfc00fc01f07fa365400b9156805706e451f846f004e01b45c586e50411009e4f4802113da012c4f085cf004e01f401581c1039a136412c82bb057a00a44e089db13c617a48ee815b02961164a0e89df13ca209441582f907ce1f543e283ad084e024c07680412009012e01082a3004d00ae013802128a6269a013c02102824fd44d3807d122227a44f68fb503da277c0488027271a11f482094590b9e2782010c055004204cc015807d039244743ff879d009627048c584a505760c5c889404b809600844e0404b80aa00ac099807d039244743ff879d0fee1f5401080192316129415d8aa7057a2a540a18a1308d60a0c5498649003e4c441fe822100320aec324801f26220ff40ad8b89041a365400b817b04fe53842f9804b05ee0c1421284270d4e04ac6e04055831a00ac26a802b026601f400c815313da06f40579419057601541b48379095a2dc2010c02b0042134c26a813300fa27b4039818d805611ac22884d5098a054c05784f1148501ce05b81c90bd21ce404491a71e22036c3f980310a7644147539120804304cc2f4802b003201f40e4884b23b2414c88e82bb0fe6441401086d1044e080c4f688ad0d722782010d11d0fe644143fd87ff0bd245d482986ed26120084890883b006218f414b8299082a0c7c03981290cba0a3c84c8cde826701f40998a3f00561bc44f48b8b0ac6072c03082bb037607f40ad9157120e0c8404980b1098a491a099c02b0de227a40e38127026624440c68b751dba14043fb87f30ffe1f6c882879d0de227a455180b7178a407415d81b90b362e2c0dd89e9154602dc10081eb1076089435f8203065a353c5be418d82662444093802b0de227a417887f3220a0634a9c922b024607ac55180b722da40745b790ab03710636015846b23e504ce202802a80d30f9c0d8405589c205740c684bd0b1a0f22015c9e700fa07145c186ef00562d8c02a82e10f32209c5c381d11541015615d89e700fa07140158b63170600645c382f5154100ae4f38b8300fa01a402a8a3d0056073c144828306762a840db85e9026604ac0948f4b0b360e4c5c3820103d620ec0cf910510421dfa0cfc0b70bd2071437782cf107651a43b3876b0a761aac35387d50e4a067c215902323c506de2f481c50dde0b8414e8e170f2614ec16c84fc80ab0154034864d194d01564f38b8300aa01f44338aa080ab050c7ef405190760144018805481af3b4ca108fe280d32e0c4f38aa10bd201f40e284a50c3e01a2015c9e716aa01f45c186ef01ae2c940db802a81af2a844f38b55170601f43ec891100da06fc09385e90e12035c38f908f03d644143cc922b2242464c10182bb1e0649542498e7c839f01f45c186ef13ce073c55080b70e09073e03e89e70e122a820dbc0b7154106c63eb87e5126d05e67f38a33034a28da083c07d0dde05e4a29807d038a1bbc2f481b1020e382c8f382bb012610d20d8cb6316d20a041b681431661041e05b81cf0396041c07983a50742491a0bcc0b70bd206c40b881791b3e40740e78b6282f301f40df81d316aa2d3c45680de82e306c40df80b70bd205c403e81b703a6))) (q (q (ReplayFast.packedGroup 6 0x2b040088649029e2afc17c80091899048e0e684e328ea291a08ac01f162d020e041801f15c22c542028a2b08d21d4c142864d1575020e4eb801f803e27544e38083002a0a2423b88908107007c0548083139603ae00880af210502a60e489c68107007c4ea801113a6235c3ff879d0fea20c42e784d70596271c3d289c528fa00540e58061210607f408a802b0152020a00fc11f085e007c5148adf16261d4ca0c8e7913320af44728acc803f047c00f8a27080a2b7200fc011023e03ac50c933f0fe61e143fb87d508ee230c0e386e3059604dc555938f09aa520412085830afe15ec2e785c5048a17d4057812301da282c2149421024a2af467b801f046e3a3a092c2f705a232040d7865d03ca37e2091c2cb09ee006405782210406230c462802b27f612841178abd15e201cc153411fa69a0042075c2cf038e1b8c234862909f613548f99419048252043f9865d0d3a17d4401401fa2ca1fcc3f287f70fb62b7c3fd81c70dc64e3c234824129021a742fa80eb15564e0446d8ad7003e2b62080c0510d8a1b0c0ef9479049102f604480bd0b3602f41ae80910aa2347c0ff85930442008402880dd020206b46ea808724a2090c010805101ba02443818615245606ac035900d20661474761410180a2008405e835d0122347c11085930aa207fc1ac810104220ecc9d185d904220e54047802100a2247411d812522ce2d642fb410181ba01242048d9510f6022c3818243020102f678c805d989a0042017c6550b3607fc12e897b0782051c02e811f0032149463682f7005e01ec0f182910e8e1e041478f6d068a364a02ec59b03fe25ec1e0805d1939029e0bf801102ee05b405e8ced040224541f880871232029c23e8132814f02f4008820102fe33b40b68177122a0fc404389190296083403080a70ae2125437a812311ee29420a5c16d02ee2454008848302670dd4086c27300a1029e0bb817f002202f4676816d040224541f88919010e023c030809101fe03e44af80a709ca04343bb849506ea093c682410d888611047bc40bd802205b40bb8201122a0fc403a80ff01f205fc002807b00d6043411080bd011e174c22185f0821b3b6c17b949f25fe264470f410781e63bbc03540fda362403a02cc47f09121bcc07e805d00b207345ac853281fb4a544c388a681c70bdc19d807a81b7138c1e540bfa5c20f1a034c069106d02e622982fc81630b1400840a58c5205aa050c4df012202bc8d683cb16960ddc36182cb0b1a4c72044c2cb002101f605986fc80e706640a6815101b604340444055837e317403c40538de6141c23f81c280a30954008404b848217942f1853d0083189c96f402b84a60042013c2570021008612d8010803f18dc22b896a802b00444df80410596007c05789ad039a138c11f8b4b137e062ca3a89ab136e00540ac84cf047a26f43148205070627ba00fc9bf0306007c4dc84d71376173c4d680210fea20c43d280511355007e1658183137626fc2e7801f0de6005426c802b00a2191c23f89ab0a0e1a147e089b710a2211c01381550f6e1e141f282a5236a54d4783820306d20bac07f8386803f26f416589bb0306173c01586290d6a21344278839104e007c4d780911f49005602889ab0d0a00ac4d682cf13761b844da804b0b9e060c0578055137a18a431b8053136e2d2c0d082cb13664fd42f383030029015602589bb0b9e0a8c0c14053899e1eb4422404b936a01444d5802b00961bcc00881cd137646b40c184d91f8221443db94d3136e137c0ae80a5135e555417c82cb1f19012e02889ab0d0a00ac4d682cf13761b844de86290c6e1abc423804b1005014601589bb134a17a40208f910306014488f89b680a3056c1648b8909be068c6a74041805626b42b189b8805726ec37082bb005600644dc84c309aa014402089b309fe1fcc8828221040647ec4d2404180a200ac4dc84d50082130c00c89ad057a26ac0ad82bb1712004448d82cf1376014c2e78183067226dc4d285e900aa26bc987936f05e613a43f9910511ca1cdc4d4820304c6089a02ac019064e0c041d9855480a700ac4dc84d5098626ecac489a480a300ac4dc84c3137602bc0c188ad009717a44d240418162130c4dc89ad057a26ac00882bb059e26ec37089a50bd213fc8ba884b0fe61a748828803045607ac1319017135100ae4d682bd1356004415d89bb039a3e440c185cf134a00ac020925b1696055c07f89b7017a088c4d940419f22060c0ad8b89137602a402080bd077226cc1118693136d0106008821702bd00ae4dd82bb057a26ac4d285e91f22060c2e781cd02b60b3c370874f020600ac05480a305d60a2c4da814b135219044db85bf0d06088c1f3880713661f7c877843a8057073415e89ab13763e440c185cf02b60aec5c48011169626dc11189b30056006c0d4838f07b900ae0e6925b045a3e441f88c61041a058c39b8c4512763eea013c9bb0dc206444d64021937626e426188d6803f11b440a4011802201f200ac63708ae3e62008c01f0676009c010814100220f340d291dd122200540208a3f0c5228e40bc8841000a41043ba91130056219a020c021003e477473c80bf002900c60e282e30f2e1f6c232810b1c9649ac20883ce802b008400f801123ba24440d281411486323c5bc40118042050401381c5002200545c58a4316e2) (ReplayFast.packedGroup 6 0x22942678d57139a0af44e28f912702272c4e185cf026e2134a4b4053859653540768c950312270a025c067161d00e60338b10800b0044002804b00e60b1c472807d00c607240418077223a1fdc3ed814309ee00644258053072602bc11080550926027c01c80a8813f285405c8a2080ab083448d815b0d220ba402a8017227a0fc41c5805f04010156163825a80730154002846701061bbc07b91cf203a522c01c80ef016602d445b88b90df901f6031800500e6050c02a80830dde273c51180f708ea522c076801127f62aca031c00509ee01cc0318077013e014e00281c90106015403b911d0ff2423c03981430dde212c02989cb119623340c1807d01ed027e00c84e120720b240624077800a1354031c00500e6050c02a80830dde275c515893301ee0a0c076801127f62aea02ac04b000a037c26a804b000a01cc0a18a1b10960a0c00888e515590016002804b00aa2ba41518ae280ab020c031800501861bbc03b88d511a6027c51280550062032c55a80c791ca004202ac08306da1e6c39287970e620714237805500fa061204fc00501d62bca03bc0050de601dc8d680e480ef020c031800501861bbc0658011013e00c41b6879b0e4a01da04fc8e51f222aba03bc08300c601b437780110196071400280c300961e2c063816f0166024c03b80550e621e5c1b68bc500620aec472823f155d01de07880ef013e01dc38a88cb119a1bda031c00513a20a8c4e54005818600144e88083009627242e78141002a13640e0820f057a00444e2815b11ca246c34889c305d20a0c4c4904f02722732002c04b000a2ba4029c04b00c5001604180c3038a173c02580050282286c12c82bd002200c40ad88e500a6246c3488aad15ce0ba41418989094a50e457287970d7e0dca002c0c3010607142e7814104b20af4008803102b62394029891b0d220ba44c483f501a6288c0028a2081a7020c377846f29162acc558800587ce001481540c39622030c1518af68187012c06f806385f2004403d8c4c8097166c33c8011091e122422880c30106012c5888a2b00e61d4c47281f28097120c24784890106030c044859b0122012c5128afd021608040f58063156a1924ab6931100620af41b68d9b0f361e543db883129a63f045828af301a604ac72f87770472138407f81dd0441034e6cd845106761bbc0d38f3b1d263d1407683570301018e14181870ef21292025c0c301061144a4187f70ef61f6c04480730906123c2cd865511ca08040f5804b142a28840888641017209c467d8a228097020c3a984d5038a0cec14188b71172018c2e782b500964bda031c0830ea60a0c45c88b729061fe484787f70faa1cc43ff81c506760b3c0318aae8187275c8ee89d100e60a4c0618451091e120c00a89cd03261fdc3ed877b002223944e1828301a9030e8ee89d100e60ae400a80a988d600444728f6d0506270a041cb150112020c0548a270dca274c0e280c316260a2423886290022034c0188685057a355c67584cf0c722c1c0c48ab681a72c4c3148c4d01da325464d8ab727022bfa061c011010602a451389d301862adc47286490062053c15e81b900da366a061c0a9144e1b944e980c30372032e237948a81874774041c0a9144e2c3403984d5010502a60548143028201cc58640a980ce0504586408388d64bf4008828311ca2ada03bc00509c602bca6582f700f65504008407380ce13dc00c867d006201dc4eb8b1511be237457081c701060aec008934d145611ac17887530fe61fe41418785211e2aec324931104721cdc30a807315de01b407b878b187a05bc03e803901de02cc9918c6480e713dc00c80670c924c4411c87370406275c58a934d145611ac0e388dd11be166c054839300e6030c896938716161a2448982a71b222c0a061c9d7038e13dc00c806709060f1c58184e112262c2a054c06709ee1924988823913ae071c57b80a91606244c585838d0eee3412054c0190906539a041c07715c2019ca0c808301be0ae42358a2a810701dc5708467283101de018868500ee274c4e380a9057a07e44e580af24a60054841801080ef00c403b8add057a158a03bc1c700621a1427b806709aa020c0088077059609140078be3189a030c15a8579014e19e2061c019022d020e15e918a80ef02bc1c984d522ca1fcc3c280310d0a13dc00c88c3118a004416590830e6e2864101846b00e60a9c117825480cf020c08a4041909e209c42688390bf100c60208acd01062b240a08a1715961b9c4e28abd05121f6455f80671582391c56181a500622b12033c041159a2b2c0418ac90282285c4e28abd0fb22afc56794590142114423e8ac7014a2b12020cacf00ce2b04565810915921bb44e281c70caa22fc45e84d70b9e004445682b50482178c2f2853d269a313450b80ed01ee0102033cacf0022019c9a68a1680cf04241c98acb159227140e388bf117a2af4167812509aa11ac0c9884b0fee1fe43ff87310faa423c031c0af00d601f406180cb00c6019c094872900ee027c37e871d01a61e9c21384290a9220d2061c19d018604d203ec12b01de03c406580c702de01f2092c3930dda03dc61e901d007202cc05a80ef0df9042637991ad159e050450b89c5157a07145658ac10b9e096415d812515520a0c0848fb528721e5c35f877b04da08bc0284125959e)) (q (ReplayFast.packedGroup 6 0x4b5c8429075012a07345a59005148e03849fc8249003633b42978523075e125a04ac0dd00321bd42aa82210116020c0da86c90485020e36b88fe800f0184031823b010625ec24b806d012206240e6800702fe085c0b4808d82021432003c33b00c633b406d830721f6001a041c0ff00c608040538cbf03ee291c0e6808c807b02140318095010607fc33986710b22165c184803d005201640e68f47039a03fc030861702da138c121890b0496088201ec0630106166c042809500c201b401e821701460bac49583bb1a0100f600c806306121b3c2cb859101ba08840458d7b00f2344c03a8351078a342c01e804a8107021404a80ff00c203740318201014e32fc8428083249600c2041c063003215541108083003607ec03c4083a5ae03a4041409581fe08ec2988649014602540ff867305d20f042db821105dd025607f806304021eac046c01900fb155403e408580c6008203ec27500f9020e22d8d0080fb09cc16b837f014636a203cc08b04861c0a03bc9ef125a033405b84dc80e7046c1f7406d90f21252031c06300d3094400840638436018a033c27505ad018e20c821d00ce03cc031806d00d227f2036c42327e601a61ff80ba80c70874031806781e6508420f8d2921f654a40564063853603ca02ac18f02f9014e05183f080970cac03540418232003a01ecb85044100e6199931080634ea437987ab11fd007e079802704ce02ec8988418800b00144e38add15c200c401c800f003e2b7c9c784d9009611c401e8ad10b0601b417c8e9d08561f4c3d8403d800a007c01c938f048a0244820401f803e47740028ad1007a0104025c005003e13dc06440418f621cbc00289c70072003c018801f037e01b4237807906a6014c08183131f022b5a01ec03d098a00145688039001e007c01884f70fa60be426f80c915b211bc21383e700522b5a01ec00515a2007c4e3803127662864036803d15ae118c029872f0e661f0c3e987b5000a2b444e38039001e09140188ae1118a136417c938b06a6109c1d48093012e025418c83eb2a560da49918de4807b1df400f4039803e0014020803d15ae115c22c8038807b001401e8ad1003e01040258a1908e2059c56f404b800a00f456880ab003d010600f8005007a2b441c9803115c2010423e8e6f1dee0022020c005007a2b4400f8ae115ba13dc56b80c90546028456f80a515b100f60188005003e2b744e384f7007a010456f938f00962b5c230883f0e6a0324029c1bf00da4e22025c00515ba010456f801f138e13dc05780c920c22aac008922b059607dc09140418546007a01ec01f000a11b4237803995be514c50c4031807a007c002803915be1bcc076824500622b44048859b0912514c11a8a190d3602140908bbd025e0232018c00515c2003c26c824501da2b7437080410022096c15d82c50d6600c2020c005001e0be400f8ae109b2271c122803915be03b427b884d10a21ecc3db87c5075a024c1bb81cd01922b648ab806d08de00c4008835329a60b2c1898ad702f63e0201cc00515ba2b84370862900722b442c1846d007a0914007804109b2203435d86bd26b100f6076801f228a004201cc01f0072516401c8005003e2b8456e8451091611f450c8ad7014a028456c4039800a02445708629048a410200fc039003e02c4039401f8096024c01c803d00e6007c00c80050022056c0a180af12362e246198a19048a003c17481930fea1f0c1d682f70aaa097c10b820102be07ec1fe404b8072012c01c8073002200e401e801f086a1b8c002825b01da271c50c8aab01ee2b442cd81930fee1f6c3bd820103d64b5c02994c5045e254c205864115ad014e0028ad929d602e456b8483299d012e0638072807b0014570403995b60016008934d007a00e40028067144900f601e8039000a0504514403d8096050401e845708a200e404180151442014ca2c81a501ca1d6c50f403d807a18a401c8141002a014c4208f891441014e01c8015007a18a400880051332062451184cf07c60af403e404b8072020c025805300aa39ac0a0801480ab00e40a08a1a80a700e4236845714362ddc572404b80720014025845108da286c83f81128097001402581411331012e01e8629007200440418141002a286c0c48a23099e018c510863700d2118201ec039028228aa01cc03d0072275c0028b170fb22bbc1448471191e3e245814039807a001401c403d800a019c01e805315e62744041804b27761e5c3bd873100220a2400c82cb015e1cdc2388c8f02622bf455a806327022c1430a84e1078d014e002803d0106012c9dd8799104e1e5c41c82890b9e3eac35f8a66807b014c0e08011007a015414487d908e218a46478ccb0c6218e403b8f6d03122b9c23e8afa80ef00445598ab1155a0b2ca6a8b4b08fa03fc051850b0685015604181c1024e00440028b09059653545a580af1f722bd410081890b9e15e44cc904e807b020c0298127000a1bbc02a807713322ae425280cb0f2e1e6457687db104e00f4580847d034a516457c832515e901de002801100c62c0403b807d91ca00c203bc52929a5018e0089381219e00c411782bd249a0db202ac4cf0106070400886ef05124eec2388629191e08143ca8ccb006220c431c94970b9e3e4436a40538382004400280830dde275414484710c520b2c02989cf0d06) (q (ReplayFast.packedGroup 6 0x14401086a7083a00043d1803b0b4a005420681f1006100ae00480bd01220cec02b800d02590046017803d0056033c01a400980ba0244100808900120044241807700ca029c11093a900c6029c83a848300ee12241ab83e1130e4c7497083c70102051404240118cf2002604880090021015602a8010805b00b4008407980f20042029c1230021004e029801080030004009408d823a0042043c24300210216000839e81071cdc008407d8312004203dc213002101de3bb801080eb08e4008407386120042038c3bb002101beab6801080db21c4008406b800232c2033c0010f3d01967dc801080c70004203406194a2004202dcfad0021015e9598010809b0b5c008404b80024daa023c0012685010e0008dcc807f08ec008403d80023a5201dc0011d3d00d60008de080670004749403180023a6a017c0011d4100ae0008e88802f0004751401580023a5a004c005023e022410081eb003a002412d80a7002e3ee407c8ced002a0d8442494cb1aca003c0c18041041a07046118bc1057a00ba00ac0010402096c7dc80a7002e0d5c00a81f7148e073424a8ecb085a35dc76383711d710056000894500dd002600e811f011200541b382030402001417b825b002e03e41b28a4b0626359410682110056000476180090ade066c53f402b839a0434430401586ce00040448ced003a08040f58005023e011c0578fb90146243c01580150306019c066836f00dd009e00080e7004d00be007804101a2282460f813f0f2500760008e9880370004761400d800216ea003cea5000300044f9801080030044003800101220aaa000c007017a08046268cbf000e02f4100800d0002313477080dd0092006c6c982cb0442022c018820d17123654026801d024e038c6ee401d817a080402d80570cf23db40028b5903463d043898a87007e4cda006c001000e02f4626804900360804165823703ee09d41398c771f7201d405e8679000a088401982030c2a021c2ec8f6d150e4cdc5ac924901f6026a000c0070036364c01a81e10e8e1e3405e82010596002c1108c4d01ba029c83a90851e82000400680e1039a1bd4041829305823cf2000c007017a080402480a7001603744c3801d25ae041424180011f2e0a34040931d017d007600380bd130e19547a08ee10092364c01a81e10e8e207c100823703ee09d463b861500ea46ac07d94eb0656381ca188dfe8037001c165801b003a096c01780bd01c6292c089402f800e02f4165801b003a096c0248201046e07dc13a827318ee00bc7dc80338442073448c402f817a08047dc8049017a08040fb8c7700ea001417b8221040618549a6802f210e066c9198009062615bc53f402fa9ce012a00ec01b000e02f41008005059611440058221189a012407a80a720ea421400680cd13de03840cb81cd1259003600380bd00163b840f187430df61d2438d87110e821be41008221009203d4053823703ee09d463b8615148e01d40e6849b092a0d5c641806b0e9a012c1f2803b013232f4a6f875f0366003200dc007017a19e41658007017a080400582212752096c4c380a720ea4214017956d041a0aa43a792d707e207340fd8243020a0c0400e82ad003500be00380bd0016037411082010c2a00bc018ca510e0614ac96a402f800e02f406e80310092029c4c3820105ee07dc13a8c7700f60d5c2fb801b828a1d32003c011010a001c017953f010a001c00d802f00aa00f40e680ff00c203740318b4b27f2019401982490a56312402183db06760244a2c8075011e04f44aa832b1bf100ce0e680630066056c106897703520d3a032c0650b261664676876300f101966248a4d049200dc7b64055839a037434d81e90cee262c379816d048623fa01ec1cd00c2018c1008679197e4b5c5a5893506c64fe40898175027500be00d8007010a018c017817f042e4852017c085000e006c017801900c203740028063044200f437a806500aa164c2cc809e80ab3b34544805480cb421c16d805593de24b40cb80cc807b006403182210116037434d81e90cee12dc03c8d7b1a26021c01e83df129900f6030876302ee043a017c063040219e465f80948037001c04280ff00c20014031956d047600f40a38189039a0474862802f03fe006c0bf89251f51006e0e6801b01220e14a71861709c6019200dcc6703c21d2438882210c2a006c5419459182a41ec02a92d118f500be0e68189023a43140308063040200bc0f581f706ce32741a48195013900f611d8063010a55b4003806101fe0064016802f03fe25ec08d9087003605fc087401b8292088430a80731bd2006c19d83b301ae50842cf80d91fc9006ea71920700ea006c19592951c32317ca10402f81fe018c03e8200805b006433c84b70a6225ec017807501461c8c6be8106800f021403080ff01ba0014031803d000e025c036802d02fe085c10f80af07fa05a44958149009a368c0f180350e921c4403b833b10b201c40df8c1b019a01bc17a893880ef0734624808c805b018c5a593f900ee024410c83850702125c166802d089d01de0318b4b27f20734110808b0316138c18390fb12aa09e2036c085007a001c04b806101ba0014031801900da1bd424d85930b32027c110892b012605fc03b8c1a813f022c03c8d130486021c1088603288623fa04bc06101fe018c10080a7197e) (ReplayFast.packedGroup 5 0x18009002a037c00080bd000a006404480070042488c5e782bd17723e449274005801600060008005007a3db420b8016800b001400080150012000c08981cd00fa02340334005800a02240008009028e015402840058832000600180150012037c002800f001a004401e8d730066005c00086a90076029c2718680802300340078005002a002408f80030226014403e849727f225ec0538062801b005410d821d001a3f0c08f800f00d20014001801529f2044a007c021000a005408f80030436085410e800f02ca0042007c21b043a0034011801e800b006c338859703fe16440448009002601643798015000a0734007817f0a65003e03d81cd0006037c0dc8b4b0c2e138c0b6890b010e0034110887f176a003c10182bd0ec9006e0448009002607340538532802b005405e80090006006c044807f0402009402f8d2518ae00842fd8053249d006e00a800b8012000c00580890042493ca5d83f30a42138c8a58082802b011c00e811f000600540048089092e012c624897b006e018200ac009002601640214013801200a401340098006047c00980091512006a009c11f0026002600a8009003302f433c4009802a1a6c00180890012037c00c802b0b220084028802d005e08840bf804e805f35ec033402d823e0054324931100ea01b4016402b802a19e2004c015001219e2012c20125ae01fa00ac4510032001408f8003002a06e406f8089004a00ac05e826b006229a40cb84aa8057000c00c80150112037c02e80a7009d009608f8003002a0224249801901be01bc4bd922b219e017465f89870442185405391ab03aa345400340158032114408f84c3000a000c00a8579017a022401280730bc200ac789934f27e6001c3538b9f061a19f4a1280b7203a2a3a015c0510042165c2c880bd0a4e00ac0518070805744c406e8019044200bc0bb8062804b19c40ff80fc802b080400a808904020064001806f03ee01d411086150042012c9278049014e51b200ad2d700d5004e001849a801302f4023400380ae00ac004808900a2016c01f83b30006085c02280090b32164c04880af014605fc009816902e63ea4145923f0b02009401c40038012166c044811f00ae024405e803500a2016c01f83b3245601bc002802b0af2088430a85bd042243ec00a835b226a16d4001800f008201341458c1f0c62058437780c11786308a00ac06f002a014202dc0090112015c05e80510056016c10b817f123e018a02dc0090b36022408f8091017a00d42cc859300a20884045805b21f63f5a02bc1ff001100d619d803d006335cc000402f923201e200acf2900cd0006019802f002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31902 : (runProg 6 (evenMask 217) (s31902,get4 s31902 0) p31902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h42 h68 h78 h82 h84 h86 h88 h92 h104 h106 h122 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,Z7783,(R u1 Z3 1)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R (R Z4858 u72 72) u96 96) u126 126),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨(R u42 Z2138 42),(R Z5778 u126 126),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6977 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4036 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1393,Z5043,Z1393,Z1393⟩,⟨Z2275,(R Z6102 u82 82),Z2275,Z2275⟩,⟨(R u63 Z3125 63),(R Z7166 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4392 u26 26),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1750,(R Z5497 u87 87),Z1750,Z1750⟩,⟨(R Z2479 u40 40),Z6558,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3325,(R (R (R Z7382 u40 40) u104 104) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z716 78),(R Z4640 u120 120),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1906,(R (R Z5580 u26 26) u126 126),Z1906,Z1906⟩,⟨Z2659,(R (R (R Z6772 u40 40) u68 68) u104 104),Z2659,Z2659⟩,⟨Z3585,(R (R Z7684 u92 92) u122 122),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3826,Z7815,(R u65 Z27 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4960 u87 87),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 Z2155 42),(R (R Z5815 u120 120) u126 126),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u113 Z2958 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z4088,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1467,(R (R Z5427 u26 26) u87 87),Z1467,Z1467⟩,⟨Z2303,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2303,Z2303⟩,⟨Z3190,(R (R Z7236 u82 82) u92 92),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z556 79),Z4440,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1788,(R Z5515 u26 26),Z1788,Z1788⟩,⟨(R u113 Z2526 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,(R (R Z7470 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4728 u120 120) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1941,(R Z5614 u120 120),Z1941,Z1941⟩,⟨(R u49 Z2701 49),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3633,(R (R Z7714 u40 40) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R (R (R Z7832 u40 40) u104 104) u122 122),(R u1 Z44 1)⟩,⟨Z1273,(R Z4977 u26 26),Z1273,Z1273⟩,⟨Z2219,(R (R Z5927 u40 40) u104 104),Z2219,Z2219⟩,⟨(R u63 Z3037 63),Z7029,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4324 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R (R Z1525 u14 14) u22 22) u26 26),(R Z5445 u87 87),(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R (R Z1525 u14 14) u22 22) u26 26)⟩,⟨Z2345,(R (R Z6324 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4517 u96 96),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1822,(R (R Z5534 u26 26) u96 96),Z1822,Z1822⟩,⟨(R u49 Z2545 49),(R (R Z6646 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R Z7639 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4799 u26 26) u72 72) u87 87),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1971 u104 104),Z5678,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2750,(R (R (R Z6867 u40 40) u68 68) u104 104),Z2750,Z2750⟩,⟨Z3670,Z7743,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3886,(R Z7851 u122 122),(R Z139 u68 68)⟩,⟨Z1349,(R Z5010 u96 96),Z1349,Z1349⟩,⟨Z2250,Z6030,Z2250,Z2250⟩,⟨Z3085,(R (R Z7130 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4368 u87 87) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1630 u24 24),(R (R (R Z5463 u87 87) u96 96) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u78 Z2383 78),(R Z6462 u92 92),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u63 Z3266 63),Z7297,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4581,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5554 u26 26),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2607 49),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3524,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4817 u26 26) u72 72),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2028 u104 104),(R Z5741 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2806,(R (R Z6905 u82 82) u92 92),Z2806,Z2806⟩,⟨Z3724,Z7760,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R Z7795 u122 122),(R u1 Z8 1)⟩,⟨(R Z1046 u22 22),(R Z4874 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2142 42),(R Z5783 u120 120),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u49 Z2917 49),Z6982,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4064 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1413,Z5052,Z1413,Z1413⟩,⟨Z2285,(R (R Z6142 u40 40) u104 104),Z2285,Z2285⟩,⟨(R u63 Z3140 63),(R (R Z7190 u82 82) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4404 u26 26),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1759 u106 106),(R Z5501 u87 87),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2502 u104 104),Z6570,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3341,Z7444,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z720 78),(R Z4684 u120 120),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1918,(R (R Z5584 u26 26) u120 120),Z1918,Z1918⟩,⟨(R Z2671 u20 20),(R (R (R Z6786 u40 40) u68 68) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3595,Z7691,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z7820 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R Z1153 u24 24),(R Z4964 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2159 42),(R Z5856 u126 126),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u42 Z2977 42),Z7012,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z4100,(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1479,(R Z5431 u87 87),Z1479,Z1479⟩,⟨Z2316,(R Z6218 u82 82),Z2316,Z2316⟩,⟨Z3196,(R Z7248 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z573,Z4456,Z573,Z573⟩,⟨Z1798,(R Z5519 u26 26),Z1798,Z1798⟩,⟨(R u113 Z2530 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3403,(R Z7567 u92 92),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z746 79),(R Z4738 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1945 u40 40),Z5648,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2713 49),(R Z6846 u68 68),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3642,Z7718,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7836 u122 122),(R u65 Z70 65)⟩,⟨Z1283,Z4982,Z1283,Z1283⟩,⟨Z2237,(R Z5978 u68 68),Z2237,Z2237⟩,⟨(R u127 Z3051 127),(R Z7036 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4332 u87 87),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5450 u87 87),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2350,Z6410,Z2350,Z2350⟩,⟨(R u127 Z3251 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R Z4524 u96 96),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z1832,(R (R (R Z5539 u26 26) u96 96) u120 120),Z1832,Z1832⟩,⟨(R u49 Z2549 49),(R (R (R Z6650 u40 40) u104 104) u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,(R Z7643 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4803 u72 72) u87 87),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1975,(R Z5712 u96 96),Z1975,Z1975⟩,⟨Z2761,(R Z6871 u68 68),Z2761,Z2761⟩,⟨Z3683,(R (R Z7748 u40 40) u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z154,Z3934,Z154,Z154⟩,⟨Z1356,Z5017,Z1356,Z1356⟩,⟨(R u42 Z2254 42),(R Z6054 u92 92),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3091,(R (R Z7138 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z452 65),(R Z4375 u26 26),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5469 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6486 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),Z7354,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4588 u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1871,(R (R Z5558 u26 26) u126 126),Z1871,Z1871⟩,⟨(R u113 Z2622 113),(R Z6738 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3540,(R (R Z7666 u92 92) u122 122),Z3540,Z3540⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z4823 u26 26) u72 72) u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u42 Z2086 42),(R (R Z5749 u96 96) u126 126),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z2815 63),(R Z6912 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3738,Z7764,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R (R Z7800 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u86 Z1059 86),(R (R Z4903 u72 72) u126 126),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u42 Z2146 42),(R (R Z5787 u120 120) u126 126),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u49 Z2927 49),(R Z6991 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z244,Z4072,Z244,Z244⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5056 u126 126),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2289 u106 106),Z6162,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3165 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4413 u26 26),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1763 u106 106),(R (R Z5505 u87 87) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2509 49),Z6578,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R Z7452 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z726 15),(R Z4700 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1923,(R Z5598 u96 96),Z1923,Z1923⟩,⟨(R u84 Z2682 84),(R (R Z6820 u68 68) u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3613,(R Z7696 u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R (R Z7824 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R Z1257 u26 26),(R (R Z4968 u26 26) u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2198,(R Z5862 u126 126),Z2198,Z2198⟩,⟨Z3018,(R (R Z7017 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z300,(R Z4120 u126 126),Z300,Z300⟩,⟨Z1494,(R Z5437 u87 87),Z1494,Z1494⟩,⟨Z2326,Z6251,Z2326,Z2326⟩,⟨Z3200,(R Z7252 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z582,(R Z4472 u96 96),Z582,Z582⟩,⟨Z1812,(R Z5523 u26 26),Z1812,Z1812⟩,⟨(R u113 Z2535 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,(R (R Z7613 u40 40) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z750 79),(R Z4742 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1956,(R Z5654 u96 96),Z1956,Z1956⟩,⟨(R u113 Z2731 113),(R Z6851 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3653,(R Z7729 u122 122),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R Z7841 u122 122),(R u1 Z91 1)⟩,⟨Z1320,(R Z4990 u126 126),Z1320,Z1320⟩,⟨Z2242,(R Z5998 u68 68),Z2242,Z2242⟩,⟨(R u127 Z3062 127),(R Z7047 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4340 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5454 u87 87) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2356,Z6426,Z2356,Z2356⟩,⟨(R u127 Z3257 127),(R (R Z7282 u82 82) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4540 u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1839 u40 40),(R Z5543 u26 26),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2570 113),Z6690,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3501,(R Z7647 u92 92),Z3501,Z3501⟩⟩,⟨⟨Z811,(R (R Z4809 u72 72) u87 87),Z811,Z811⟩,⟨(R Z2001 u40 40),(R (R Z5716 u96 96) u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2770,(R (R Z6880 u68 68) u122 122),Z2770,Z2770⟩,⟨Z3707,(R (R Z7752 u40 40) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z3994 u26 26) u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1367,Z5021,Z1367,Z1367⟩,⟨(R u42 Z2258 42),Z6070,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3105,(R (R Z7154 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u42 Z474 42),(R (R Z4379 u26 26) u96 96),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5475 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6506 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7361 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u78 Z707 78),Z4608,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1886,(R (R Z5565 u26 26) u126 126),Z1886,Z1886⟩,⟨(R u113 Z2633 113),(R (R Z6747 u68 68) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3555,(R (R (R Z7670 u40 40) u92 92) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R Z938 u20 20),(R Z4828 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2122,Z5757,Z2122,Z2122⟩,⟨(R u127 Z2849 127),(R (R Z6925 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3756,(R (R Z7769 u40 40) u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3814,Z7804,(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4955 u87 87) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2151 42),(R Z5810 u126 126),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2952 113),Z6996,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4084,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1456,(R (R Z5421 u26 26) u87 87),Z1456,Z1456⟩,⟨Z2293,(R Z6196 u82 82),Z2293,Z2293⟩,⟨Z3184,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z545 79),Z4424,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1774,(R Z5509 u26 26),Z1774,Z1774⟩,⟨(R u49 Z2518 49),(R Z6598 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R Z7460 u122 122),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z732 15),Z4716,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1931,(R (R Z5605 u96 96) u120 120),Z1931,Z1931⟩,⟨(R u84 Z2689 84),(R (R (R Z6828 u68 68) u92 92) u122 122),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3617,Z7710,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R (R Z7828 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z1264,(R Z4973 u26 26),Z1264,Z1264⟩,⟨Z2214,(R (R Z5872 u120 120) u126 126),Z2214,Z2214⟩,⟨(R u63 Z3025 63),(R (R (R Z7021 u40 40) u104 104) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4319 u87 87),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1499,(R Z5441 u87 87),Z1499,Z1499⟩,⟨Z2330,Z6310,Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z590,Z4492,Z590,Z590⟩,⟨Z1817,(R Z5530 u26 26),Z1817,Z1817⟩,⟨Z2541,(R (R Z6642 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3462,(R Z7629 u122 122),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z754 79),(R Z4747 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1967,Z5670,Z1967,Z1967⟩,⟨(R u113 Z2739 113),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3660,Z7735,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R Z7847 u122 122),(R u65 Z127 65)⟩,⟨(R (R Z1339 u82 82) u122 122),(R Z5006 u96 96),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨(R u42 Z2246 42),(R Z6018 u68 68),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3075,(R (R Z7061 u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4360 u87 87) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5459 u87 87) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u42 Z2365 42),(R Z6450 u92 92),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3261 127),(R (R Z7289 u82 82) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4568,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1847,(R Z5549 u26 26),Z1847,Z1847⟩,⟨(R u49 Z2595 49),(R Z6713 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3517,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4813 u26 26) u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2019,(R Z5721 u96 96),Z2019,Z2019⟩,⟨(R Z2779 u22 22),(R (R Z6894 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3718,Z7756,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4006 u72 72) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1388 u92 92),(R Z5026 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2262,(R (R Z6076 u40 40) u104 104),Z2262,Z2262⟩,⟨(R (R Z3121 u92 92) u122 122),Z7158,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4385 u26 26),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u42 Z1723 42),(R Z5486 u87 87),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2475 u40 40),(R (R Z6541 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3318,(R Z7369 u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z712 78),Z4628,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1899,(R (R Z5576 u26 26) u126 126),Z1899,Z1899⟩,⟨Z2647,(R (R Z6758 u68 68) u82 82),Z2647,Z2647⟩,⟨Z3572,(R Z7674 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z4849 u72 72) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2133 u106 106),(R Z5765 u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2880 u40 40),(R Z6972 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3761,(R (R Z7779 u40 40) u104 104),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,Z7784,(R u1 Z4 1)⟩,⟨Z1023,(R Z4866 u72 72),Z1023,Z1023⟩,⟨(R u42 Z2139 42),Z5779,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6978 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4040 u72 72) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1400,Z5045,Z1400,Z1400⟩,⟨Z2276,Z6130,Z2276,Z2276⟩,⟨(R u63 Z3127 63),(R Z7169 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,(R Z4398 u26 26),Z512,Z512⟩,⟨Z1751,(R (R Z5498 u87 87) u126 126),Z1751,Z1751⟩,⟨Z2492,Z6564,Z2492,Z2492⟩,⟨Z3326,(R Z7387 u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z717 78),(R Z4648 u126 126),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1907,(R (R Z5581 u26 26) u120 120),Z1907,Z1907⟩,⟨Z2664,(R Z6773 u68 68),Z2664,Z2664⟩,⟨Z3586,(R (R Z7687 u92 92) u122 122),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R Z7817 u122 122),(R u65 Z28 65)⟩,⟨Z1141,(R Z4961 u87 87),Z1141,Z1141⟩,⟨(R u42 Z2156 42),(R Z5816 u126 126),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2966,Z7004,Z2966,Z2966⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z4090,(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1470,(R (R (R Z5428 u26 26) u87 87) u120 120),Z1470,Z1470⟩,⟨Z2304,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2304,Z2304⟩,⟨Z3192,(R (R (R Z7237 u82 82) u92 92) u122 122),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z557 79),Z4446,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1789,(R Z5516 u26 26),Z1789,Z1789⟩,⟨(R u113 Z2527 113),Z6622,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z7472 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z743 79),(R Z4732 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1942,Z5615,Z1942,Z1942⟩,⟨(R u49 Z2705 49),(R Z6842 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3635,(R (R Z7715 u40 40) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7833,(R u1 Z45 1)⟩,⟨Z1274,(R (R Z4978 u26 26) u126 126),Z1274,Z1274⟩,⟨Z2224,(R Z5954 u68 68),Z2224,Z2224⟩,⟨(R u127 Z3045 127),(R Z7030 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z354,(R (R Z4325 u87 87) u96 96),Z354,Z354⟩,⟨(R (R (R Z1526 u14 14) u22 22) u26 26),(R Z5446 u87 87),(R (R (R Z1526 u14 14) u22 22) u26 26),(R (R (R Z1526 u14 14) u22 22) u26 26)⟩,⟨Z2347,Z6342,Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4519 u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1826,(R (R Z5536 u26 26) u96 96),Z1826,Z1826⟩,⟨(R u49 Z2546 49),(R (R Z6647 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,(R Z7640 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4800 u72 72) u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1972 u104 104),Z5700,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2753,(R (R (R (R Z6868 u40 40) u68 68) u104 104) u122 122),Z2753,Z2753⟩,⟨Z3672,Z7744,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z146,(R Z3894 u72 72),Z146,Z146⟩,⟨Z1350,(R (R Z5011 u96 96) u126 126),Z1350,Z1350⟩,⟨Z2251,(R Z6034 u82 82),Z2251,Z2251⟩,⟨Z3086,Z7131,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),(R Z4370 u26 26),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1631 u24 24),(R Z5464 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u78 Z2389 78),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u63 Z3267 63),Z7298,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4583,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1868 u68 68),(R Z5555 u26 26),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2609 49),(R Z6726 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3536,(R Z7662 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4820 u26 26) u72 72),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2029,(R (R Z5746 u96 96) u126 126),Z2029,Z2029⟩,⟨(R u63 Z2808 63),(R Z6907 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3730,Z7761,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R (R Z7797 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R Z1048 u22 22),(R Z4894 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2143 42),Z5784,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u49 Z2920 49),Z6984,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4065 u26 26),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5053 u126 126),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2286,(R (R Z6143 u40 40) u104 104),Z2286,Z2286⟩,⟨(R u127 Z3162 127),(R Z7192 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4408 u26 26),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1760 u106 106),(R (R Z5502 u87 87) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2503,(R (R Z6574 u40 40) u104 104),Z2503,Z2503⟩,⟨Z3351,Z7445,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z721 78),Z4688,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1919,(R (R (R Z5585 u26 26) u120 120) u126 126),Z1919,Z1919⟩,⟨(R Z2672 u20 20),(R (R (R Z6811 u40 40) u68 68) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3601,Z7692,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R (R Z7821 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R Z1154 u24 24),(R (R Z4965 u87 87) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2162 42),Z5858,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u42 Z2979 42),Z7014,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u78 Z291 78),Z4108,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1482,(R (R Z5432 u87 87) u96 96),Z1482,Z1482⟩,⟨Z2318,(R Z6222 u82 82),Z2318,Z2318⟩,⟨Z3197,(R Z7249 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z579,(R Z4460 u120 120),Z579,Z579⟩,⟨Z1799,(R (R Z5520 u26 26) u126 126),Z1799,Z1799⟩,⟨(R u113 Z2531 113),(R (R Z6633 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,(R (R Z7590 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z747 79),(R Z4739 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1946 u40 40),(R Z5649 u126 126),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2718 49),(R (R Z6847 u68 68) u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3644,(R Z7722 u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3875,Z7837,(R (R Z87 u68 68) u82 82)⟩,⟨Z1285,Z4986,Z1285,Z1285⟩,⟨Z2238,(R (R Z5982 u68 68) u92 92),Z2238,Z2238⟩,⟨(R u127 Z3056 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4333 u87 87),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R Z5451 u87 87) u120 120),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2351,Z6414,Z2351,Z2351⟩,⟨(R u127 Z3252 127),(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,(R Z4532 u96 96),Z618,Z618⟩,⟨Z1833,(R (R Z5540 u26 26) u96 96),Z1833,Z1833⟩,⟨(R u49 Z2550 49),(R (R (R Z6651 u40 40) u104 104) u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,(R Z7644 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z4804 u72 72) u87 87),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1976 u104 104),(R Z5713 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2764,(R (R Z6873 u68 68) u122 122),Z2764,Z2764⟩,⟨Z3684,(R (R Z7749 u40 40) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z156,Z3959,Z156,Z156⟩,⟨Z1361,(R Z5018 u120 120),Z1361,Z1361⟩,⟨(R u42 Z2255 42),Z6062,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3092,(R (R Z7145 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z455,(R Z4376 u26 26),Z455,Z455⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5470 u87 87) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6490 u92 92) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z7355 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u78 Z703 78),Z4592,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1873,(R Z5560 u26 26),Z1873,Z1873⟩,⟨(R u113 Z2623 113),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3542,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3542,Z3542⟩⟩,⟨⟨Z917,(R (R Z4824 u26 26) u72 72),Z917,Z917⟩,⟨(R u42 Z2087 42),(R (R Z5750 u96 96) u120 120),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u63 Z2820 63),(R Z6913 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3739,(R Z7765 u122 122),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R (R Z7801 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R Z1075 u87 87),(R (R Z4952 u26 26) u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2147 42),(R Z5788 u126 126),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u49 Z2929 49),Z6993,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z247,(R Z4077 u96 96),Z247,Z247⟩,⟨Z1447,(R (R Z5418 u26 26) u87 87),Z1447,Z1447⟩,⟨(R Z2290 u106 106),(R Z6182 u82 82),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u127 Z3166 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4415 u26 26),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1765,(R (R Z5506 u87 87) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2510 49),Z6580,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,(R (R Z7454 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z727 15),Z4704,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1924,(R Z5599 u96 96),Z1924,Z1924⟩,⟨(R u84 Z2683 84),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3614,(R (R Z7698 u40 40) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3849,(R (R Z7825 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R Z1259 u26 26),(R Z4969 u26 26),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2203,(R Z5865 u126 126),Z2203,Z2203⟩,⟨(R u63 Z3019 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4314 u26 26) u87 87),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1495,(R Z5438 u87 87),Z1495,Z1495⟩,⟨Z2327,(R (R Z6266 u40 40) u104 104),Z2327,Z2327⟩,⟨Z3201,(R Z7253 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z585,Z4476,Z585,Z585⟩,⟨Z1813,(R Z5527 u26 26),Z1813,Z1813⟩,⟨(R u113 Z2537 113),(R (R Z6638 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3436,(R (R Z7614 u40 40) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z751 79),(R Z4743 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1957,(R Z5658 u96 96),Z1957,Z1957⟩,⟨(R u113 Z2732 113),(R (R Z6855 u68 68) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3654,(R Z7731 u122 122),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7842 u122 122),(R u1 Z92 1)⟩,⟨(R (R Z1335 u82 82) u92 92),Z4993,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u42 Z2243 42),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3063 127),(R Z7048 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4353 u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5455 u87 87) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u42 Z2359 42),Z6438,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3258 127),(R Z7285 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4544 u96 96) u120 120),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1840 u40 40),(R Z5545 u26 26),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2573 113),Z6702,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3503,(R Z7648 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5717 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2775 u22 22),(R (R Z6882 u68 68) u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3708,(R (R (R Z7753 u40 40) u104 104) u122 122),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z3996 u26 26) u72 72),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1381,Z5023,Z1381,Z1381⟩,⟨Z2259,(R (R Z6073 u40 40) u104 104),Z2259,Z2259⟩,⟨Z3114,(R (R Z7155 u40 40) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4382 u26 26),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5477 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6534,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4612 u120 120),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1894,(R Z5573 u26 26),Z1894,Z1894⟩,⟨(R u113 Z2634 113),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3557,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R Z940 u20 20),(R Z4836 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2125,(R Z5758 u120 120),Z2125,Z2125⟩,⟨(R (R Z2855 u87 87) u120 120),Z6930,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3758,(R (R Z7776 u40 40) u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,Z7810,(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4956 u87 87),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2152 42),Z5812,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2953 113),Z6997,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z270 u22 22),Z4085,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1464,(R (R Z5422 u26 26) u87 87),Z1464,Z1464⟩,⟨(R Z2294 u106 106),(R Z6198 u82 82),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3185,(R (R Z7232 u82 82) u92 92),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z550 79),(R Z4428 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1782,(R (R Z5510 u26 26) u96 96),Z1782,Z1782⟩,⟨(R u49 Z2519 49),(R Z6600 u122 122),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3378,(R (R Z7461 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z733 15),(R Z4718 u126 126),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1932,(R (R Z5607 u96 96) u126 126),Z1932,Z1932⟩,⟨(R u84 Z2693 84),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3618,(R Z7711 u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R (R (R Z7829 u40 40) u104 104) u122 122),(R u1 Z41 1)⟩,⟨Z1265,(R Z4974 u26 26),Z1265,Z1265⟩,⟨Z2215,Z5883,Z2215,Z2215⟩,⟨(R u63 Z3030 63),Z7022,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4320 u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1500,(R (R Z5442 u87 87) u126 126),Z1500,Z1500⟩,⟨Z2338,Z6318,Z2338,Z2338⟩,⟨(R u63 Z3237 63),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z595,Z4500,Z595,Z595⟩,⟨Z1818,(R (R Z5531 u26 26) u126 126),Z1818,Z1818⟩,⟨(R u49 Z2542 49),(R (R Z6643 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3464,(R Z7633 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4748 u72 72) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1968,(R Z5671 u126 126),Z1968,Z1968⟩,⟨(R u113 Z2743 113),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3661,Z7736,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R Z7848 u122 122),(R u65 Z128 65)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R Z5007 u96 96),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z2247,(R Z6022 u68 68),Z2247,Z2247⟩,⟨Z3079,(R (R Z7075 u40 40) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z437 65),(R Z4364 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1619,(R (R Z5460 u87 87) u96 96),Z1619,Z1619⟩,⟨(R Z2372 u14 14),(R Z6451 u92 92),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨(R u127 Z3263 127),(R Z7290 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4572,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1852,(R (R Z5550 u26 26) u126 126),Z1852,Z1852⟩,⟨(R u49 Z2596 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3519,(R Z7654 u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4814 u26 26) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2024 u104 104),(R (R Z5722 u96 96) u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u86 Z2789 86),Z6895,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3719,Z7757,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4008 u72 72) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1389 u92 92),Z5027,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2267,Z6084,Z2267,Z2267⟩,⟨(R Z3122 u92 92),Z7160,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4386 u26 26),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u42 Z1726 42),(R Z5494 u87 87),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2476 u40 40),(R (R Z6542 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3320,(R (R Z7370 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z713 78),Z4632,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1900,(R Z5577 u26 26),Z1900,Z1900⟩,⟨Z2652,(R (R Z6759 u68 68) u82 82),Z2652,Z2652⟩,⟨Z3575,(R (R Z7677 u92 92) u122 122),Z3575,Z3575⟩⟩,⟨⟨(R u84 Z953 84),(R (R Z4850 u72 72) u96 96),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2134 u106 106),Z5775,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2881 u24 24),(R Z6974 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3762,(R (R Z7780 u40 40) u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,Z7788,(R u1 Z5 1)⟩,⟨Z1037,(R (R Z4867 u72 72) u126 126),Z1037,Z1037⟩,⟨(R u42 Z2140 42),(R Z5780 u120 120),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2912,(R Z6980 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z227 65),(R Z4044 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1401,(R Z5046 u126 126),Z1401,Z1401⟩,⟨Z2277,Z6134,Z2277,Z2277⟩,⟨(R u63 Z3128 63),(R Z7178 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4400 u26 26),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1754,(R Z5499 u87 87),Z1754,Z1754⟩,⟨Z2493,(R Z6566 u122 122),Z2493,Z2493⟩,⟨Z3328,Z7390,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z718 78),Z4676,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1912,(R Z5582 u26 26),Z1912,Z1912⟩,⟨(R Z2669 u20 20),(R (R Z6778 u68 68) u122 122),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3589,Z7689,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R (R Z7818 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R Z1150 u24 24),(R Z4962 u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2157 42),(R Z5834 u126 126),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u42 Z2968 42),(R (R Z7009 u40 40) u104 104),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u78 Z282 78),Z4092,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1471,(R (R Z5429 u26 26) u87 87),Z1471,Z1471⟩,⟨Z2312,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2312,Z2312⟩,⟨Z3194,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z562,Z4448,Z562,Z562⟩,⟨Z1796,(R Z5517 u26 26),Z1796,Z1796⟩,⟨(R u113 Z2528 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R (R (R Z7473 u40 40) u104 104) u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4736 u72 72) u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1943,(R Z5616 u126 126),Z1943,Z1943⟩,⟨(R u49 Z2706 49),(R Z6843 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R (R Z7716 u40 40) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7834,(R u65 Z66 65)⟩,⟨Z1277,(R Z4980 u96 96),Z1277,Z1277⟩,⟨Z2230,(R (R Z5962 u68 68) u82 82),Z2230,Z2230⟩,⟨(R u127 Z3049 127),Z7032,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z364,(R (R Z4327 u87 87) u96 96),Z364,Z364⟩,⟨(R u86 Z1531 86),(R Z5448 u87 87),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2348,(R Z6346 u122 122),Z2348,Z2348⟩,⟨(R u127 Z3249 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R Z4520 u96 96),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1827,(R (R Z5537 u26 26) u96 96),Z1827,Z1827⟩,⟨(R u49 Z2547 49),(R (R Z6648 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,(R Z7641 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4801 u72 72) u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1973 u104 104),(R (R Z5706 u120 120) u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2755,(R Z6869 u68 68),Z2755,Z2755⟩,⟨Z3677,Z7746,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z150,(R Z3918 u26 26),Z150,Z150⟩,⟨Z1351,Z5012,Z1351,Z1351⟩,⟨Z2252,Z6042,Z2252,Z2252⟩,⟨Z3087,Z7132,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z449 65),(R Z4372 u26 26),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1659,(R Z5467 u87 87),Z1659,Z1659⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R (R Z6468 u40 40) u92 92) u104 104),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u63 Z3268 63),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4584,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5556 u26 26) u120 120),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2610 49),(R Z6729 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3538,(R Z7663 u92 92),Z3538,Z3538⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z4821 u26 26) u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2083,(R (R Z5747 u96 96) u120 120),Z2083,Z2083⟩,⟨(R u63 Z2811 63),(R Z6909 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3733,(R Z7762 u122 122),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3794,(R (R Z7798 u40 40) u104 104),(R u1 Z14 1)⟩,⟨(R u86 Z1057 86),(R (R Z4897 u72 72) u126 126),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2144 42),(R Z5785 u126 126),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u49 Z2921 49),(R (R Z6985 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4067 u26 26),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5054 u120 120),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2287,(R (R Z6144 u40 40) u104 104),Z2287,Z2287⟩,⟨(R u127 Z3163 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4410 u26 26) u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1761,(R (R Z5503 u87 87) u120 120),Z1761,Z1761⟩,⟨(R Z2504 u104 104),(R (R Z6575 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3352,(R (R Z7446 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z722 78),(R Z4692 u126 126),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1920,(R (R Z5586 u26 26) u126 126),Z1920,Z1920⟩,⟨(R Z2673 u20 20),(R (R Z6818 u68 68) u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3602,Z7693,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R (R (R Z7822 u40 40) u104 104) u122 122),(R u65 Z34 65)⟩,⟨Z1155,(R Z4966 u26 26),Z1155,Z1155⟩,⟨Z2189,(R Z5859 u126 126),Z2189,Z2189⟩,⟨(R u42 Z2982 42),(R Z7015 u122 122),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4112 u120 120),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1490,(R Z5433 u87 87),Z1490,Z1490⟩,⟨Z2319,(R Z6226 u82 82),Z2319,Z2319⟩,⟨Z3198,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z580,Z4464,Z580,Z580⟩,⟨Z1800,(R (R Z5521 u26 26) u96 96),Z1800,Z1800⟩,⟨(R u113 Z2532 113),(R (R Z6634 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,(R (R Z7598 u40 40) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4740 u72 72) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1950 u40 40),(R Z5650 u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2719 49),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3649,Z7724,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7838,Z88⟩,⟨Z1286,Z4987,Z1286,Z1286⟩,⟨Z2240,(R Z5990 u68 68),Z2240,Z2240⟩,⟨(R u127 Z3057 127),(R Z7043 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4335 u87 87),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1553,(R Z5452 u87 87),Z1553,Z1553⟩,⟨(R u42 Z2353 42),Z6418,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3253 127),(R Z7278 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4536 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1834,(R (R (R Z5541 u26 26) u96 96) u126 126),Z1834,Z1834⟩,⟨(R u49 Z2551 49),(R (R (R Z6652 u40 40) u104 104) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z4807 u72 72) u87 87),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1977,(R (R Z5714 u96 96) u120 120),Z1977,Z1977⟩,⟨Z2765,(R Z6875 u68 68),Z2765,Z2765⟩,⟨Z3686,(R (R Z7750 u40 40) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z159,(R Z3976 u72 72),Z159,Z159⟩,⟨Z1364,Z5019,Z1364,Z1364⟩,⟨(R u42 Z2256 42),Z6064,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3094,(R (R Z7152 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z459,(R (R Z4377 u26 26) u96 96),Z459,Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5471 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6502,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z7356,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u78 Z704 78),Z4600,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1874,(R Z5562 u26 26),Z1874,Z1874⟩,⟨(R u113 Z2624 113),(R Z6742 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3543,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3543,Z3543⟩⟩,⟨⟨Z934,(R (R (R Z4825 u26 26) u72 72) u126 126),Z934,Z934⟩,⟨Z2099,(R (R (R Z5751 u96 96) u120 120) u126 126),Z2099,Z2099⟩,⟨(R u63 Z2826 63),Z6922,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3741,(R Z7767 u122 122),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R (R (R Z7802 u40 40) u104 104) u122 122),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4953 u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2148 42),Z5805,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u49 Z2930 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z251,(R Z4079 u96 96),Z251,Z251⟩,⟨Z1452,(R (R Z5419 u26 26) u87 87),Z1452,Z1452⟩,⟨(R Z2291 u106 106),(R (R Z6186 u82 82) u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3175 u126 126),(R (R Z7228 u82 82) u92 92),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4418 u26 26) u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1770,(R (R (R Z5507 u87 87) u120 120) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2514 49),Z6586,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,Z7455,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z728 15),(R Z4708 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1929,(R Z5603 u96 96),Z1929,Z1929⟩,⟨Z2687,(R (R Z6823 u68 68) u92 92),Z2687,Z2687⟩,⟨Z3615,(R (R Z7705 u40 40) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R (R (R Z7826 u40 40) u104 104) u122 122),(R u1 Z38 1)⟩,⟨(R Z1260 u26 26),(R Z4970 u26 26),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2211,(R Z5869 u120 120),Z2211,Z2211⟩,⟨(R u63 Z3023 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4316 u26 26) u87 87),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1496,(R Z5439 u87 87),Z1496,Z1496⟩,⟨Z2328,Z6298,Z2328,Z2328⟩,⟨Z3203,(R Z7254 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z587,Z4480,Z587,Z587⟩,⟨Z1814,(R Z5528 u26 26),Z1814,Z1814⟩,⟨(R u113 Z2538 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,(R (R Z7616 u40 40) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z752 79),(R Z4745 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1958,Z5663,Z1958,Z1958⟩,⟨(R u113 Z2733 113),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3656,Z7733,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7845 u122 122),(R u1 Z104 1)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),(R Z5002 u96 96),(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨(R u42 Z2244 42),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3071,(R Z7049 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),(R Z4355 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5456 u87 87) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u42 Z2360 42),Z6442,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3259 127),(R (R Z7286 u82 82) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4548 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1844 u40 40),(R Z5547 u26 26),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6706 u122 122),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3505,(R Z7650 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4811 u72 72) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,(R Z5719 u96 96),Z2015,Z2015⟩,⟨(R Z2777 u22 22),(R Z6884 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3710,Z7754,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z194,(R Z4000 u72 72),Z194,Z194⟩,⟨Z1382,Z5024,Z1382,Z1382⟩,⟨Z2260,(R (R Z6074 u40 40) u104 104),Z2260,Z2260⟩,⟨(R (R Z3119 u92 92) u122 122),(R (R Z7156 u40 40) u104 104),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4383 u26 26),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5479 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6536,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),Z7364,(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z709 78),Z4616,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1896,(R (R Z5574 u26 26) u120 120),Z1896,Z1896⟩,⟨(R u113 Z2635 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3559,(R (R (R (R Z7672 u40 40) u92 92) u104 104) u122 122),Z3559,Z3559⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4837 u72 72) u126 126),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2130 u106 106),Z5759,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2860,(R (R Z6939 u40 40) u104 104),Z2860,Z2860⟩,⟨Z3759,(R (R Z7777 u40 40) u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R Z7811 u122 122),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4957 u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2153 42),(R Z5813 u126 126),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u113 Z2955 113),Z6999,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4086,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1465,(R (R Z5423 u26 26) u87 87),Z1465,Z1465⟩,⟨Z2295,(R Z6202 u82 82),Z2295,Z2295⟩,⟨Z3186,(R (R Z7233 u82 82) u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z551 79),Z4432,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1786,(R Z5511 u26 26),Z1786,Z1786⟩,⟨(R u49 Z2524 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,Z7462,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z735 15),(R Z4720 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1933,Z5608,Z1933,Z1933⟩,⟨(R Z2694 u120 120),(R Z6839 u68 68),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3619,(R (R Z7712 u40 40) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R (R Z7830 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z1267,(R Z4975 u26 26),Z1267,Z1267⟩,⟨Z2217,(R Z5907 u92 92),Z2217,Z2217⟩,⟨(R u63 Z3031 63),Z7023,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4321 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1504,(R (R Z5443 u87 87) u96 96),Z1504,Z1504⟩,⟨Z2343,(R (R Z6322 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z7267 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z604,(R Z4504 u120 120),Z604,Z604⟩,⟨Z1820,(R (R Z5532 u26 26) u96 96),Z1820,Z1820⟩,⟨(R u49 Z2543 49),(R (R Z6644 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z758,(R Z4749 u72 72),Z758,Z758⟩,⟨Z1969,Z5675,Z1969,Z1969⟩,⟨(R u113 Z2744 113),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3663,(R (R Z7741 u40 40) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,Z7849,(R u65 Z129 65)⟩,⟨Z1341,(R Z5008 u96 96),Z1341,Z1341⟩,⟨Z2248,(R (R Z6026 u68 68) u122 122),Z2248,Z2248⟩,⟨Z3080,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4365 u87 87) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1628 u24 24),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2376,(R Z6454 u92 92),Z2376,Z2376⟩,⟨Z3264,(R (R Z7291 u82 82) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4576,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1858,(R Z5551 u26 26),Z1858,Z1858⟩,⟨(R u49 Z2597 49),(R Z6721 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,(R Z7655 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2025 u104 104),(R Z5723 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u86 Z2798 86),Z6897,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3721,(R Z7758 u122 122),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4012 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1390 u92 92),(R Z5028 u126 126),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2273,Z6090,Z2273,Z2273⟩,⟨(R (R Z3123 u92 92) u122 122),(R Z7162 u122 122),(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4387 u26 26),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u42 Z1727 42),(R Z5495 u87 87),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨Z2477,(R (R Z6543 u40 40) u104 104),Z2477,Z2477⟩,⟨Z3321,Z7375,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z714 78),Z4634,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1901,(R (R Z5578 u26 26) u120 120),Z1901,Z1901⟩,⟨Z2653,(R (R (R Z6763 u68 68) u82 82) u122 122),Z2653,Z2653⟩,⟨Z3581,(R (R Z7681 u92 92) u122 122),Z3581,Z3581⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z4855 u72 72) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2135,(R Z5776 u120 120),Z2135,Z2135⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6975 u40 40) u92 92) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3763,(R (R (R Z7781 u40 40) u104 104) u122 122),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R Z7790 u122 122),(R u1 Z6 1)⟩,⟨Z1038,(R Z4868 u72 72),Z1038,Z1038⟩,⟨(R u42 Z2141 42),(R Z5782 u126 126),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u49 Z2914 49),(R (R Z6981 u92 92) u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4048 u72 72) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1404,(R Z5051 u120 120),Z1404,Z1404⟩,⟨Z2278,Z6138,Z2278,Z2278⟩,⟨(R u63 Z3136 63),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4402 u26 26),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1757,(R (R Z5500 u87 87) u120 120),Z1757,Z1757⟩,⟨(R Z2501 u104 104),(R Z6568 u122 122),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3335,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z719 78),Z4680,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1917,(R (R Z5583 u26 26) u126 126),Z1917,Z1917⟩,⟨(R Z2670 u20 20),(R Z6783 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3591,(R (R Z7690 u40 40) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R (R Z7819 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R Z1151 u24 24),(R (R Z4963 u87 87) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2158 42),(R Z5837 u126 126),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u42 Z2971 42),Z7011,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u86 Z283 86),Z4098,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1473,(R (R (R Z5430 u26 26) u87 87) u126 126),Z1473,Z1473⟩,⟨Z2313,(R Z6210 u82 82),Z2313,Z2313⟩,⟨Z3195,(R (R Z7247 u82 82) u122 122),Z3195,Z3195⟩⟩,⟨⟨Z565,Z4452,Z565,Z565⟩,⟨Z1797,(R (R Z5518 u26 26) u120 120),Z1797,Z1797⟩,⟨(R u113 Z2529 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R Z7485 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4737 u26 26) u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1944,Z5623,Z1944,Z1944⟩,⟨(R u49 Z2707 49),(R Z6844 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,(R (R (R Z7717 u40 40) u104 104) u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,Z7835,(R u65 Z68 65)⟩,⟨Z1282,Z4981,Z1282,Z1282⟩,⟨Z2236,(R Z5970 u68 68),Z2236,Z2236⟩,⟨(R u127 Z3050 127),(R Z7033 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4328 u87 87) u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u78 Z1532 78),(R Z5449 u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u42 Z2349 42),Z6407,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3250 127),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R Z4522 u96 96),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z1828,(R (R Z5538 u26 26) u96 96),Z1828,Z1828⟩,⟨(R u49 Z2548 49),(R (R (R Z6649 u40 40) u104 104) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,(R (R Z7642 u92 92) u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1974 u104 104),(R Z5708 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2756,(R Z6870 u68 68),Z2756,Z2756⟩,⟨Z3680,(R Z7747 u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z152,(R Z3931 u96 96),Z152,Z152⟩,⟨Z1355,Z5015,Z1355,Z1355⟩,⟨(R u42 Z2253 42),Z6050,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3089,(R Z7136 u122 122),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z450 65),(R Z4374 u26 26),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5468 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6482 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),Z7353,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4587 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5557 u26 26),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2621 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3539,(R Z7665 u92 92),Z3539,Z3539⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z4822 u26 26) u72 72),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u42 Z2084 42),(R Z5748 u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z2814 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3735,Z7763,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R (R Z7799 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u86 Z1058 86),(R (R Z4900 u72 72) u126 126),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2145 42),(R Z5786 u120 120),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u49 Z2926 49),Z6990,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4068 u26 26),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5055 u120 120) u126 126),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2288,Z6158,Z2288,Z2288⟩,⟨(R u127 Z3164 127),(R Z7216 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4412 u26 26) u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1762 u106 106),(R Z5504 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2505 u104 104),(R (R Z6576 u40 40) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3353,Z7450,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z723 78),Z4696,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1922,(R Z5587 u96 96),Z1922,Z1922⟩,⟨Z2681,(R (R Z6819 u68 68) u92 92),Z2681,Z2681⟩,⟨Z3604,Z7695,Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z35,Z3842,(R (R Z7823 u40 40) u104 104),Z35⟩,⟨Z1235,(R Z4967 u26 26),Z1235,Z1235⟩,⟨Z2197,(R (R Z5861 u120 120) u126 126),Z2197,Z2197⟩,⟨(R Z2987 u26 26),(R (R Z7016 u40 40) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),Z4116,(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨Z1491,(R Z5434 u87 87),Z1491,Z1491⟩,⟨Z2321,(R (R Z6230 u82 82) u122 122),Z2321,Z2321⟩,⟨Z3199,(R Z7251 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z581,(R Z4468 u126 126),Z581,Z581⟩,⟨Z1809,(R Z5522 u26 26),Z1809,Z1809⟩,⟨(R u113 Z2534 113),(R (R Z6635 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3433,(R (R Z7612 u40 40) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z749 79),(R Z4741 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1955,(R Z5652 u126 126),Z1955,Z1955⟩,⟨(R u113 Z2727 113),(R Z6850 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3651,(R Z7726 u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R Z7839 u122 122),(R u1 Z90 1)⟩,⟨Z1287,(R Z4988 u120 120),Z1287,Z1287⟩,⟨Z2241,(R Z5994 u68 68),Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4336 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5453 u87 87) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u42 Z2354 42),(R (R Z6422 u40 40) u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3254 127),(R Z7279 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4538 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1838,(R Z5542 u26 26),Z1838,Z1838⟩,⟨(R u113 Z2568 113),(R Z6670 u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3500,(R Z7646 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4808 u72 72) u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1989,(R Z5715 u96 96),Z1989,Z1989⟩,⟨Z2767,(R (R Z6877 u68 68) u122 122),Z2767,Z2767⟩,⟨Z3688,(R (R Z7751 u40 40) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3992 u72 72) u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1366,(R Z5020 u126 126),Z1366,Z1366⟩,⟨(R u42 Z2257 42),Z6066,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3096,(R (R Z7153 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z4378 u26 26) u96 96),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5472 u87 87) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6505 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z7360,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u78 Z706 78),Z4604,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1885,(R (R Z5563 u26 26) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2632 113),(R Z6744 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3553,Z3553⟩⟩,⟨⟨Z935,(R (R Z4827 u72 72) u96 96),Z935,Z935⟩,⟨Z2121,(R (R Z5752 u96 96) u126 126),Z2121,Z2121⟩,⟨(R u127 Z2846 127),Z6924,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3747,(R Z7768 u122 122),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,Z7803,(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4954 u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2150 42),Z5807,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u49 Z2932 49),Z6995,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z260,(R Z4080 u96 96),Z260,Z260⟩,⟨Z1455,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1455,Z1455⟩,⟨(R Z2292 u106 106),(R Z6194 u82 82),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3182,(R (R Z7230 u82 82) u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4420 u26 26) u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1773,(R (R Z5508 u87 87) u126 126),Z1773,Z1773⟩,⟨(R u49 Z2515 49),Z6590,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3373,Z7458,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z731 15),(R Z4712 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1930,(R Z5604 u96 96),Z1930,Z1930⟩,⟨(R u84 Z2688 84),(R (R Z6824 u68 68) u92 92),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3616,Z7708,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R (R Z7827 u40 40) u104 104),(R u1 Z39 1)⟩,⟨Z1262,(R Z4971 u26 26),Z1262,Z1262⟩,⟨Z2212,(R Z5871 u126 126),Z2212,Z2212⟩,⟨(R u63 Z3024 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4317 u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1497,(R (R Z5440 u87 87) u120 120),Z1497,Z1497⟩,⟨Z2329,(R Z6302 u92 92),Z2329,Z2329⟩,⟨(R u63 Z3232 63),(R (R Z7256 u82 82) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z588,Z4484,Z588,Z588⟩,⟨Z1815,(R (R Z5529 u26 26) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2540 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,(R (R (R Z7617 u40 40) u104 104) u122 122),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z753 79),(R Z4746 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1960,(R Z5669 u120 120),Z1960,Z1960⟩,⟨(R u113 Z2738 113),(R Z6861 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3658,(R (R Z7734 u40 40) u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,Z7846,(R u65 Z126 65)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R Z5003 u96 96),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨(R u42 Z2245 42),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3073,(R (R Z7052 u82 82) u122 122),Z3073,Z3073⟩⟩,⟨⟨Z429,(R Z4356 u87 87),Z429,Z429⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5458 u87 87) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2362,(R Z6446 u122 122),Z2362,Z2362⟩,⟨(R u127 Z3260 127),(R Z7288 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R (R Z4552 u96 96) u126 126),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1846,(R (R Z5548 u26 26) u120 120),Z1846,Z1846⟩,⟨Z2594,(R Z6710 u122 122),Z2594,Z2594⟩,⟨Z3506,(R (R Z7651 u92 92) u122 122),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4812 u72 72) u87 87) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,(R Z5720 u96 96),Z2016,Z2016⟩,⟨(R Z2778 u22 22),Z6891,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3716,Z7755,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4004 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1383,Z5025,Z1383,Z1383⟩,⟨Z2261,(R (R Z6075 u40 40) u104 104),Z2261,Z2261⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R (R Z7157 u40 40) u104 104) u122 122),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨Z488,(R Z4384 u26 26),Z488,Z488⟩,⟨Z1712,(R (R Z5480 u87 87) u126 126),Z1712,Z1712⟩,⟨Z2454,Z6540,Z2454,Z2454⟩,⟨Z3317,Z7365,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z710 78),(R Z4620 u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1897,(R Z5575 u26 26),Z1897,Z1897⟩,⟨(R u113 Z2636 113),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3561,(R Z7673 u92 92),Z3561,Z3561⟩⟩,⟨⟨(R u84 Z951 84),(R Z4839 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2131 u106 106),(R Z5760 u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2870,(R (R Z6964 u40 40) u104 104),Z2870,Z2870⟩,⟨Z3760,(R (R Z7778 u40 40) u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,Z7813,(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4958 u87 87),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2154 42),(R Z5814 u120 120),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2956 113),(R Z7000 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4087,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1466,(R (R Z5426 u26 26) u87 87),Z1466,Z1466⟩,⟨Z2300,(R Z6204 u82 82),Z2300,Z2300⟩,⟨Z3188,(R (R Z7234 u82 82) u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z555 79),Z4436,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1787,(R Z5512 u26 26),Z1787,Z1787⟩,⟨(R u113 Z2525 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,(R (R Z7468 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z741 15),(R Z4724 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1934,Z5613,Z1934,Z1934⟩,⟨Z2700,(R Z6840 u68 68),Z2700,Z2700⟩,⟨Z3620,(R (R Z7713 u40 40) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R (R (R Z7831 u40 40) u104 104) u122 122),(R u1 Z43 1)⟩,⟨Z1268,(R (R Z4976 u26 26) u120 120),Z1268,Z1268⟩,⟨Z2218,Z5915,Z2218,Z2218⟩,⟨(R u63 Z3035 63),(R Z7026 u122 122),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4323 u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5444 u87 87),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2344,(R (R Z6323 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R Z7268 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4512 u126 126),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1821,(R (R Z5533 u26 26) u96 96),Z1821,Z1821⟩,⟨(R u49 Z2544 49),(R (R Z6645 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,(R Z7638 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4750 u72 72) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1970,(R Z5677 u120 120),Z1970,Z1970⟩,⟨(R u113 Z2745 113),(R (R (R Z6866 u40 40) u68 68) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3668,Z7742,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R Z7850 u122 122),(R u65 Z130 65)⟩,⟨Z1343,(R (R Z5009 u96 96) u120 120),Z1343,Z1343⟩,⟨Z2249,(R (R Z6028 u68 68) u122 122),Z2249,Z2249⟩,⟨Z3084,(R (R Z7121 u40 40) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4367 u87 87) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1629,(R (R Z5462 u87 87) u96 96),Z1629,Z1629⟩,⟨(R u78 Z2378 78),(R Z6458 u92 92),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u63 Z3265 63),(R (R Z7292 u82 82) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4580 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5553 u26 26),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2598 49),(R Z6723 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3522,(R (R Z7659 u92 92) u122 122),Z3522,Z3522⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4816 u26 26) u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2027 u104 104),(R (R Z5724 u96 96) u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2800 u120 120) u126 126),(R Z6900 u122 122),(R (R Z2800 u120 120) u126 126),(R (R Z2800 u120 120) u126 126)⟩,⟨Z3722,Z7759,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4028 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1392 u92 92),(R Z5035 u126 126),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2274,Z6096,Z2274,Z2274⟩,⟨Z3124,Z7165,Z3124,Z3124⟩⟩,⟨⟨(R u78 Z502 78),(R Z4388 u26 26),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1735,(R (R Z5496 u87 87) u120 120),Z1735,Z1735⟩,⟨(R Z2478 u40 40),(R (R Z6544 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3324,(R (R Z7378 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z715 78),Z4636,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1905,(R Z5579 u26 26),Z1905,Z1905⟩,⟨Z2658,(R Z6769 u68 68),Z2658,Z2658⟩,⟨Z3582,(R Z7683 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4857 u72 72) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u42 Z2137 42),Z5777,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6976 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3764,Z7782,Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31902 ok31902)

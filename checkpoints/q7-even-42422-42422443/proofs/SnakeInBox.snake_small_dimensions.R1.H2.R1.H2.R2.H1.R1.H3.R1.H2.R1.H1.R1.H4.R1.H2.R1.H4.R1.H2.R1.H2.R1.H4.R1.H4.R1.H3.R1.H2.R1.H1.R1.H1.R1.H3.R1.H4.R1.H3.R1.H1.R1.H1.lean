import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s25237 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105564055535662) (lf 90117) (lf 90117)) (node (lf 129754989961386) (lf 119858310889516) (lf 129754989961386) (lf 129754989961386)) (node (lf 48934106587207) (lf 122609103093796) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 103365233393700) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537246853) (lf 1008926176385433690) (lf 10537246853) (lf 10537246853)) (node (lf 31339772813353) (lf 1008926169741606958) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 1004423676470984774) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 7305676356389798494246) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644179) (lf 9150539909450900865052) (lf 3959644179) (lf 3959644179)) (node (lf 1564855) (lf 9298086860234290741312) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 1062940778772611080) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 891810588660383794) (lf 3375425) (lf 3375425))) (node (node (lf 56628540203047) (lf 123156577386536) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967755) (lf 122606686879752) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991999184976) (lf 945832893064970252) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3441021) (lf 945864779305205830) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597579) (lf 878307492667850806) (lf 1597579) (lf 1597579)) (node (lf 1369155862459154472) (lf 9298113870836938735660) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 8120901719) (lf 945860936248999974) (lf 8120901719) (lf 8120901719)) (node (lf 16980599019) (lf 882803388063301668) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 92369446043676) (lf 1204243) (lf 1204243)) (node (lf 136902151184553) (lf 1080969471201902644) (lf 136902151184553) (lf 136902151184553)) (node (lf 843877) (lf 120959097602136) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 8560181054193896308774) (lf 3195149) (lf 3195149))) (node (node (lf 10478164980977407000588) (lf 7822194198753371848744) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 123159127523406) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425576) (lf 1062947375842476040) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440975) (lf 7674737348549831868472) (lf 3440975) (lf 3440975))) (node (node (lf 2751782949) (lf 9298239969427482083368) (lf 2751782949) (lf 2751782949)) (node (lf 120410953392339) (lf 120959097602056) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 882782498684698636) (lf 16443662547) (lf 16443662547)) (node (lf 981874339434151964) (lf 9003056064037875679324) (lf 981874339434151964) (lf 981874339434151964)))) (node (node (node (lf 1105927) (lf 12886237248) (lf 1105927) (lf 1105927)) (node (lf 31339638579237) (lf 123151745187886) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029675162) (lf 1004410480989077554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 120958896275492) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10182981046450943836164) (lf 10469359644) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 1008926169741606964) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 1062926485121237000) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 1062952877561839658) (lf 3522847) (lf 3522847))) (node (node (lf 270359) (lf 1134999473395974184) (lf 270359) (lf 270359)) (node (lf 5973270597) (lf 136354475212896) (lf 5973270597) (lf 5973270597)) (node (lf 9224444023324234301610) (lf 990899676335603720) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440993) (lf 108864268337222) (lf 3440993) (lf 3440993))) (node (node (lf 12349415590) (lf 11543150636) (lf 12349415590) (lf 12349415590)) (node (lf 64327672045651) (lf 1004413776973873164) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676543674628493180980) (lf 1044916484390027284) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 837761900606865448))) (node (node (node (lf 2885902347) (lf 15033983072) (lf 2885902347) (lf 2885902347)) (node (lf 93694038668630720082395158) (lf 1135012667535654958) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766869) (lf 127558315638888) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138689183988937637950) (lf 1062958370958917668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1761431) (lf 7896071240443822080028) (lf 1761431) (lf 1761431)) (node (lf 139101174472877) (lf 8265006138411358617658) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443613413) (lf 114354578292744) (lf 16443613413) (lf 16443613413)) (node (lf 3162419) (lf 1044928579018358826) (lf 3162419) (lf 3162419))) (node (node (lf 6510092321) (lf 9297978760649094119464) (lf 6510092321) (lf 6510092321)) (node (lf 5973352457) (lf 8855446079352376918102) (lf 5973352457) (lf 5973352457)) (node (lf 1957999) (lf 1062964968028782600) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 8560226106682844512324) (lf 3482023) (lf 3482023))) (node (node (lf 1417261) (lf 9297978762848117375020) (lf 1417261) (lf 1417261)) (node (lf 134705007206611) (lf 105013293285396) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147447) (lf 8117450179329202356244) (lf 8121147447) (lf 8121147447)) (lf 837764099630121004)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123158389325870) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943849737030778894) (lf 138550008840236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804116164807) (lf 14965997604) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238713) (lf 1044926379994693668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1171471) (lf 1117015863829921888) (lf 1171471) (lf 1171471)) (node (lf 66524279136297) (lf 1117024657037197358) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 111063492919370) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 8560090982201348735014) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698127515) (lf 8265123215508996046876) (lf 14698127515) (lf 14698127515)) (node (lf 106115624304824) (lf 9150548936441364922432) (lf 106115624304824) (lf 106115624304824)) (node (lf 7584161833) (lf 909820588183601160) (lf 7584161833) (lf 7584161833)) (node (lf 3522881) (lf 9002956961756329164850) (lf 3522881) (lf 3522881))) (node (node (lf 88859811084653856798556166) (lf 7822347321140702724136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223439) (lf 105015708942344) (lf 6510223439) (lf 6510223439)) (node (lf 132507057856721) (lf 846770197829599244) (lf 132507057856721) (lf 132507057856721)) (node (lf 3383707) (lf 1098987168514900038) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 981891933365026870) (lf 872488965) (lf 872488965)) (node (lf 32439150206995) (lf 8855419034664868462636) (lf 32439150206995) (lf 32439150206995)) (node (lf 8120967257) (lf 1044940128051331110) (lf 8120967257) (lf 8120967257)) (node (lf 16846315707) (lf 1044932977064558628) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 774704901304713244) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 14630469684) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 134153237332056) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 1098969576328855590) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186381) (lf 9150359772062875484200) (lf 103914386186381) (lf 103914386186381)) (node (lf 125357547602052) (lf 131955623329876) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742795) (lf 107764756545544) (lf 7315742795) (lf 7315742795)) (node (lf 3162451) (lf 9002947957855609290808) (lf 3162451) (lf 3162451))) (node (node (lf 2751782921) (lf 864785690750468140) (lf 2751782921) (lf 2751782921)) (node (lf 133605092909203) (lf 129755190755336) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 8707754992490189996044) (lf 16846315731) (lf 16846315731)) (lf 1116982328255512604))) (node (node (node (lf 4765048839) (lf 954868685058244672) (lf 4765048839) (lf 4765048839)) (node (lf 64324987412517) (lf 1008906378532012078) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555817045) (lf 122607492595762) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664527069) (lf 891820483057057828) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14295408787) (lf 1134992876326207516) (lf 14295408787) (lf 14295408787)) (node (lf 7010609527555859234970) (lf 105565330604086) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 891794094777597960) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 882798991359115306) (lf 3260709) (lf 3260709))) (node (node (lf 1269911) (lf 11274715176) (lf 1269911) (lf 1269911)) (node (lf 7047094343) (lf 8043744299713359953998) (lf 7047094343) (lf 7047094343)) (node (lf 13429788191944845590572) (lf 909835981346619400) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3539297) (lf 134153036005464) (lf 3539297) (lf 3539297))) (node (node (lf 127555698237606) (lf 1008900880973856812) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327135158293) (lf 1004423672578670604) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 7231925398996240449556) (lf 139104933028069) (lf 139104933028069)) (lf 927833893154439208))) (node (node (node (lf 11476770955) (lf 963886879429279828) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730988573316399126) (lf 15033172014) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709890928797) (lf 909834889686761540) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056383) (lf 114355115524132) (lf 2056383) (lf 2056383))) (node (node (lf 14429642887) (lf 9298023790048298139676) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898730668) (lf 8043735281518988918842) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7047274567) (lf 127550328438792) (lf 7047274567) (lf 7047274567)) (node (lf 3522869) (lf 846777896961245234) (lf 3522869) (lf 3522869))) (node (node (lf 417827) (lf 9150422822457658785832) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 9298167939321234718810) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 134148203937800) (lf 16175194347) (lf 16175194347)) (node (lf 3252619) (lf 1044942872669519940) (lf 3252619) (lf 3252619))) (node (node (lf 24741897609229) (lf 9150422824656682041388) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470319253) (lf 1099000914557960212) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130775) (lf 891794095985967124) (lf 16712130775) (lf 16712130775)) (lf 11544059948)))) (node (node (node (node (lf 1335429) (lf 1597492) (lf 1335429) (lf 1335429)) (node (lf 4362461225) (lf 8855364991469339918380) (lf 4362461225) (lf 4362461225)) (node (lf 1108007568553951382) (lf 129755190755364) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905708339384) (lf 882798990016725028) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1695887) (lf 1135043456478969976) (lf 1695887) (lf 1695887)) (node (lf 66524816023593) (lf 1080963973643681844) (lf 66524816023593) (lf 66524816023593)) (node (lf 106390194929471084095537232) (lf 1099000918181838922) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3219847) (lf 1098981674312433702) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 9150666010240467468316) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 8855446067257749012544) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 1062942977795899400) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227973) (lf 8560280139982768406578) (lf 3227973) (lf 3227973))) (node (node (lf 127004935774343) (lf 8855392010868080934952) (lf 127004935774343) (lf 127004935774343)) (node (lf 16174948559) (lf 122608700391432) (lf 16174948559) (lf 16174948559)) (node (lf 132507124957392) (lf 7305739392490930634764) (lf 132507124957392) (lf 132507124957392)) (node (lf 3539327) (lf 9002956974950468698186) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2483134469) (lf 1135014320695902262) (lf 2483134469) (lf 2483134469)) (node (lf 133603213631667) (lf 9150666019036560490540) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 882810541734133802) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 936849882931986468) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013723795) (lf 7822194192156302082076) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 1008919572671742004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876131) (lf 1099005867393450088) (lf 1876131) (lf 1876131)) (node (lf 3211543) (lf 801734198066298922) (lf 3211543) (lf 3211543))) (node (node (lf 121506572181645) (lf 837761893560336424) (lf 121506572181645) (lf 121506572181645)) (node (lf 6912860231) (lf 123159664394326) (lf 6912860231) (lf 6912860231)) (node (lf 16846266603) (lf 127555966140424) (lf 16846266603) (lf 16846266603)) (node (lf 3424599) (lf 1062950674377670712) (lf 3424599) (lf 3424599))) (node (node (lf 2751766537) (lf 963864884029014060) (lf 2751766537) (lf 2751766537)) (node (lf 8929206032956583854226) (lf 1004384090159480844) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 9002956940865608237068) (lf 2007157) (lf 2007157)) (lf 878296496611885096))) (node (node (node (lf 13355901063) (lf 1080969474624847936) (lf 13355901063) (lf 13355901063)) (node (lf 64324987297813) (lf 1008908577555300398) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398294557) (lf 122607895248952) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548161054703836) (lf 107758045659172) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 954848892909928580) (lf 963856087936040988) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 119858981978166) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 91262015537160) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 891806190613872682) (lf 3211559) (lf 3211559))) (node (node (lf 1237135) (lf 1080956277062271016) (lf 1237135) (lf 1237135)) (node (lf 7047012361) (lf 9150548947436481200212) (lf 7047012361) (lf 7047012361)) (node (lf 132507057823917) (lf 1062958370958917640) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211625) (lf 7674737355146901635140) (lf 3211625) (lf 3211625))) (node (node (lf 90068884478223274941366282) (lf 7084369473998944649260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327403610181) (lf 122605478903828) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298276040563618513108) (lf 8560090972305744085012) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1008913530189774888))) (node (node (node (lf 11476885643) (lf 1008922877850550356) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669479) (lf 1008919572671741998) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008927827197329564) (lf 1004423676336767044) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1958111) (lf 1098993765584617508) (lf 1958111) (lf 1958111))) (node (node (lf 1228948) (lf 119857237147676) (lf 1228948) (lf 1228948)) (node (lf 1135012671898615964) (lf 117660629778496) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 6912794663) (lf 828753594659684360) (lf 6912794663) (lf 6912794663)) (node (lf 3506487) (lf 828760193877082162) (lf 3506487) (lf 3506487))) (node (node (lf 29140078370853) (lf 7822284270745919422504) (lf 29140078370853) (lf 29140078370853)) (node (lf 981897982089117834) (lf 9298276037806919712880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 1099008059235991560) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 8707908145663846449220) (lf 3449251) (lf 3449251))) (node (node (lf 7315234853) (lf 7822284272944942678060) (lf 7315234853) (lf 7315234853)) (node (lf 134704470204565) (lf 122607492284452) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 945837291514511380) (lf 16577781975) (lf 16577781975)) (lf 981891932693938220)))) (node (node (node (node (lf 1335431) (lf 123158389325876) (lf 1335431) (lf 1335431)) (node (lf 7583670313) (lf 8043735273822407524396) (lf 7583670313) (lf 7583670313)) (node (lf 5973401685) (lf 860285396503117862) (lf 5973401685) (lf 5973401685)) (node (lf 8255332411) (lf 93464394285092) (lf 8255332411) (lf 8255332411))) (node (node (lf 13959807116) (lf 756690502795198492) (lf 13959807116) (lf 13959807116)) (node (lf 12416639145) (lf 927847081589604404) (lf 12416639145) (lf 12416639145)) (node (lf 106390194929471083827036192) (lf 115461539430482) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326211) (lf 8560172046994641551398) (lf 3326211) (lf 3326211))) (node (node (lf 10477894764999764770828) (lf 6715389554328785485864) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1614019) (lf 9298276011418640646208) (lf 1614019) (lf 1614019)) (node (lf 136905372803241) (lf 891810587452260360) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162443) (lf 7305793459875714990136) (lf 3162443) (lf 3162443))) (node (node (lf 1035920284480454790) (lf 8855446054063609479208) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 47834460741651) (lf 115461539381256) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679219) (lf 945859285236727820) (lf 7852679219) (lf 7852679219)) (node (lf 13087506460) (lf 1044956066809086040) (lf 13087506460) (lf 13087506460)))) (node (node (node (lf 4630814725) (lf 963877535123947578) (lf 4630814725) (lf 4630814725)) (node (lf 1089973376620322978) (lf 102258474123310) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410684874907) (lf 1044957720505810986) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 107764756545572) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161436819) (lf 9297933718055750565916) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 981902372551442484) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 882782497342062600) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 882808892466692138) (lf 3490077) (lf 3490077))) (node (node (lf 990878240020267148) (lf 954855485616799784) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035941177349128326) (lf 131956025983066) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 909834881834975240) (lf 16040943787) (lf 16040943787)) (node (lf 3490139) (lf 107764756709444) (lf 3490139) (lf 3490139))) (node (node (lf 3825541129) (lf 1135001672419229740) (lf 3825541129) (lf 3825541129)) (node (lf 48933972369477) (lf 1004400582834143244) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 103364025417748) (lf 68727329169461) (lf 68727329169461)) (lf 819747494782369827))) (node (node (node (lf 1138699) (lf 14228676692) (lf 1138699) (lf 1138699)) (node (lf 11363716797751741415444) (lf 954868679756480558) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 68725987057693) (lf 122609640898642) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139544861982818492) (lf 909835981346619428) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10256777044238822162438) (lf 8264961085922410414108) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103916399599773) (lf 8265105215404137693238) (lf 103916399599773) (lf 103916399599773)) (node (lf 6778560549) (lf 12616761352) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 936842186887659562) (lf 3309867) (lf 3309867))) (node (node (lf 1826959) (lf 7600878305864728363048) (lf 1826959) (lf 1826959)) (node (lf 7047159877) (lf 9150593983432754987092) (lf 7047159877) (lf 7047159877)) (node (lf 1080994218402152620) (lf 1062960569982205960) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3342701) (lf 9002902928456405270596) (lf 3342701) (lf 3342701))) (node (node (lf 1053944578930204834) (lf 7896026213243641315372) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 51132995510293) (lf 882810540257738772) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513980628) (lf 1098981673104474132) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1134999476013858856))) (node (node (node (lf 1206988890263601156) (lf 1117010366271782998) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9076653869361651826838) (lf 1080980466318344238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232471708) (lf 1098986074036666436) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067577) (lf 134148203937828) (lf 8658067577) (lf 8658067577))) (node (node (lf 1507476) (lf 138548935098396) (lf 1507476) (lf 1507476)) (node (lf 516151) (lf 136352327729216) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 909818389160312840) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 1098981675117740082) (lf 3391803) (lf 3391803))) (node (node (lf 88255274414894044026257412) (lf 113260972589096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695823) (lf 105013292728328) (lf 1695823) (lf 1695823)) (node (lf 8657969261) (lf 103363488546828) (lf 8657969261) (lf 8657969261)) (node (lf 3219847) (lf 8560199086184591867974) (lf 3219847) (lf 3219847))) (node (node (lf 130304812884139) (lf 9150449846254446313516) (lf 130304812884139) (lf 130304812884139)) (node (lf 1098995421161226388) (lf 14966816804) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 1098959680724205588) (lf 2039929) (lf 2039929)) (lf 1080971124496269356))))) (node (node (node (node (node (lf 286725) (lf 107215269134382) (lf 286725) (lf 286725)) (node (lf 129753983303820) (lf 123156845821996) (lf 129753983303820) (lf 129753983303820)) (node (lf 65426915254355) (lf 115461539381284) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955257345633878072) (lf 882796790993436708) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11610988677) (lf 1117012567442522202) (lf 11610988677) (lf 11610988677)) (node (lf 66524279136309) (lf 1080987063388209198) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 1044943978019749958) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 846774597621006374) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107389979) (lf 8265105201110486532124) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 7896161332227578953792) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 103365501861896) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 8117459203021131530290) (lf 3408193) (lf 3408193))) (node (node (lf 56628003266567) (lf 131952670539816) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405666967751) (lf 105014769303560) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107241) (lf 76971719819276) (lf 132507192107241) (lf 132507192107241)) (node (lf 3506557) (lf 990900775847395398) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (node (lf 1369155863667130408) (lf 8265105209906579554348) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 6510288981) (lf 105014501244966) (lf 6510288981) (lf 6510288981)) (node (lf 16980599003) (lf 891810587452260388) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422724115) (lf 8264898035527627112476) (lf 3422724115) (lf 3422724115)) (node (lf 16711688377) (lf 1135012667535654964) (lf 16711688377) (lf 16711688377)) (node (lf 876645) (lf 127556167467096) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 8707755006783841157158) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875768844) (lf 7895981175048344272936) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11953940565910645915652) (lf 117661971955796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664621465768) (lf 1098976173398310920) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457359) (lf 891813887195267128) (lf 3457359) (lf 3457359))) (node (node (lf 31338833174565) (lf 94561490026540) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605092925651) (lf 122610311200776) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662515) (lf 8560172032700990390284) (lf 16443662515) (lf 16443662515)) (lf 981891931620196380))) (node (node (node (lf 2617319431) (lf 13087801408) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579221) (lf 131948911951918) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029609626) (lf 1004413779524010034) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 127555966140452) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10182981059645083369476) (lf 1008892084880785436) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 138001260109995) (lf 1080987063388209204) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 81366276538376) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 1098981674580869162) (lf 3178789) (lf 3178789))) (node (node (lf 270351) (lf 819747494782468136) (lf 270351) (lf 270351)) (node (lf 7047012421) (lf 138553498501216) (lf 7047012421) (lf 7047012421)) (node (lf 1941613) (lf 1044942872669356040) (lf 1941613) (lf 1941613)) (node (lf 3473761) (lf 1044943977818423366) (lf 3473761) (lf 3473761))) (node (node (lf 127555698237606) (lf 927836086473228332) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132995624981) (lf 1004418175020449804) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 7305676346494193844244) (lf 139104933028083) (lf 139104933028083)) (lf 864783498371137576))) (node (node (node (lf 5033517067) (lf 16107724912) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855654) (lf 13825065006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733455517) (lf 134155385405556) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056439) (lf 1098987168514752548) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 8265006121918684200988) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472861) (lf 119859250413626) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676933) (lf 115454224138248) (lf 15906676933) (lf 15906676933)) (node (lf 3375413) (lf 1062942977796276266) (lf 3375413) (lf 3375413))) (node (node (lf 303139) (lf 102265856147496) (lf 303139) (lf 303139)) (node (lf 7047094281) (lf 9150593984532266614870) (lf 7047094281) (lf 7047094281)) (node (lf 7584211023) (lf 120952453791752) (lf 7584211023) (lf 7584211023)) (node (lf 3277173) (lf 945863679793578052) (lf 3277173) (lf 3277173))) (node (node (lf 3020251173) (lf 7822257251347178405932) (lf 3020251173) (lf 3020251173)) (node (lf 121510330785941) (lf 122605479329812) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 8560172037099036901396) (lf 7986667575) (lf 7986667575)) (lf 878304193461829676)))) (node (node (node (node (lf 1106053) (lf 136352529055790) (lf 1106053) (lf 1106053)) (node (lf 3154485289) (lf 7822347323339725979692) (lf 3154485289) (lf 3154485289)) (node (lf 135804116066455) (lf 120959097602084) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905708437736) (lf 1062940778772611108) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5301985295) (lf 1117015865977405536) (lf 5301985295) (lf 5301985295)) (node (lf 35737953542185) (lf 1135043453861691438) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 122609103208522) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 9002812839971183280166) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627475) (lf 8855446047466539712540) (lf 12550627475) (lf 12550627475)) (node (lf 12953567420) (lf 9298122889031309770816) (lf 12953567420) (lf 12953567420)) (node (lf 8121032745) (lf 936842186350477320) (lf 8121032745) (lf 8121032745)) (node (lf 3547567) (lf 990889780731117618) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 8855364989270316662824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 12819333128) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587536) (lf 7305676342096147333132) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3408255) (lf 9003002008747719229510) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483101701) (lf 1008906383028650038) (lf 2483101701) (lf 2483101701)) (node (lf 92487031301390908245950482) (lf 8855446056262632734764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 1044957720237375526) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 103366441500708) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 6715389547731715719196) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 15033172020) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 134155384815704) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 9003001991155533185062) (lf 3277077) (lf 3277077))) (node (node (lf 121506572230797) (lf 9297933724652820332584) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 136353669906516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742763) (lf 108864268189704) (lf 7315742763) (lf 7315742763)) (node (lf 3227987) (lf 945857082723811384) (lf 3227987) (lf 3227987))) (node (node (lf 7046766631) (lf 11543101484) (lf 7046766631) (lf 7046766631)) (node (lf 8929206034056162730178) (lf 129757338238984) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 9002902897670079692812) (lf 16846315699) (lf 16846315699)) (lf 1116999920441557020))) (node (node (node (lf 11208351879) (lf 963875884313002048) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412501) (lf 1080963973643681838) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057755) (lf 1044957721042681906) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527037) (lf 909834881834975268) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537312389) (lf 819740897712701468) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 8265006136212335362102) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 81369766199304) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 8560172049193664806954) (lf 3309861) (lf 3309861))) (node (node (lf 1269903) (lf 927833887449972776) (lf 1269903) (lf 1269903)) (node (lf 5436399625) (lf 9150593980134220103758) (lf 5436399625) (lf 5436399625)) (node (lf 139104396091627) (lf 936857579513495560) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162467) (lf 1098999267974873180) (lf 3162467) (lf 3162467))) (node (node (lf 15570763945) (lf 1080958476085526572) (lf 15570763945) (lf 15570763945)) (node (lf 51133264076869) (lf 1044957718492545036) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028053) (lf 7305712375291212873748) (lf 139104933028053) (lf 139104933028053)) (lf 963862690173468712))) (node (node (node (lf 13624254603) (lf 963886881576763476) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957927) (lf 16107044910) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218653) (lf 1004417079266902084) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 1044949469739221028) (lf 2023663) (lf 2023663))) (node (node (lf 14429905047) (lf 113260167282716) (lf 14429905047) (lf 14429905047)) (node (lf 1135012671898730652) (lf 9298167921729048674362) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 129749620129800) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 7231952437086679138354) (lf 3359031) (lf 3359031))) (node (node (lf 1368227) (lf 9297996775047603634216) (lf 1368227) (lf 1368227)) (node (lf 12175328519691862294538) (lf 9298276025712291807322) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 1098999263142838280) (lf 16175194343) (lf 16175194343)) (node (lf 3375481) (lf 1062957271447437380) (lf 3375481) (lf 3375481))) (node (node (lf 59926403964965) (lf 9297996777246626889772) (lf 59926403964965) (lf 59926403964965)) (node (lf 134705007206597) (lf 105014500835364) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130743) (lf 8560181044298291658772) (lf 16712130743) (lf 16712130743)) (lf 13087637548)))) (node (node (node (node (lf 1597573) (lf 116559171977268) (lf 1597573) (lf 1597573)) (node (lf 7583686697) (lf 9150512896649229615148) (lf 7583686697) (lf 7583686697)) (node (lf 1108007568553853078) (lf 129757338239012) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 891806189405683748) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 1135043458626453624) (lf 13892706439) (lf 13892706439)) (node (lf 94300641436780481776877608) (lf 1135007169977434164) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 106389051217826615441096736) (lf 122609505861712) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3252619) (lf 7305793449980110340134) (lf 3252619) (lf 3252619))) (node (node (lf 8043618171440365453450) (lf 9298275991627431346204) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 9150593972437638709312) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 1098971775351734280) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260741) (lf 9003056040948131495986) (lf 3260741) (lf 3260741))) (node (node (lf 127005875298439) (lf 9150539916047970631720) (lf 127005875298439) (lf 127005875298439)) (node (lf 16175079633) (lf 108864469516296) (lf 16175079633) (lf 16175079633)) (node (lf 132506990739664) (lf 828739303156154380) (lf 132506990739664) (lf 132506990739664)) (node (lf 878294296783290396) (lf 1044946171204403274) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 4630618117) (lf 864793393975787578) (lf 4630618117) (lf 4630618117)) (node (lf 133602945163411) (lf 9298239971626505338924) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 1004413778987139114) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 101160975794212) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 8264916049926136627228) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 1080977167783411764) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925351) (lf 76968229961736) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 8707664936990316838954) (lf 3375389) (lf 3375389))) (node (node (lf 121508719730837) (lf 864783491727212584) (lf 121508719730837) (lf 121508719730837)) (node (lf 118211393151111) (lf 131955757547606) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 129754989428744) (lf 15906726091) (lf 15906726091)) (node (lf 3490135) (lf 1098979471933505592) (lf 3490135) (lf 3490135))) (node (node (lf 7046766629) (lf 1008900880973807660) (lf 7046766629) (lf 7046766629)) (node (lf 8929206034056095482002) (lf 105012755988492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 1044912086343942156) (lf 68727597867093) (lf 68727597867093)) (lf 92369915854888))) (node (node (node (lf 13356032135) (lf 1116998271643877440) (lf 13356032135) (lf 13356032135)) (node (lf 11363446580124630417428) (lf 1135009369000722478) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 68725718605853) (lf 107764958855236) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703804) (lf 1044942872669356068) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1237015) (lf 1008892084880834588) (lf 1237015) (lf 1237015)) (node (lf 106115557187757) (lf 123157516910646) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693605) (lf 93461307228168) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 8560181056392919564330) (lf 3227943) (lf 3227943))) (node (node (lf 1564823) (lf 6863008542915004121128) (lf 1564823) (lf 1564823)) (node (lf 5973352517) (lf 8265123246295321624660) (lf 5973352517) (lf 5973352517)) (node (lf 139104396091565) (lf 1098987168514752520) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178861) (lf 891820484265033796) (lf 3178861) (lf 3178861))) (node (node (lf 90068884532266470469812234) (lf 100067101294636) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48933972254741) (lf 860278798225293332) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982863588) (lf 828743701202665492) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1080956280485314600))) (node (node (node (lf 13624369291) (lf 981902379597906006) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 1080977167783411758) (lf 100617327796375) (lf 100617327796375)) (node (lf 9298167940976811344028) (lf 1044942878508122180) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1958079) (lf 120952453791780) (lf 1958079) (lf 1958079))) (node (node (lf 12349259924) (lf 123155772080156) (lf 12349259924) (lf 12349259924)) (node (lf 1564735) (lf 119859653066816) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 103365233393672) (lf 16040927463) (lf 16040927463)) (node (lf 3522871) (lf 882808893003563058) (lf 3522871) (lf 3522871))) (node (node (lf 88255274414894044227608610) (lf 8265006128515753967656) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1053955576127045770) (lf 107764958093380) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080995317913796814) (lf 7305577262904345001996) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3506553) (lf 9003056050843736145988) (lf 3506553) (lf 3506553))) (node (node (lf 7315234829) (lf 7896071249239915102252) (lf 7315234829) (lf 7315234829)) (node (lf 1098999269653364932) (lf 105015708942372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 8117513229723985657876) (lf 16577781943) (lf 16577781943)) (lf 1008900885470511148)))) (node (node (node (node (lf 1597575) (lf 131954482479156) (lf 1597575) (lf 1597575)) (node (lf 7583834157) (lf 8265096202707324796972) (lf 7583834157) (lf 7583834157)) (node (lf 66526426882133) (lf 860288695038050342) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255266875) (lf 1044928579017981988) (lf 8255266875) (lf 8255266875))) (node (node (lf 13959807116) (lf 6715371533333206204444) (lf 13959807116) (lf 13959807116)) (node (lf 136901614297257) (lf 963875879145439284) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101313244) (lf 1044957723190165586) (lf 15101313244) (lf 15101313244)) (node (lf 3211529) (lf 8707745999584586399782) (lf 3211529) (lf 3211529))) (node (node (lf 85837127537679366701088780) (lf 7084324435803647606824) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 116562057658446) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 97862440861704) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244363) (lf 7748515317645549535288) (lf 3244363) (lf 3244363))) (node (node (lf 8486322021408760414342) (lf 9150593959243499175976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618214931) (lf 122609640030216) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 1044938477039058956) (lf 7718199347) (lf 7718199347)) (node (lf 954852741669879836) (lf 1098999263142838360) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 10000375941) (lf 1008908582051905594) (lf 10000375941) (lf 10000375941)) (node (lf 1089971177395601554) (lf 105557411659822) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407790235) (lf 1062972119015325738) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227553884) (lf 111063291478052) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1220629) (lf 85765397004316) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 1008923970718318644) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 891789696731021320) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 936852087995236394) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651873428) (lf 1008898681950552104) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035945575395639430) (lf 136354072559706) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 936856480001851400) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 1044942878306795588) (lf 3318163) (lf 3318163))) (node (node (lf 7046897705) (lf 819749693805723692) (lf 7046897705) (lf 7046897705)) (node (lf 64327403610195) (lf 122608164110348) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187077582389332) (lf 882786895388770324) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 819747502097350696))) (node (node (node (lf 2885787659) (lf 14362894422) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 1008911876090232878) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 12819333208) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 108857557303332) (lf 1056891) (lf 1056891))) (node (node (lf 1237139) (lf 9150422815860589019164) (lf 1237139) (lf 1237139)) (node (lf 139100906021037) (lf 9150593966940080570422) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906709733) (lf 107756703219720) (lf 15906709733) (lf 15906709733)) (node (lf 3359023) (lf 8560226092389193351210) (lf 3359023) (lf 3359023))) (node (node (lf 999903581216882830) (lf 8264961092519480180776) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 5973254153) (lf 9298276022413756923988) (lf 5973254153) (lf 5973254153)) (node (lf 1135039063399415980) (lf 114355115524104) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3285391) (lf 909834882774548548) (lf 3285391) (lf 3285391))) (node (node (lf 1053936882281627786) (lf 8264961094718503436332) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 64327672045589) (lf 1004410478975811604) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982748884) (lf 7305793440084505690132) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 94568939110444))) (node (node (node (lf 9887652997285959254020) (lf 1117010368419266646) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076653868811560468630) (lf 1008923970718318638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1099000917779185732) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 1044956066809085988) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 8265069172313467502620) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 138551351017536) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 91265370996744) (lf 16040911047) (lf 16040911047)) (node (lf 3440955) (lf 7305793456577180106802) (lf 3440955) (lf 3440955))) (node (node (lf 1368103) (lf 116559507521576) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 12818087944) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194641) (lf 882782497342259212) (lf 7584194641) (lf 7584194641)) (node (lf 3375485) (lf 9002920943954426413126) (lf 3375485) (lf 3375485))) (node (node (lf 130303739125901) (lf 113261241024556) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002017000365523092) (lf 107764957872164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445950943288) (lf 9003056024455457079316) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1116987276527599660))))) (node (node (node (node (node (lf 155659) (lf 1335342) (lf 155659) (lf 155659)) (node (lf 129754989961356) (lf 131952938975276) (lf 129754989961356) (lf 129754989961356)) (node (lf 103367511432038939215151126) (lf 122609640030244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554745) (lf 91265370996772) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11611119757) (lf 1135026965952036954) (lf 11611119757) (lf 11611119757)) (node (lf 35737953558569) (lf 1117015860944044078) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 1044957722384859206) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 7231925408891845099558) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361547) (lf 8855401011470265925660) (lf 10537361547) (lf 10537361547)) (node (lf 4362543137) (lf 8855392024062220468288) (lf 4362543137) (lf 4362543137)) (node (lf 1908841) (lf 882798990016725000) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 8560181060790966075442) (lf 3440961) (lf 3440961))) (node (node (lf 56628540137479) (lf 136350717116456) (lf 56628540137479) (lf 56628540137479)) (node (lf 8781650092016033906830) (lf 105015306240008) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107217) (lf 1044912086343516172) (lf 132507192107217) (lf 132507192107217)) (node (lf 3539325) (lf 1044943972181147718) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597587) (lf 963870386754863158) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 8855401020266358947884) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 122606687289382) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980598971) (lf 945853783786012708) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570207763) (lf 8855193845887406506012) (lf 5570207763) (lf 5570207763)) (node (lf 16711622825) (lf 14227767348) (lf 16711622825) (lf 16711622825)) (node (lf 876647) (lf 127558314950744) (lf 876647) (lf 876647)) (node (lf 3260685) (lf 936839987864404006) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 8264916056523206393896) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358554259650) (lf 119860995244116) (lf 125358554259650) (lf 125358554259650)) (node (lf 1117024664621449384) (lf 101160975794184) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3490127) (lf 909828285704781880) (lf 3490127) (lf 3490127))) (node (node (lf 22542605918217) (lf 819749693805674540) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410819158163) (lf 127556167467016) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 8707745985290935238668) (lf 16577880275) (lf 16577880275)) (lf 1008895937198424092))) (node (node (node (lf 4764803079) (lf 927847087293972544) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864371) (lf 138546787024942) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 1004418177570586674) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180221) (lf 129754989428772) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 83418980840616371454885892) (lf 1080949679992455196) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109979) (lf 1135030259721961524) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 801722100888010760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 7305793452179133595690) (lf 3195173) (lf 3195173))) (node (node (lf 221207) (lf 837761893560385576) (lf 221207) (lf 221207)) (node (lf 4765294601) (lf 138555109113976) (lf 4765294601) (lf 4765294601)) (node (lf 110016824881924623630630956) (lf 1062957271447273480) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3490145) (lf 127555966140504) (lf 3490145) (lf 3490145))) (node (node (lf 15570641062) (lf 954857684640104492) (lf 15570641062) (lf 15570641062)) (node (lf 64327135158341) (lf 105012756414476) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320661) (lf 7748398204264028389396) (lf 136905641320661) (lf 136905641320661)) (lf 11275624488))) (node (node (node (lf 9597722763) (lf 16644595832) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 14362001454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 891820491177246788) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 945866977925742628) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 8855301932278463594524) (lf 14429642899) (lf 14429642899)) (node (lf 139100905906333) (lf 123157785346106) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547845) (lf 5905874952) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 1098971775352111146) (lf 3391797) (lf 3391797))) (node (node (lf 319523) (lf 7600896320263237877800) (lf 319523) (lf 319523)) (node (lf 7047159817) (lf 9150666042126304673878) (lf 7047159817) (lf 7047159817)) (node (lf 7584210991) (lf 127550328864776) (lf 7584210991) (lf 7584210991)) (node (lf 3309941) (lf 8117513256112264724548) (lf 3309941) (lf 3309941))) (node (node (lf 3020251149) (lf 8264979109117012951084) (lf 3020251149) (lf 3020251149)) (node (lf 134704470319301) (lf 1044957719029415956) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130803) (lf 9002893894868871446548) (lf 16712130803) (lf 16712130803)) (lf 864785697394393132)))) (node (node (node (node (lf 1138821) (lf 105564055535668) (lf 1138821) (lf 1138821)) (node (lf 4362461229) (lf 7896134299634698403884) (lf 4362461229) (lf 4362461229)) (node (lf 1108007568553951430) (lf 127556167467044) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531563521933496) (lf 801734195516096548) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1171595) (lf 1135030262339436640) (lf 1171595) (lf 1171595)) (node (lf 66524816023605) (lf 864791188308672564) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843297) (lf 1044957722653294666) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 828753596807315494) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 9150593952646429409308) (lf 14698111123) (lf 14698111123)) (node (lf 12953567416) (lf 8265123235300205346880) (lf 12953567416) (lf 12953567416)) (node (lf 108807751488355205487820840) (lf 93464394285064) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178821) (lf 1044932977064869938) (lf 3178821) (lf 3178821))) (node (node (lf 100616656707719) (lf 7896161319033439420456) (lf 100616656707719) (lf 100616656707719)) (node (lf 7584096337) (lf 14966816776) (lf 7584096337) (lf 7584096337)) (node (lf 132507124990184) (lf 8560054939110678544396) (lf 132507124990184) (lf 132507124990184)) (node (lf 3473791) (lf 8707908146763358076998) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630585349) (lf 1008913531129298998) (lf 4630585349) (lf 4630585349)) (node (lf 92487031319405306755432466) (lf 9150593961442522431532) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278219) (lf 1062954526560845862) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 882806686598234148) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 6862963500321660567580) (lf 12013707411) (lf 12013707411)) (node (lf 11584834533905444192282) (lf 16643981364) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990885) (lf 1044957723861254236) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 9003056034351061729318) (lf 3293461) (lf 3293461))) (node (node (lf 121508719730843) (lf 92362466770984) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630279) (lf 138552693194836) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 111063291478024) (lf 7181262891) (lf 7181262891)) (node (lf 3277139) (lf 990893079266000952) (lf 3277139) (lf 3277139))) (node (node (lf 31338833174537) (lf 927836086473179180) (lf 31338833174537) (lf 31338833174537)) (node (lf 8043744303020015894674) (lf 134153237331976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 936825694213242892) (lf 16309182643) (lf 16309182643)) (lf 1135014318951071772))) (node (node (node (lf 13355835527) (lf 963877535526600768) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 1135007169977434158) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555816989) (lf 1099000916571226162) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664395965) (lf 936856480001851428) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14295474325) (lf 864776894657495068) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150620029082) (lf 9150449851752004452406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258149) (lf 1044916484389896200) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 8707746001783609655338) (lf 3326245) (lf 3326245))) (node (node (lf 1564827) (lf 963862685005807656) (lf 1564827) (lf 1564827)) (node (lf 7047159879) (lf 9298276019115222040654) (lf 7047159879) (lf 7047159879)) (node (lf 132507057873069) (lf 108857557303304) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195235) (lf 1062977068025610344) (lf 3195235) (lf 3195235))) (node (node (lf 32438747504683) (lf 1135001672419278892) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672078421) (lf 1062972117002059788) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641205973) (lf 7748434233061047418900) (lf 136905641205973) (lf 136905641205973)) (lf 963877533915988008))) (node (node (node (lf 11476787339) (lf 981901277938794580) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669491) (lf 16643981358) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053717661) (lf 945863686705791044) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023647) (lf 1062963868517138468) (lf 2023647) (lf 2023647))) (node (node (lf 12416376981) (lf 116558702215196) (lf 12416376981) (lf 12416376981)) (node (lf 9298023808194401632412) (lf 113262583201856) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449927719) (lf 134148203511816) (lf 7449927719) (lf 7449927719)) (node (lf 3408183) (lf 7305739413381651562546) (lf 3408183) (lf 3408183))) (node (node (lf 1400995) (lf 105564391079976) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 9150666047623862812768) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 1062977062656868360) (lf 16175194319) (lf 16175194319)) (node (lf 3408249) (lf 1098986069003272260) (lf 3408249) (lf 3408249))) (node (node (lf 59926403964941) (lf 105564659515436) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330671253) (lf 105014769303588) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 9002902902068126203924) (lf 16577880279) (lf 16577880279)) (lf 954857689941966892)))) (node (node (node (node (lf 1138823) (lf 117660831105076) (lf 1138823) (lf 1138823)) (node (lf 7583834159) (lf 9298086849239174463532) (lf 7583834159) (lf 7583834159)) (node (lf 9076798001593970114710) (lf 134153237332004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 936842186350477348) (lf 8389615707) (lf 8389615707))) (node (node (lf 14026924173) (lf 6346436651858344083484) (lf 14026924173) (lf 14026924173)) (node (lf 106115288719529) (lf 1008908577555300404) (lf 106115288719529) (lf 106115288719529)) (node (lf 106390194929471084095537184) (lf 1004423677142073424) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3285391) (lf 7748515307749944885286) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 774711497971826728) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 9298167925027583557696) (lf 614467) (lf 614467)) (node (lf 132506789388457) (lf 103366038798344) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293509) (lf 103366441762872) (lf 3293509) (lf 3293509))) (node (node (lf 819747502366670982) (lf 8265105207707556298792) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 131956429430990) (lf 122608834625544) (lf 131956429430990) (lf 131956429430990)) (node (lf 1990771) (lf 882808890453426188) (lf 1990771) (lf 1990771)) (node (lf 89620667072540) (lf 1044949469739286608) (lf 89620667072540) (lf 89620667072540)))) (node (node (node (lf 2483200005) (lf 12483584058) (lf 2483200005) (lf 2483200005)) (node (lf 133603213598867) (lf 9298276000423524368428) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733373595) (lf 1004418177033715754) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366109) (lf 1044936275599491108) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 8855211860285916020764) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 963886874261880884) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 765688905285599240) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 7305739408983605051434) (lf 3391773) (lf 3391773))) (node (node (lf 121508719730829) (lf 11274666024) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035945575865442498) (lf 138552827412566) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726059) (lf 134153036005384) (lf 15906726059) (lf 15906726059)) (node (lf 3539287) (lf 891820490975920196) (lf 3539287) (lf 3539287))) (node (node (lf 31338833158153) (lf 1080958476085477420) (lf 31338833158153) (lf 31338833158153)) (node (lf 1744981) (lf 122604942032908) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 1062926485121859596) (lf 68727597867061) (lf 68727597867061)) (lf 92369915904040))) (node (node (node (lf 891803995751956615) (lf 1135012670153392192) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11363716797751741530148) (lf 12885426222) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725987057749) (lf 122608701374532) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054572732) (lf 1062957271447273508) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3691175943) (lf 7084369465202851627036) (lf 3691175943) (lf 3691175943)) (node (lf 106115557187741) (lf 138550679928886) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564549) (lf 97859890610184) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 8707755008982864412714) (lf 3162411) (lf 3162411))) (node (node (lf 1826967) (lf 7084369471799921393704) (lf 1826967) (lf 1826967)) (node (lf 7047094341) (lf 9150566961834990714964) (lf 7047094341) (lf 7047094341)) (node (lf 1135039063399416036) (lf 111056580591624) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3244397) (lf 8560181070686570725444) (lf 3244397) (lf 3244397))) (node (node (lf 129205167038635) (lf 7600878308063751618604) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327403610133) (lf 1004400583371014164) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982863572) (lf 945859285773598740) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1116985077504344104))) (node (node (node (lf 13624500363) (lf 1008923975214694486) (lf 13624500363) (lf 13624500363)) (node (lf 7010591510958326464662) (lf 1135020364117164078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520860) (lf 1044957722250641476) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1827007) (lf 127550328864804) (lf 1827007) (lf 1827007))) (node (node (lf 12349259924) (lf 131951865233436) (lf 12349259924) (lf 12349259924)) (node (lf 532543) (lf 123158187999296) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 882796790993436680) (lf 16577798375) (lf 16577798375)) (node (lf 3277113) (lf 103366039109682) (lf 3277113) (lf 3277113))) (node (node (lf 88255274378863047984037892) (lf 8855301938875533361192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173196812426) (lf 105012755791880) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 7748299120674179547148) (lf 1974385) (lf 1974385)) (node (lf 3539321) (lf 9003074065242245660740) (lf 3539321) (lf 3539321))) (node (node (lf 59926403915789) (lf 8265006130714777223212) (lf 59926403915789) (lf 59926403915789)) (node (lf 990909030104334484) (lf 122607894986788) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 9002956945263654748180) (lf 16577650871) (lf 16577650871)) (lf 1008913530458210348)))) (node (node (node (node (lf 1204363) (lf 138549404860468) (lf 1204363) (lf 1204363)) (node (lf 7583834153) (lf 8855392013067104190508) (lf 7583834153) (lf 7583834153)) (node (lf 6510288983) (lf 105015978278950) (lf 6510288983) (lf 6510288983)) (node (lf 8255135803) (lf 1062942977795899428) (lf 8255135803) (lf 8255135803))) (node (node (lf 1704078) (lf 6862945485923151052828) (lf 1704078) (lf 1704078)) (node (lf 16711622839) (lf 981890277923356724) (lf 16711622839) (lf 16711622839)) (node (lf 123709958095056) (lf 1062972121699680338) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293449) (lf 7453376409769309945894) (lf 3293449) (lf 3293449))) (node (node (lf 10478164982626875818004) (lf 94569274638376) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663171) (lf 117661569302606) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063144) (lf 990889780730806280) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342667) (lf 882806687940509752) (lf 3342667) (lf 3342667))) (node (node (lf 1035927981061849222) (lf 9298167911833444024360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438002440724053245970) (lf 12818513928) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 1062952875548573708) (lf 16577896691) (lf 16577896691)) (node (lf 954870333855924252) (lf 1062977062656868440) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 13221601413) (lf 1008913531397734458) (lf 13221601413) (lf 13221601413)) (node (lf 1089973376418857106) (lf 426030) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675210) (lf 122608164421682) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 114361826410532) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46732801187861) (lf 837755296490569756) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393259) (lf 1080981565829988404) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 76971719622664) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 103365502238762) (lf 3359007) (lf 3359007))) (node (node (lf 990895282651873420) (lf 1080956277062221864) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486466157489704943750) (lf 138553095848026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 945863679390810120) (lf 16846250155) (lf 16846250155)) (node (lf 3375457) (lf 1062957276816310340) (lf 3375457) (lf 3375457))) (node (node (lf 7046766601) (lf 837764092583641132) (lf 7046766601) (lf 7046766601)) (node (lf 48933972369429) (lf 882810539720867852) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187077582389300) (lf 891794094777729044) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 819747495654899752))) (node (node (node (lf 5033271307) (lf 14631329882) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 1080969471201902638) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890978005) (lf 14966816856) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056887) (lf 990900775847247908) (lf 1056887) (lf 1056887))) (node (node (lf 1237127) (lf 105563585773596) (lf 1237127) (lf 1237127)) (node (lf 139100906021021) (lf 9298167919530025418806) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 108856349065224) (lf 16443580645) (lf 16443580645)) (node (lf 3178801) (lf 8707800044979138199594) (lf 3178801) (lf 3178801))) (node (node (lf 4362346525) (lf 8855256902879259574312) (lf 4362346525) (lf 4362346525)) (node (lf 7046995977) (lf 8265123247394833252438) (lf 7046995977) (lf 7046995977)) (node (lf 1135037413930598572) (lf 1044949469739221000) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3441009) (lf 8560199085085080240196) (lf 3441009) (lf 3441009))) (node (node (lf 8633913990596238000266) (lf 8855256905078282829868) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135043605) (lf 1004413777510744084) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 7748515297854340235284) (lf 2023543) (lf 2023543)) (lf 107213926809644))) (node (node (node (lf 10537246859) (lf 1135024766928781398) (lf 10537246859) (lf 10537246859)) (node (lf 1515577) (lf 1080981565829988398) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 108864469663814) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 1062977062656868388) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959660571) (lf 9150512887853136592924) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 8265069192104676802624) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 990883183660941320) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 882803389405626418) (lf 3506491) (lf 3506491))) (node (node (lf 30239724216359) (lf 117659019165736) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 14965571592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8657969257) (lf 891789696731217932) (lf 8657969257) (lf 8657969257)) (node (lf 3391869) (lf 936857580050448454) (lf 3391869) (lf 3391869))) (node (node (lf 130304812884109) (lf 116559775957036) (lf 130304812884109) (lf 130304812884109)) (node (lf 1098999269653250196) (lf 122608700391460) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 113643749955258445950812216) (lf 765703198936973348) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1116999921515298860))))) (node (node (node (node (node (lf 286739) (lf 1597486) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 136350985551916) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215052822) (lf 12818513956) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456441) (lf 990883183660941348) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 774704907278172292) (lf 1080987068958376032) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 66524816023607) (lf 1135030259721961518) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 1099000917913403462) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 7674647266661679644710) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550643867) (lf 9150548916650155622428) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 8265105220901695832128) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121098345) (lf 891806189405683720) (lf 8121098345) (lf 8121098345)) (node (lf 3506497) (lf 9002902918560800620594) (lf 3506497) (lf 3506497))) (node (node (lf 88858040197222780681601030) (lf 138549740404776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712209) (lf 122607492284424) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 1062926485121433612) (lf 132507192074449) (lf 132507192074449)) (node (lf 3359103) (lf 1062958370959065158) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7158066364012550996100) (lf 963877534855512118) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439284441139) (lf 9150548925446248644652) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901717) (lf 990896932522786854) (lf 8120901717) (lf 8120901717)) (node (lf 16846315739) (lf 97862440861732) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 774704900902060060) (lf 5570453523) (lf 5570453523)) (node (lf 1116998273120780456) (lf 14362001460) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106994141370981130044981282) (lf 129755190755416) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 990883183661350950) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230805) (lf 8855211866882985787432) (lf 121506572230805) (lf 121506572230805)) (node (lf 116561454579844) (lf 123159530176596) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925227) (lf 1044936275599491080) (lf 1925227) (lf 1925227)) (node (lf 3539279) (lf 936849883469054008) (lf 3539279) (lf 3539279))) (node (node (lf 57727112241189) (lf 837764092583591980) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361377491) (lf 127558314950664) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 8560181039900245147660) (lf 16577880243) (lf 16577880243)) (lf 1008913529384468508))) (node (node (node (lf 2617434119) (lf 927848738507571264) (lf 2617434119) (lf 2617434119)) (node (lf 29140480991253) (lf 12214255662) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 105015306551346) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 134153036005412) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537312403) (lf 1116978477548290076) (lf 10537312403) (lf 10537312403)) (node (lf 138001260044443) (lf 1135039055815114804) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 882786895388639240) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 7674728333653995716650) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614215221262) (lf 864783491727261736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5973352519) (lf 9150539936938691559502) (lf 5973352519) (lf 5973352519)) (node (lf 13429734148749317144620) (lf 1098986069003108360) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3514795) (lf 129754989428824) (lf 3514795) (lf 3514795))) (node (node (lf 127555698237606) (lf 963864884029063212) (lf 127555698237606) (lf 127555698237606)) (node (lf 46734814781461) (lf 122604942458892) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 846774596413046804) (lf 139104664576213) (lf 139104664576213)) (lf 13087604776))) (node (node (node (lf 10403029131) (lf 16913031292) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407757334) (lf 14630469678) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218709) (lf 1004411581708681284) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056415) (lf 111056580591652) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 9150449837458353291292) (lf 12282159239) (lf 12282159239)) (node (lf 864795044787617948) (lf 138550948364346) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1099008067021611204) (lf 120952453365768) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3424565) (lf 8707908131370195288106) (lf 3424565) (lf 3424565))) (node (node (lf 352291) (lf 8855274917277769089064) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 129749620555784) (lf 7449731119) (lf 7449731119)) (node (lf 3342709) (lf 9002956971651933814852) (lf 3342709) (lf 3342709))) (node (node (lf 7315234859) (lf 8855274919476792344620) (lf 7315234859) (lf 7315234859)) (node (lf 117112149942421) (lf 1062972117538930708) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 7453376399873705295892) (lf 16712130791) (lf 16712130791)) (lf 878307491996762156)))) (node (node (node (node (lf 1204357) (lf 1335348) (lf 1204357) (lf 1204357)) (node (lf 7583686701) (lf 8265069181109560524844) (lf 7583686701) (lf 7583686701)) (node (lf 999917328870719638) (lf 127558314950692) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708437688) (lf 103365501861924) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1171591) (lf 1135030264486920288) (lf 1171591) (lf 1171591)) (node (lf 66524279119913) (lf 1008906378532012084) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555800657) (lf 1062972121162809418) (lf 53332555800657) (lf 53332555800657)) (node (lf 3187075) (lf 882808892198256678) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 9298167905236374257692) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 9298140903429819285568) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 1044928579017981960) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195205) (lf 1098976173398622258) (lf 3195205) (lf 3195205))) (node (node (lf 127005875314855) (lf 8265096200508301541416) (lf 127005875314855) (lf 127005875314855)) (node (lf 15101206735) (lf 107764957872136) (lf 15101206735) (lf 15101206735)) (node (lf 132507124990160) (lf 8707628891700623392780) (lf 132507124990160) (lf 132507124990160)) (node (lf 3506559) (lf 9003056051943247773766) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1409392645) (lf 1116999922186387510) (lf 1409392645) (lf 1409392645)) (node (lf 102816619585683) (lf 9298167914032467279916) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978123) (lf 1098983323579875366) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 891813885987192868) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 94568469331996) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 16912449588) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876163) (lf 1062977070374420584) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 846774597889441834) (lf 3326229) (lf 3326229))) (node (node (lf 103914386137229) (lf 819747494782418984) (lf 103914386137229) (lf 103914386137229)) (node (lf 5839118407) (lf 119861129461846) (lf 5839118407) (lf 5839118407)) (node (lf 16040960235) (lf 12617187336) (lf 16040960235) (lf 16040960235)) (node (lf 3293523) (lf 1044936275599753272) (lf 3293523) (lf 3293523))) (node (node (lf 3825541157) (lf 954857684640055340) (lf 3825541157) (lf 3825541157)) (node (lf 8929188018558074372242) (lf 134155384815624) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 8707800028486463782924) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 774711505823563816))) (node (node (node (lf 11208417415) (lf 1008911880586788928) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864357) (lf 12482723886) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605909) (lf 105015709204536) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 945863679390810148) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14295408773) (lf 10469408796) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150619963546) (lf 9298023804341949300790) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 1098959680723648520) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 7453376411968333201450) (lf 3162407) (lf 3162407))) (node (node (lf 1826971) (lf 1008898681950601256) (lf 1826971) (lf 1826971)) (node (lf 5973270537) (lf 8265105231896812109908) (lf 5973270537) (lf 5973270537)) (node (lf 139104396091621) (lf 1044943972181000200) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309923) (lf 7453376426261984362564) (lf 3309923) (lf 3309923))) (node (node (lf 90068884532267570048622626) (lf 6863008545114027376684) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51133264076821) (lf 105013292859412) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104664461525) (lf 801722103438393364) (lf 139104664461525) (lf 139104664461525)) (lf 1008898686447255592))) (node (node (node (lf 13624270987) (lf 1008922875703066708) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 16912449582) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520916) (lf 122608700555332) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023615) (lf 1062964968028782628) (lf 2023615) (lf 2023615))) (node (node (lf 12349259924) (lf 117658213859356) (lf 12349259924) (lf 12349259924)) (node (lf 1135011022429847708) (lf 116561118134336) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7986798631) (lf 801731996492808200) (lf 7986798631) (lf 7986798631)) (node (lf 3424567) (lf 7748461271151486107698) (lf 3424567) (lf 3424567))) (node (node (lf 1466531) (lf 7600923341861002149928) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212802) (lf 9298276029010826690656) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 1099005860212703240) (lf 16040943823) (lf 16040943823)) (node (lf 3424633) (lf 9003002007648207601732) (lf 3424633) (lf 3424633))) (node (node (lf 3020201997) (lf 7600923344060025405484) (lf 3020201997) (lf 3020201997)) (node (lf 134705007206549) (lf 122606955348004) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 7748542319452104507412) (lf 16577880247) (lf 16577880247)) (lf 954870334929666092)))) (node (node (node (node (lf 1204359) (lf 123156241842228) (lf 1204359) (lf 1204359)) (node (lf 4362444841) (lf 7896161321232462676012) (lf 4362444841) (lf 4362444841)) (node (lf 53332287348821) (lf 134155384815652) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615675) (lf 945849385739436068) (lf 8389615675) (lf 8389615675))) (node (node (lf 1163404) (lf 756690502392545308) (lf 1163404) (lf 1163404)) (node (lf 12953526455) (lf 12885426228) (lf 12953526455) (lf 12953526455)) (node (lf 106390194929471084095471648) (lf 1044957723055947856) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3318163) (lf 882796792335859750) (lf 3318163) (lf 3318163))) (node (node (lf 51129237020685) (lf 774711498374479912) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 9150666030031676768320) (lf 680003) (lf 680003)) (node (lf 136904835899561) (lf 882803388063301640) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342661) (lf 1098981675520393272) (lf 3342661) (lf 3342661))) (node (node (lf 1035927981128999074) (lf 9150548923247225389096) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1728595) (lf 122609505796104) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 891816089708183564) (lf 7852679251) (lf 7852679251)) (node (lf 878301993364799516) (lf 1098993765584666706) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 4630683653) (lf 13087752250) (lf 4630683653) (lf 4630683653)) (node (lf 837769598262853778) (lf 100059182432302) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139035) (lf 105014769680426) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025499227619436) (lf 1062950674377408548) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161240211) (lf 9150359765465805717532) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 1008922871206674484) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 103363488350216) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 828755795830571050) (lf 3440925) (lf 3440925))) (node (node (lf 846763051944411276) (lf 927833887449923624) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 963883583311200390) (lf 123159932829786) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 891820483057057800) (lf 16040943819) (lf 16040943819)) (node (lf 3391835) (lf 945863686504464452) (lf 3391835) (lf 3391835))) (node (node (lf 57727112224777) (lf 1116987273641312300) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133264076883) (lf 1004396184787566604) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528305913909) (lf 8707908114877520871436) (lf 66528305913909) (lf 66528305913909)) (lf 107213658423336))) (node (node (node (lf 1188972292462395396) (lf 13826023502) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11363716797751741530132) (lf 927847081589604398) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332555767837) (lf 122609104027722) (lf 53332555767837) (lf 53332555767837)) (node (lf 1139548160517701820) (lf 1098986069003108388) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5838921751) (lf 100066027552796) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472891) (lf 9150539923744552026166) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 101158828146696) (lf 7852564517) (lf 7852564517)) (node (lf 3195179) (lf 9002902914162754109482) (lf 3195179) (lf 3195179))) (node (node (lf 1564815) (lf 100066832859176) (lf 1564815) (lf 1564815)) (node (lf 5436383241) (lf 9298140914424935563348) (lf 5436383241) (lf 5436383241)) (node (lf 9298240007368016167084) (lf 1044946171204288520) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309933) (lf 8707755023276515573828) (lf 3309933) (lf 3309933))) (node (node (lf 837764100167843978) (lf 7822239236948668891180) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 64327672045637) (lf 122608164175892) (lf 64327672045637) (lf 64327672045637)) (node (lf 1117027414004498644) (lf 103364025843732) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 1116999921246863400))) (node (node (node (lf 1155085) (lf 1008923977362178134) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 981901273039798318) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135028616763703452) (lf 1062957277017636932) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1126035162746568894) (lf 129749620555812) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 1507478) (lf 136349911810076) (lf 1507478) (lf 1507478)) (node (lf 516155) (lf 131954281152576) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 891803990382395400) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 990895284060651570) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414891845003001860) (lf 9150449844055423057960) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478159274122) (lf 122604941836296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194665) (lf 765688905285795852) (lf 7584194665) (lf 7584194665)) (node (lf 3187075) (lf 909835982286176326) (lf 3187075) (lf 3187075))) (node (node (lf 103915460059277) (lf 8855301941074556616748) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098999269653364884) (lf 12819333156) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9150697582724241866934) (lf 1044916484390453268) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1080958479508570156)))) (node (node (node (node (lf 1335435) (lf 864791194952532022) (lf 1335435) (lf 1335435)) (node (lf 1369129474180087848) (lf 9150539918246993887276) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 66526963769431) (lf 882810541465698342) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599027) (lf 103366038798372) (lf 16980599027) (lf 16980599027))) (node (node (lf 1704076) (lf 7084306414808068325404) (lf 1704076) (lf 1704076)) (node (lf 12953526441) (lf 1008911876090232884) (lf 12953526441) (lf 12953526441)) (node (lf 15101313232) (lf 1099000918718709842) (lf 15101313232) (lf 15101313232)) (node (lf 3178765) (lf 891803991590617126) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875817996) (lf 7600833269868454576168) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1728707) (lf 119860592590926) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 1044932977064558600) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359055) (lf 7453376419664914595896) (lf 3359055) (lf 3359055))) (node (node (lf 1384489) (lf 9150666016837537234984) (lf 1384489) (lf 1384489)) (node (lf 102158438020455122562727954) (lf 14965997576) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 1098981672567603212) (lf 16846332147) (lf 16846332147)) (node (lf 963877533110681628) (lf 1099005860212703320) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 13221666949) (lf 1116999922454822970) (lf 13221666949) (lf 13221666949)) (node (lf 8929061901273685835922) (lf 113254932578350) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 882810542271004722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 12617187364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10182836931262867980292) (lf 864776894657445916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001394393243) (lf 1135024762163740724) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925283) (lf 1044912086343319560) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 1044938479052324906) (lf 3490079) (lf 3490079))) (node (node (lf 270363) (lf 1116985074618056744) (lf 270363) (lf 270363)) (node (lf 5436399685) (lf 131956428636256) (lf 5436399685) (lf 5436399685)) (node (lf 15772246187) (lf 107758045659144) (lf 15772246187) (lf 15772246187)) (node (lf 3408225) (lf 1098986073835339844) (lf 3408225) (lf 3408225))) (node (node (lf 128105521160359) (lf 864785690750517292) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132995625029) (lf 1004410478438940684) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434528969722038816768052) (lf 81369766330388) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 878301994170105896))) (node (node (node (lf 2885804043) (lf 15033720928) (lf 2885804043) (lf 2885804043)) (node (lf 30239992635415) (lf 1116998268757737518) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218715) (lf 120959098388572) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007735) (lf 1044943972181000228) (lf 1007735) (lf 1007735))) (node (node (lf 1499287) (lf 7600923335263932383260) (lf 1499287) (lf 1499287)) (node (lf 106115557073053) (lf 8043645209526441345082) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638241477) (lf 111055640756232) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 9002956957358282653738) (lf 3244337) (lf 3244337))) (node (node (lf 6509830173) (lf 9150404808059149271080) (lf 6509830173) (lf 6509830173)) (node (lf 7047159889) (lf 8855419057754612645974) (lf 7047159889) (lf 7047159889)) (node (lf 1135039063399366828) (lf 115454627168264) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3457393) (lf 936856480538820676) (lf 3457393) (lf 3457393))) (node (node (lf 1053944578863022218) (lf 9150404810258172526636) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510330785989) (lf 1004418175557320724) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 882786896731209748) (lf 8121147479) (lf 8121147479)) (lf 94568939159596))) (node (node (node (lf 11610988683) (lf 1008926174237950042) (lf 11610988683) (lf 11610988683)) (node (lf 35737953558581) (lf 1117010363385823278) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 122608834773062) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 1099005860212703268) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 8265096193911231774748) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 9150512907644345892928) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 1044926379994693640) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 9002893911361545863218) (lf 3350935) (lf 3350935))) (node (node (lf 30239724199943) (lf 119858042454056) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300615) (lf 105014500835336) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584161873) (lf 936825693676011532) (lf 7584161873) (lf 7584161873)) (node (lf 3416479) (lf 8560226107782356140102) (lf 3416479) (lf 3416479))) (node (node (lf 103365704237196) (lf 117659287601196) (lf 103365704237196) (lf 103365704237196)) (node (lf 1761367) (lf 111063492804644) (lf 1761367) (lf 1761367)) (node (lf 113643491687329514818043960) (lf 828753594659684388) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 13086654510))))))
set_option maxRecDepth 524288 in
private def p25237 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x111624384448883121c220443f890e10fa221c48708851276242849c9ec70c6c7b14df1853a37c2816c31f20593f662448fd888ef05bc23b4fbf807a3efa36bc03f0dad418e26e85d2a0c302740258198a0bf03c482ec151012d416e07080f08e671d1c39946ef8ee21bba82cc04b02b5415e18582a6a0ab1ab43b2505389c60caa828c54b0a9e13127b1c0530a060cf26f8c3010bd6037c13b4ddf88fa1a2c24a449b88ce126a1eacddf07760f541e88ddc9bbf37c41e483c51bbd37c66f883dd1ec5413e0ae80fd02394136087808d02b5412e26d8520a0931a0c2128457207e057c3a4c749023a1aee38586baa08f1894165449988fa1262822c4f90a41410e2b58569098941063a0876f8ee21dba81fc47d02be115c24a503d9bca3db41de8f66a077198c3285039863e0c641fc50378aa6194a5b3c45108ae2d9a81ac8f708ae2d02819c69520561312818c48509350b3617f82cca05f02bc1d8502d890e12241d5502b8a0213f433b422b82d208aa1d7c31f015e0eba814c6250599409e18f83ae8d3b1cec34e502581be09e2811c16b09f2065a167c2ff059d408617f8625059d407e33c85b50c714076042809aa03736240f38d9c9f0b3e147b483511ea51b560f686d49f0b0d741a28f84a033198c30850178cf618e280ac0e10821404e019900ca0230524078500f82ce018c0e9500d89a20c8a36ac4d10a560c440b3805b0066074c36a83228e2b1cec38a500b829203da804c0a5006a09441e48fd51fb51ab639d86aca00f138432585d28d5f1bfc3574e338a0638ca802c0bd0239400e212849486130bf4184500185c60c2a7fac67f060d3fbe7e086c29fdb187c33b4feb8636122c244833c9fd3181c33b4fb380c60742370c7770dc13dd67d984d709a63dd27d9ce55099e395a799c0b90765099617c82648e1f06dc3874f2d82be058446f406b80d60dc236dc7890db5046e23e849702363cae39f8f278efe1ad2792c0e101ed187e310861f09893c56457844d140106660b581989de301ac1b94e3382d63eca29dc53b06e60dbc00f862709890c3617e830c9ba71374304851c9b2701ac1ba47558e0e1d163a387448e3300ec05480268d57037c14b80f68d37187408182b08d2f0bfc31686958ad219da349c48705fe18bc33b4329807e0ca2347c5cb0ca911de2d680b90475031612583dd014603121efc6c5036f1de434d4059898e016479784df1c663c740b1803907be11dc0db817888ef01647978e3309b63fba1efc6cb0d2e1c5478a80591e5e137c78e84dd09b63cc47f58d93062238cc01c8f33098e3f8c1918dd3076a00ec0978ff501a106de02c8f2f09ba38cc79984b1095a09441248dd31de202b47d4823a80b3349471981b71e4e016479284c71fd2138c798852903e205d436386930eaa0f7c2bb854487bf349471981b71e4e131c7f484e31e6207c40ba86c90d2a1aac36386930d461b0c347871900b23c947f68f33095e11dc6c9803d07be0c9a23bc6351e5a18cc294831500ba0f7c1b5807b0856045423b43df876a18d479683df07da3cac6e980a504a2030a7f4cfe91a493ffe31286769e4f00ac719405980b2349425784ab1e4e0dca7fec1e1010d3c9e7fe83631e4d3ff61bf83511e453fee7f386c69fd30d7478e40599a4a01ac6c9802900ea3adc7f48059098e38cc0db81750d8e1a4c351802900f13fe6327855a9fef058c01881f502f13fd61888fe30646374c1e280af1e553fce38986950d5603027f8c2bb02b51c463888fe78ed21d5236acfe70da93fbe0f88f309fdb139478e84dd1e5e0d746924feb9c6607d42a180311e66058c26384b1095a0c4419084e71fda3fac7ed81791de2374c056823d1e2a0aa415a8eb700b614ac0e986d50d1e1c343a983230b7215227f6c311098e12bc25686c30d961a3c34b87190e2a0c8c7f183b507ae0f146e98f2d1e5602bc1d8842b08663c9402e852906d53fae0b484c709ba38cc79981f5049205e27f4c1e91c653f9e3bb870c9fcb045c03d4fe389aa00dc1ee83229fc31304256832a9fbf160c33b4fdd8b5618bc11e4fdb89ae09440bc4fd98bea03ac2084fd78eb61aaa7eac6c90d2a1aac0614fd3807a0ca27e8c56d0b1d3f3e31184409f9b3f340f881ef19813f3665981f319d5127e242849e9f8f0c747e34fcb81da056a7e4c5290a913f1e29f807506e502a605580a902b53eae0b78faa9f8b157c0ad4fc38eee1c6236bc3190dad3f063bb86d48007000c000852b03a11d46070815a8e5b1a5439646918d221d427dfc4df1f7b0c6419446d789ca0fc419546d18da21de436b46cf8eee1b3a7ddc0810271157e07280e9004d156e2af84ab0ab5038e07380e3004d3ee606e80db004d0c2e17e830a9f6f188c08484409f6b163c26d85909f67014c0cd4fb185aa0c2a7d7c6f70f121dea2edc0ad047517562ed84ad0ba925564aa828d04fe0a2c4af495592aa2b34140897692ab0a0c14789549b1f07c40f781e31b1d360e73b81f31b053eb60f981e51d813eae05685a304753ea606f80f6820b041c0828ee89e2f0d0c1ae83591a9905d60b181749c5705ac25a82310339091671582451c8e090477c4245848a093c70f4ee9815a009c260823c9c5738ac77482491e2d3e9e025804f02b503d606f80f49f4b00f41954df3807603421e5c3b9079637ca7d1c161060d) (q (ReplayFast.packedGroup 6 0xe4c24e5113871e127a888c393093d443e335858ca21b04443178440a217172c3075109811a023c013510781fa185c158502185b64082882c5f304f5440e16f830aa203178c06b8266a1ff0a841865099839a426287ec459023d43ee37786faa1f31be43a64e3588962cea693cd27037a06c471a4d279a4e06cc66b471980d205b438c500382be03fc2269003092943de0f981f11b0943d673e81ef1b6d36d62ef90f30ee61d143998499028210126c1cd8303e207bc6da50f38bbe17f2878c0b70166056a877c385072943b60058015010d43ae17f810702b509ce7158272a193035c864506b839a41aa874c06921cf14d40ed5095a00242545368af9041a281a872c1db00da01a404d50ad85ba42b284ac387212940a608390288a4b168c2eb45238a4612a429250e381ae178c0a386f104c9438606480cf004d437e1d08410a1af435c0868236a1bb13842e950d788ee435c11c41dd8a7a077286dc0cd0275431e863811ca1b3116447b50d78b56110286ac7230e85434e113869aa197035c86550d1815a08da867c6f70d3543360758412a197120417b85e3044e0994379c6f30e9d1e2e33e878aa193178c132437b86f61c82863c6b90df91ad622c86b4a18b0b4c18550c3807a411a852c2ff214943060a5809ca17f13fc19d50bd8aa6163a85dcfb901ed42e625d85d6a16f1cc43a050b5823e42ce35c8706a163021404b50af81c2104a139c273047542b60839020a157033407950a98cc6195a853c5ed0ced429631482cd2147169c33b50a18e0e427e3a28498a13b16742eb509b88b219f41b4509981fa185c15950978a6a076284ac085013d1d462448750a12718ec848c7630e05423e7dc80eea11b032c06380268e971c943a5437b8e62101a1b3c36706f5422e01e8326a11305ec0e2508784fa03e2842c6cd0e2d420e83b809688bf117c81850818106027a83fc08b06f941f63178444a0f7020c03f8026a0f3111422183a108f141de0a880eea0eb1074839c32f0bc6035c203507181be09da11ac629046941be047809c846b042c11a82d0a0db0a7c18646bb8d761e12835c1030c3a0aca834c15101e1419e048809c8f171e2c1b4506589f20662826c503067540f632583fca06707d47f090259ff61522806c0cd02714026088862f088511ae2359030a0073cac08f4ff581c202ec0784fdb8eaa0da27d9c0fd023d3e8e31184429dd30cbc1be47918d1a1c323c7c61508611e3606680f08f1718ec3b1873e8f131c5435e478789b614723bfc0b90b5a08f23bec00b002e03423bcc16b20651dde18090248237057c08d477187aa40f23b4c683200504160b781048ec305bc774449b890a126a34ac4872099188631086948e8f0bd47fa473b82c6402239cc31120191c2e2968fb28a7700d47ed4497863a14ea062c0370189073e0b381ce83a7059c0e941d182ce07421b4c47d092d099e17c8266831705940c5418982ca06220c3c165030d0abe18a836884d30be4134426385f2098a130c2f904c108b617b82ae84130bec104417782c605da0b9c16302e505e60b1817882d305a4116439d85ea3e8a183c2f5060d0c8e1888322862f0c5c1ce437b89060dea358c70b0d611c2638587088de71c2c37946e98e161ba20a3c747028d1ae63a386b88e4b1d1c39246ff8e8e1ce2004c6ff00111b3637f86cc8d531bfc35446a78e761a9a397c73b0e5d1d7e3b0875e8e471d8439146e78ee21b9a398c7710e611d8e3bf877c8e6f1dfc39b46f98efe1be2372c77f0dc91b063c486c08d331e2434c471f8f121c7a37bc7890ded1bae3c486ea8eb71d6c3b146f58eb61bd238dc7690e351b7e3b486de8d471da435140d98ef2036235fc7770d7d1a363bb868c8e531ddc39446618f1a19823a7c7910cc11d363c586608e971e3c33046c18f0e1982253c74d094d1afe3a584a68d7b1d3c25341478d7e051a358c6c1028d1a6635e814681b31ac406c40098d320022346c68d00111ad60af847d092e1cfc3bf86b501fa04743be86170c721cf43c486f704960ac2829c03f07da0caa156c2f705590ac617b82b085670bdc159443188fe10c2202c4810809101e240840686fb120c1be436b862a0daa1cfc317073d125623e8494892311f4248449388fa124a1e5c3d30795411e18c90529bbf05846ef502f85fe411a7e7c4871f9d3e9618c8fa4a02b122480a502985fe40a2807c31f205d3fde296900e80d70c740354f338b5a3cca6c9c31d1b253f8e1888fe29fc3134c7fb4fdd82de3f7234dc2f70d353bc618e8ef09fa700f47f0432986320ca27dbc3191fa511962328fb6870b122c1c241d782da075a0edc16d03b507660b681d8887b121c21e432786320c9a195c31906550c9618c832486ef0c741bb4371863a0dc21b7c31d06dd176e0b785da84f30c0413c427b860209ea1d5c31f07550b4617f82d085970bfc16542c985fe0b220cdc16b0335065e0b58196833b05ac0ce41dd82da077211bc16f046d08ee0b7823a87670c7c1d943ad863e0eb20cac16b03290cee18d833a882b122420a44138912104a208c489082109d6180827484ef0c0413b4fb185fe3ec211fc16f047d08e60b78238847b05bc11e41df82da077a19ec31b06790ce618d8338866b0c6c19a433786360cda1b9c31d06e50dd618e837487630c7c1d8440d89121032207c489081d) (ReplayFast.packedGroup 6 0x2ec2448cad026223bc07f811aa1f3056404b4b3389122cca5afc61d21f2434a5aec7730ed605ec3a286eb04ce050424c4b49890a1224243848b16ba2d7c1c58b48a1230584345861508961d1c8488638a3270d741a88c6f18fe0cdc19a9191801612a47de5183a3062f2a5dcc2471771463e324846ea3171224243918aa31b1684816518b815e0eb28c4c31f1e65461e243848b0a6714cc1b75185890a121c327846ea3070d745bb51819406112c50047118a521344388517f85460c320e1c16b03854136029904c8ed311f422a85b30ed241042fe517d853209e28bdc1e10ab945e60248188a28701748a14cc583ea14ea661ccc50492092c6614cc5998a094466a51778b12155425985310a5e3fa48a5517589ee0ce28b9c52d00b607a41b5871d0d5201e28b8c623087945be2168b248e7707a439d516d8a6a07e42ae516b8a6a15628b4c53306e5305636586a71829459e02e8529055d459602e807aa2c71cbc36c516186a2396a8afc3511f0d31ce1a88d7c982b017403c4c1184d608ea606c0e1081d302e25584a906fe0ce400a8372980700e40bc4bff806200ac65c46d38312088436f86d297db08fc18082fd033e069c0d282a70c122e925e7c03b01a22ece00e808695d306840ba46bd85fe0bf409986bc94ef08fc1038c3685db07f417f82fd05d916f617f82fd0b791d960fb8c20873f029c1cf46bd8c9a0baa1cfc59b073d16ee384877488cb2fec603835b16f502960528c73176630bc6018bfb05fe0c0417e823721a208e400e8bcf096a165425d84ad0b46077c60a8bed17ee119417582e9026a07f42dd8c0b0c6a3042232cc1518062fec5e783c70cd20bfc33a82fd0c6616ec173813508ca302c1fd865122662ffc2168ae914ee073450c45bb878e07840fe8c110a56457c188823f02ca1d5c3b286bd0a8a16ec27585750bf2146c606515f8e2a3f8a7eac6cf031131ce0528c7309aa2fea639c0a505fe0c0460c8c14814b089405284d909ae31ca388c3230e22151a5bcc2ff05fa0ba404282ea814b3f548ad915d007230bc5bc915f014a2e641ad8c98a2bf44f45d6835b1951029612880a502ed2de65bc835b17c1452e26d914aa2bb068411f4fd5a2b62ef48ae8bd8814b0f240528fd4a2bb08946178c6d22ba078439d822518e545766108c3103c61cec639515b85fe0c04868515985fe44e28abc17b0381455629a9138a2a707d40ba5143885a0daa7fdc17316eb3fec2a343cd879a1b0a014cb75005a00a45de4b75971e00cc5ba43cd9f860aba11fc3cd228608fa8a8c039005a2dea8a7c12f010d453610281ff0a6a077a8a5c5890a35074e7e081d2a26b12cc2ae44e985fe0c040ec913503ad08fe11f84e9079945262598554a28f12ec2e951418b4202bc1f49026984f0c0417e8c269907092461f4c7385fe0c0463c8c19187d13a62748c7319062e9289cc06903bd320e89c83451905319602d807889d313a45c7913906862e4a274d13906a20d7463243138a7e01d40ef423f879a44e48a084c709be139427183010952065c0cf819d05fe12ac00a81df095a005c11f8313228e328c1a88c7c86272eb45d48b93174a2dec5c18b850a560c4c274816303d6166412486bf0d8605ca8a3d139228e0d3c1b28c82a28f2e4c1a68ba4a287054c18091432045427e84f86f0a28b10b44785143837e03da8a0c153227f0ca4078513d85fe0c0460c513b87be05d20a3c4830116051a89cc301226f140c029819ca26b12cc00a819ca26714cc6c951238402021a7d2c4df20a50bb6327813505d90fae27283eb1f4930be17f8301017302e42d6823e985b3f9c2a24c2396fe01e2610c2ff0d21307e17f9096983b04bc1734c1b82ae025a60cc5a304712fae02d807a97a70a9430843cd879a2faa5bfc6a30d8d0f365bf8c23079a0d6c60f43cd984230641e6824717a6092436b8c2e879b44b41e6912316fe00ac6108c19033e44d460e85f90c1230bc26b8599183605da60ed1352266307c8918c211832054c17f82fd01e200fc61686c90eb644dc1f880cd185e135c2cc85c10c660bac60e513789be0caa616d133183e0f345bf802b033e05dc26b84d3185e30b460e83f1226d44d68998c1f226a448a89bc64b0ba944d61da84df02a60cac01f80f0a2672dfc1ad8c22a2631684897c4dd0bad449e0988df2a24b193c175469180d2075a286c6c50d221b1c7f384cd03e215dc2a384a50a19448627b833a862f166c053831698430f340cf82ff060208e411b847721a2168c0508c2117a630bc1e48251006a135c7ea8176985305e460dc5bf0eb61b221e6cbeb22420c041e682fd151a306c4a14c27a24e0a9a60dc211146d16f632582e8879b2fac5bf81b106020bfc17e912d02a603c48688c1918362dfc8978c290c1230bc2cc8beb09ae00ac61185f9224a05dc364875b0b7e16f41e68633184e307409982eaa25f0d94611512d82a603da895c5a1201d44a60a980f09837449418082fd155a0a9c60d82870512251a893c66f0c1544965f59121a242306418082fd0482092460d8c2f054e1824891cc2316fe0d94614512185fe0c0411c90d10b462f4c617825117d5447e17b86170d81447606b85e3044e09fc13287470dd61c0288dd08502e90ea625a83390752105288cc5190b19428e2d590a2a22f1784113828304c5445630b863a893b))) (q (ReplayFast.packedGroup 6 0x51a219c1ed08650636073818c9fcb037c8be4bff80722ffa7f1c15f21351c2e188901282cf059c385453b82c614ea1cec68b073907ee0fd90e89f770fa48954ebb83c63aea7bfcf7f041a08443d74f7f8f86082c3f24d2782de05b417482f1020e0b420ddcd27035e06ec674443380b614ac0e8437588660dd27b1c13301a13d5605480d09e6717d48664f1389e613d433b4769884a1da26fdc4631bf53bee2f082649bf70e84220c109088137b633586650b5e410a1d4c4b7095e146a1a5c051066d0cfe19f835706963d4a19fcd4d067e34fa072c01701ca0ea26e8c4fb06713276339866b091203a42098c9b809a056a0c6c18d04f106e60dc8d26992f023c0ad43499ba20d2464e835119350d266e88c971a760d246a14dd19bda32746e88c9a9bdb325c69b4dd1993a0d8c7a84c9b99363d8264ec357193932c62758188995f32bc12482471bd932be6e582511e0d32b66568f1304a23742656c249048e37ea652cf5904923bea64ec35d068a3dfa64dc36306963d5264bcc971aba0d0c6a54c9786aa0cfc6a74c8f86ba0d147504c8d834a321689d805698eb40ac7d3819a98cb053c0a690a304793186245809102b530e60a48c3884af089c12b4c4b8b2207142b5819c98770b841854c3982723eec03e8fb8980700e46014c2b8cca1942612d083010201f48474c0f82be047a115c59904552cbe128824b17e12c6e2448487089a2cba477c48911dd170632582f0805f00bc58d85c097cb100418b4bcb8912121c5e0c5a107652dae34190028733430c1cc45c196d60d942e04bbf9fde3fda5dbc26b0bb52e9e1e38322931726641c4898a970304c42384b6b8912122c5ca8f6317012da603481da96af04bc6f94b55877e45ba5a9d183177d2c762718fb696370d341a18c6e8e5b2edc1bb8bc08e57323c2168c9c8da7081c369471b83ea07a461d46af890a121c357471380ee43e2357c13308e111ce0998485090e0fbc23946a987c6462a351c64d0bb1192647b844d16811706244848b184a3d8c63f4595807e411a237c485090e114422b8b3687f710b41cf43e58b460f6e056823c8783410430040018a521cac396871b0e260dac0008738876f0a6407b4007a32e121424383b7000e11bc2388c9716450e663338485090e11bc23881350ca5001e1db8399193600bc65880070a861aa46468667090e32b432883c1085a18d45ab43b78732326c0178cb1000e150c3548c8d163a199c242866d090e32943058b2307da32b4328842d0c6a2dac20f8b68873305548a180f081870f948c6402f82aa1b5c078400782aa00bc0039195073231d2003c007195a030c8cb40c5895244d2061ccaf07362c8a003ccaf018631d427180071f6e2f2a061c447005e121424383210186033460780c5062b2aac467844d155103166588249189646641f940c398ea32c41da8489090e2f941fd80371fc60c7c799871718961abc051824b018500be0038bcb195e1224243831519360c7c799918b075a40b48c68c4b17ca005c25a859519623fac642802f195a0f6c58e848b065e2c6a017c24b090a121c861802f08de11c463a8633022a13542e0905501890c566578315195a46146304315862a32c43548c8d163a10b41e08b54862b32bc3548c8d163a12142438315195a10b465283b7083a2d4a18ac485090e463a003ccaf000e465c0aa831507330fc40784315862a13843548c8d195a01dc244814f090e0cac36b800f17ca04e41d68117228a326a18acb230c92121424383ef08dd001e3548c8d00ba32bc6588007195a2c8c351918b19360e641cd8c75078a00cc26a83230e1a0c54652439b89c6414a1ccd18b19362c741cc839b16ab12142438b530cda3294305841f16a91a8e5918cb10d52323402e8b1d0cda121c1da83ed07c631d464d8ca50c1600cc26a83230e1a0c541cd8b3b090a121c20f8b36862b122c2448b1d080232147b18c2b02ca1aa464683150d1a010c5d3402f8912121c1da83dd079231d464d9047001e0eb2003ccb10d52323402e8caf0d4630e4017908518ca2f9408b83db00f61a943538fd70d9603040038fe498cb42143548c8d088e32c4243917318ea0f5c63081f918ca326c21683f3143100be017803317ca31d48b9c6a9191a2c748a18c9b085a12143368487194a182c59b8487083e2cea8a1c3e7231542160f78c0e8d4732c40f281670d52323435186c71fca2f948428031181d42166328c9b181e10b48b94fe58a76303a351c52d00ba1a8c38d9143193631945f2802f1fc931962448487063e3ccc625918b07ce0ed463a8c0f006613541248c038646421460146a9890e122c354806b17951aa66078031230e32bc0fa84d306ee30e402d852b18ca1a7c35486a71f821d6436581d10a8e084c0ba4377890e122c03a853f06ed31960189187195e07d463244738c9a11ca8cfc5a30479467605d8b2286df121c245837106de0034255832aa3371dbc30051998912121c8c4511b8072446c1914b358912121c597844b1669325e333905302661b5c27186529667055407b4b1d963a2ccc64b919798ea46565d3835b1949325e0ac84e316933edc04b4b338ce21632591c15501e12c76242848b163a2d241ca8c96963b12142448b31166612242458b2307162c72591c15501e22ccc343848921f24654224844d16460334477519580ee) (q (ReplayFast.packedGroup 6 0x87a130c26113ce34446ac8d5102cf081c7ab86d102cd14ee1038166879b067c25584c7095207142b98b6906f2419c8dd90551ada15dc6c58d0f1aae14ac0318d8d1a8613946b783cd095a131c0b9853b049233345db8d1e9b1b00e41e681749b17362c6c684c7005605d43618fc30a56018c1574d6d9ada3b847c6834f1f393b861b2915e9b1b3b4c1a78ee09b173de41a78f929adb35446b6834d1acd32d665a8d8b06a236326d4c3451b513f567ea86c2a39f3b9c76683431da9468621385b30c05344e6898d0522f316cc39c4db79b6e33041a88da89a470d8c1ab8d22a19730b436340038ea61d647e086cd000605d27abc4f122f137de6fb82471e193a8e0ae8746827f04fc8a247378e6e1c0a63ac975239d28764f38a1d18e904fe0dd813f03c607c425584a90ae62da46ef83831a223b541a883451a473b9c26f8ecc999f279c6b38a1d9aa20d046a249e793ce3d5c1a78f6a93cf0d141ad8f8684c33a6c68083451d4504fe25584a9027e4684185830d00ee474c515826105c60b5c45a89e702be287407e8c0f1e4e1cfc6ef838706d21a0c1518a3084c3474c0dd891d034246841868a2b139606bc03b8a330cfa333c45a8261070e377a130c15f1fc647243a0873f048e1bbc7939003052e05141304ccf861612bc25584a90ce615847d8807d010204a44f389cb0c2e15cc63080e30abe432c4ee4cc39986333c1238d22a3a7247410989aaa3a338c4221426184c2277250ec665088e115c32885cf1439468648e875fa3421d7c4fb413fa22615ca090c121027e048a8e7d1a1124d45f62d8917ca08316d47f190410bf547363799116a09302f482451cb865a104a759c2271d65472622c8fe31e56048a35ac67d0d69420e027819a9b0f420c73e4d779aee361a6dece631b7a092c71151c788ba40c28e2c77f04f5470610782190a0e24fa6bdc1f31af535fe73681f31afd46ce10d820f14a906ee8d981baa36f1a0c8a1497592ea086c1078219126546ce26f84ab0952377c8e085729c5b044416841bb837612ac2548573228a46cc6ef49759c5a25d4106893ca36b014c0cc41ab99a206ac674457f809e15fa8d9cb69070638728d7cce5035238128c2ce7703ce386270ed1852366079c70d83511c25361e70e81e51b0d463e37286eca30b33ac874c1e719a535de0f981e71aed33b66618cec9c2b39b40f38e148c030c1c2dd86009e2f359478b8d3ea137354c6b783431a8d38c6088810905dd1ba6374874e9c5f2c441068a829c5b085c1058a5c98eb359c7ce835d1ed51d861c78dde8af70e5404e41bba13615ec3b084a90376072c0e0851709be28c48c78cd71c5a38bc1ab91bb1c6106ee49384a9037628c48c28cd7035237fc8a28fa918e906ee33581b909ba183a0dcc1b90375432e8658a249c6f19e42da85fc8ec315ec84d876120da46dc83682a314620a5c8a289270952142c67481a918ea38223b0c4ab09521d8426f85730122470404e4761a1361d8425584a90ce6071414c8573033a002c027804b012e46e463047618af643a44fb457b8af60c3484d857b236a12ac25486730cd6468428b8e37230645148d3818d20e2037c2b98c6101de019c15b803b0ec1469e8d389df04fe27e271bd1af1c6d38be7168e2f19ad46d60e5830d234131d633986650ce231d48da819a8af715ec8d691c3853e46da8e0c3831cb546de1518522a36b002c8dc457ba35a0a7c2bd41898da206222bdc57b213612bc25486730ce246d42bb8ce9228a02548db8e53007a46e40ad8fb9002a01a470d857f1c1206a48d8c207122915fe137819a8af715fc2bd91b08aff39f42bf8e6ca37f0e0c2b94e5b9cb646fc66d834119b946fe1a7835b1c9146f60b090a0a3770e0c0298338a373019c0948086a36f0d6c73a51b59cfa33ac1b28e76a36739f47308ceaa36315dc7354e5b99ca39441a28e5aa35f137c7168cd70af638c425584a90ae60e0c71751ad93da08544d54e2f868a38ba8d5d1ab123d377e25584a91bbd160634085808eeb1dac3ba86eb0e12099c0a08306a3570cbc4914e6186a239828bec66522f946a63848306a34f0a0c14689d0a34b19cc338823b04720adc058815aa347057c8a14407865e101a8d0d1a1042a087448a51a19236084c4d4519b8bc217f28cbc50b124d45f62db85b5143a45f4519519582c210a4850518f93960a3483689f6a30b0a4418689f6a30726fc10a89a29bbf419c2b947559bbe1d541ce50a18d1642841ce517d88ce19428b9c9c5144216d450f516fa1e20eca8a9c66b0c15451625584a90ae643f60488096a137426c87e514388520f0424c513b8bc2180289ac7410bc2466a895c5e113c143f672184df21f338e466c90f586b638fa874c9270ebf08444da475d895215cc0ed809100d2025a2c0c5e10b0218043b7875c8e871d0c3af8580a1c7340c1ae8eb8a19b433458b820d1511433610d820f14bd426e2558e452136079c8298b691c1d426e2bb8a04a10b052c04b50839caa0d74675505587023bc2829cd7903e63912696c7111a59411e00a81da991b00ac6464ffb89a63fea816c48121c536d620f8db4974f00dc5d347698cf21da2286c1b30a1909ce0278272a02743dc87a500382be43f2632c0b518c9300e26c8c029fff00c48a94fef80660c8a7f5c2ff1ffd33160b18cc49f9313447e4414785f6) (ReplayFast.packedGroup 6 0x9f409f856d12ae29d452689b91191255e34a894104161a0c186829704fa04fc2b68a470bc2142c53188c1071241024a0d06d12921a5409f906d061a09f414b8941095a12ac2b089791f62076411c895712c225ac21481cd044e3ac24abc5b512ae1784341847d13d61dac5044979827e41b4186827d0ada25e44c34a09885217f24bcc5b50d0625e4450842908b2197c7f149418d0611f42b68561126e24b4497894108520e242f085b50bfa1dcc3b58745223e3f8c44b8fb1126127ae771911f12c52786836891c925744444924695827e1a548888a028e9316dc8b94695827e41b4186829704fa45fc2b686650e921a542a785cf0ca2111c4958a069373142c6c7492b8d061234704842909221d043b7891d0a1644ec4e94695a2fe281c4e0813f061a09f4185856d091a38244d58749095241b414b8197096212bc25684ab13723ec406682390d2a24ac4f089eb0a1605f41138e890b0e3a1a34ac683091a38242da8a090ce61994223918123a230e434a83729373303c495850b1371303e34185b5141211644574a0988523de24dcc68313c2363c45c4749891a0c2c186829704fa45fc09f906d0ada26e4504900105ae38247c28f8d181e2ab450989e90e9222da607c683084a12443a0876f1f26303c2db850b122d3e4e30185fd0bc2142c48c4f8d88ae22ba7c2c92113ae287c458850b1d571784745c6832345282624684a9032e12b42ea8e0913fa28247c28a3512522ab44ef85b902fa3a2c7558fb108f13a2e4ef8aad047227a41138e8a9f0b1a0c21284910e821dbc7be89cd122e142c8d04f7d8e821dbc2db85fd0cbe44aa504c45514113de632f8490981f1a0c21285b7092244d44dd465f8e821cfc3b787630bfa197c80f49b988fa15844d789b7134a268c21285b70d060be42f085fd0ee61dac3a286c1207e229c7d89001134e185c4dc4493981e124a3a4c0bd01fa0e24211815f08ae1d227abc06d03b53d3e5a285b7155d3cae75282071db13c5e7638b691b053b8e4c3820b141139b60f88e6c9d8f3b1c8c24a7594ea0e245434ee181160dee06b837a9dbb185407f86390d771aec08e43cd9c8e0f340f18b691d853b6e2dc8aac9cdb3b740f18e6c9d933b6c1058ec89db7296c10b893a9d9f295410b8934989702740478c4a92f30e244bc4ec9841a25ca1bdc32f0bc60dea4bbc977042e082c52f4977927e08344bb4e6b8ada12ac2548e6b1b062da470e8ec783c607c47714eb396d2076c756c06d012d3a7649489f9042226da74ccce503663592740c9b3042227d273fcc8f1d3139ae19a8339001601347148c9c9c9b06cc0d08cfe9c5346e404b4e0993f6280a6efd1bb03891bce30a86f29b8316d42d989c49b7b185c3794da9923a367e10889aa9b1f057c2f0914293f70e244fd4d8d8712247a6c5c1b11ce935de0de81a9036238226b6c1e31a2135666c78d769a470734759447f88fe2d7a537ca6314de293c5238a67090619e42f08b5e9a3f29241138a508e931d242494d139db60d747634ced81d609ea1e6cd9f03de391a09fc3cd19da41b409f8d23130504fe1e6830d052e0c2c8bf906d19da04fc26d84e1095a12ac25489cb1462249c4ee8573136a065c048817d234a142c7568e0904923a22684cbb70ec20d446614ced879a41b41e68ced079a04fc2a18561061a09f46898219041e45fc14b892f127624fc1c68d089a270f34186827d027e150c2b0917f052e347c6898213136e26cc68489a49a27249449489191a1310a42c04ced8616342409f4b5f85f22d7a4cfc99f04162a22656cf2b09292ede6568bb71a2639fa607cf2b181d330e6618cec9a47082c53545818a0e160268fc38d1405344e12582511c5134262ad864f20611bce17c85e30de6440267ccce90492347a1bdc37b06f9338600583389983057c7d94caf8d163f6c1ce4c758d0e12625dbccad1b811d866578dbc8ebf3b2c0f18e5282cf141c0b3475da13e44023a1cf851e2d0f361e686d198ea25d43af453b86ba0d44724451799c239341ae8e6a879b12a409f84e1095615cc26d81cb038a024433986650532025c0ce855b00160054027808718c246e4095865484c310a40ddc3892379059e2148260827f12c40dd816703de078c0f8813f095612a41e681c50a2e2da404f91bb1b6d145e2548d111dce0d446918ed523763b721e6c4ab095215cc25881bb02ce07bc0f181f109be12ac1e68b69013e33046d283831b510f366888d231d9a0d1476e83831da90abe58985811595098634387430931059e5028d59096204fc15291451bbe12ac254857307020e0c258876106f2145c6ac827d070e04fc0cf81bb098e0f345b484dd09be06fc13082af19ea34dc69c81671a090abe01c81750d861b2c3638fc11f861c5436f8fe70a760d04368875d0a523f241578a0700c6344a3aeccf9040e342228bc4b10376131c09f819f1ab209f46ef8387095612a42b983790ec20e0c1c08d6d038a137426f85170eba2edc1304d6d896212ac2548573012206ec09f8d59037e0f3404b4d59861a46b26a8cf7d068a3d7a29dcd0719ee14ec6a44bb7805605d436186c71f821b7c5db8d51069e1b4474b82071d9135467628e930a763d3a5dbc02b02ea1b1c7f386df0d961c541a2835b0da22edc1038ecf1dae3f248bc8a06976f3a74740852900c63632368c9b3237a)))) (q (q (ReplayFast.packedGroup 6 0x13cc28d49598a5e15624abc38702c21a2c143841f080b1264202874092a7035c20344058ede10142d890f28b5f16c42d7494b870e02723f3c7e50fce13121d1c3a3128b104420680e90671250618f831b081916b60b7831f0b5a1312498c7fb0ffa13123f7c7f30fea13123f6c7ed0fde1312464c12b010d22f633580e10c161684208489b850e44ea202c5e301ae199433587310dde101244cc0df053a03da3dec24b1c4d1b9632e8a2d083a289a32ec4290842288a301ce5f068a394a2ffc507232d129e6c58e98880b10148648397044a16ba198c3a32029088e301865d0bfd04fe32685d4808f04fc0238387094e226c0238387027e129c4644059842226ba023c059008e04fc25582230b0614542c390e5113a22f2111c33100b2011c09f8223041a226437287bd0b260e4c542813f00b2164c25584a90cd6377c78b90af084229ea111c059027e15b425488c90dca1ef42c983931366283c516808b141e15843358ddf039642bc14c8a230446276a464c13f00b2011c45ed1110d2b3a0449241278cd60cd419c901520b6005c64e83e3024e0342198c059008e04fc25583310b06161c8728695113b39b470a4331827e016402383310dca164c1c98af486630cc444dc13f00b2011c44cd1111d911a5688889f4844710841bd4059808e2264111889900b204fc34a820d113614543de8a6c9137226434a820d008e3b3a34ac059008e04fc34a85150f7a2be244cc3311b3e016409f891d0a2a281c3dec2a503951ba63358bd280b304fc2b680590f7a27ec106822880b31ba402c87bd041a465413e82871f5228da3dec059008e2a5a3dcc21113451ba602c8683008e04fc2b685610cd626fc0b089a3138610a424c873d0e3e41fc196832f215e271a30dc32d215e46aa02cc047027e15b402c861b0cb6085c10586998712295a32dc9ab071208444f7461b808e016430d8223842e082c52a4059808e04fc2b682230cb6083402c838705ee129e28a86e50b250bde1c4896e80b310a409f865b05ee153c111820d0ada011c34c85150dd2016434186650ac219ac5768ac90eda194422384910e821cf4398871f20ea41fc2538af08edb178434185b10bfa2d740e24699841a25b217bc4290446196c106813f008e1a6428a82f70dd309f40e542f78cca2bec34185b50566111c22a845908962bcc46e8aef1bf6110417b8af08dcb145436ec58501aa312a34cc2230cb6083434ac04712d9196e09f856d091a382430dc3310c330a348ca44a781c2472a198c04713d90bde1cb8db4856716d43418f788447011c09f856d044608a421491bd14a9016614c805884530e24531422384fa0a3449985150395035614c81ca808f04fc34a804701aa088c1058a3c844741b44bc40d5808e0bdc09f869501aa082c11140d9844e178412a80d90dc605144b04223a22229a206cc2550dc61b9437b876d0562196c2fd40d5861a12b414b830b05ae08e425581d90a9e41b406a80d90446258a06cc29720da250206ad06d1269011e18684ad052e0c2c17b82d7047204fc25581d90a9e1a548bf906d008e255c556893f12be088c4b4404788fa0c2c17b82d720021a541868297027e41b42b685610d06035417d820b008e252c4a18899128a022c0af80fd039a10a41c484990e7a1b6c37b86990412097c15640478d2a03541058683061a12b414b830b05ee0b5c11c813f09560764800854f20da15b426385610852011c1118965027e41b418682970d2a0bdc2a7830b05ae03541c48561098e15b48008683041610a402385e104fa22740af91430a0a39aa023c2fb08fa226c4a989590f7a1ee40af81cd01fa022c1c484990e7a1b6c37b871f0d32082415982ad20fe011c30d861904520cc419780d9094d088e0e682271a4607c470640d58d060c2c17b82d720020c3414b827d027e15b406a8223147e28dc45d85e102be142c1c49142844704fc2b6830d04fa0a5c17b900106160b5c06a86830a9e10a42858a470bc244ec3b9876b0e8a1bac1119143092a0e1c223859309ba30aa111c14102be3bec11388bc81ab1a0c83683030aea24dc498892d125e225c11385e102be088c36e86cf08520e248a184990e821bbc88b826501aa32c217bc695027e41b48bf88c905ee1ba4105911113351ba68888a8485ef232434a813f12d6082c17b911114810bde09f88c90d2a25ac10582f722222a1a17bc13f0ada0c3414b88c912d61a54105817104fa15844dc8fb1222216d433c8d1f14a229c4524825505ee185c24185e10dd126e6255813f0ada23244b58695041605c418582ef0a1644442da867906160c3414b827d0cca15845388a4909060be42f085fb0ed61db436086e50c2a095454082251c623acc1684979a222253a4b5c13f119241b4888898092b71e043c1876f0e4a17f42fd834d20fd2506888895a91931a548bf88c91282255e1058a6c928341b48bf8985119311f434a830d052e09f409f856d0ac21a0c4a0820b119228fc51b8a450852142c1c485e12276450c3b5815f223e22ec7d88a3891931a544a0820b0d061234186829704fa04fc2b688c91f62255c53a8a4d14a610a428585e12276089c8a1876b028225863758efa92af23247d889410d2a05c41058683061a0a5c13e85b50852142c301876d0dca09545238227149d232634a894104161a0c246830d052e) (q (ReplayFast.packedGroup 6 0x1a2c20342798ad619ac06f8df104f2168c83085870c19197e023810509e615ac14e819722fe15a42d7856d0ac2196c211873d0ed208263a482090cbe08440b0868b0bc626b424c90b712a51da645e85870e811cf6082917f09e6108c2b6865b04fa246c0b0873c8b73268c10889be874715ac2b685610cd61ebc3d889190b720e8c49147419cd20684752473da142246a32ec64b0bb116be2d787e689e70414335917f149e1b42253c389065e101e3fc8498846713cc28f41059472011c2b0866b020a129c4db8a310ff61ff42b6904314260cc451384071d3a08cc4ef9111145a107436d4233a08619ac06f829901aa41c407785870466033c884809c880f129c082866b008e1fec51c8a310ffa410c1988a270ada284c2b589b70ac20c34836827d052e24a44ef819702fa178c06b91010de21ccc3928521066a0cbc203907f06be3a82253ca39094e444450244a7894e0414023866b0e8215a42b587690cba1fbc1db873d0a0a161c04e8151011e023444a80f10fe61fd487048958fde19ac2b4856b0cba15b42b086830412058444a85df114e38248a148a7851a0a1c4dd489582c21a0c50689d90712178414391428e7b15ac2b683350ac2035439e89b313b6283c511808b0fba0e1c1bd473d8ad615b419a85610d06225410481610fba0e1c24c873d0e3e46f414389d5134a022c774420993de0e2410448958ada27cc50689d907120a1c8de47f9a1aa41fa3f7c56b0ada19ac19880e11282104c82187ed80320ce23edc16b03891da63a0856b0ad2129c08280470cd61a5432e87690ad615a408280470cd60cc44a085af0fca410a32dc65b1b191da62538749008e15b42b583350a421f742b687690fb60a3414889168fbb027c7db83488fb70e1c8de476993de246c197850b1cbe06c46a7474993e6248c10889b08e83129c0828a39008e19ac4da8a2b0da227dc4af842901aa27743a08a2501c2437c3c68a29116a272c2268bd28e8310a43fc87f70ac21b6c50885710ade0244262895701391b6e045838906f50ede06f83b6894f0414186827d052e129c24d9031093e111c22e9111070e28e40238561136a27744e58a33137228a41c785e122fa19e430a8a1112b618e2253c105008e19ac25385690ad61b6c32ec4290cba0cc43f746db894e15ac2b6856920da011c1868297020a15843358521092a24643d787b10b72131419889228b73249448a891f1b1a3b82253ca39145610a451c906d124e011c4b48495894e06f474c4105820a444461c4263815a449a093cce1024d08c60ae8306841326a44f789f31dc22742082cc390412098c5168a1f0846011c2b4856b12623a7411888b713f21ff43fd8aad020a469c60785b9212a46f2118c66b155a27e4345816108ae40fc39f87551e4e09f48d38a0920e208c44f44263841230e413184270929197e4d28211123116de0b581c08b5f16bc2628f7f0fb516be3ee82110f61125650184951381041633986710cd6037c14c827701e6063411980cb020a259224ac209092a0a344f64495892a30e410482630b6e1a0c4f681610b5e2a0424c87410ede17f42f089d28b7315b40dd8a148b5f30e42b680470cd6037c14c8277039614942c38e091e5112561048da913d9098e50d84290ada27144f88a0b051a06ec4f84209987215ac2b4906d061a0a5c0cb8209145a287c21189b712520c3414b89df02fa2ab450f830b04c622dc8008fb1146a17540ec85b914a5098e556829713be287c13e815f08ae02f413182d713d2089c50486b70dce094c1d3c1b119f5098e5568a1f146a17542dc8ea884130c3414b8c3920da15b42b083a7041240047d88263084a26cc507892513b6272451789e505f6120c2f0817d0cf21252131c20918720c342b48fb103b240042ea874920da15ac14b819714a5082661c83a720da0c342b58297032e0c2c2b68561084e0a5c13e82091166229c44a88ab11521a0c0be85e10b6e17f43b586eb222e099c456814105ae1da445c4209852e09f42d789c91346270c48b89bb08fa1a0c81f815f05f6022c0be85e10e821cf43b486ef0db61b044e6826304120aac4de45af852e09f42db80bd0b5e0b5c32f89b3124a276c4f2817d04ae463c88b465f8b6e1a0c81f90490e8203f43b7919b139d16be2db827d0baa16bc4d9892513b605f475445af8d0640fc22b8f7c874f0c3414b906d0ac2286c4d7892113ae271423e868305f605f42f083a720023ec451089e3092b185c8e643a7935e0c3414b89d720da24840be856d1416022c023856b0ad21fb413e830b116210a40af89d70bc226bc17d868308fa271433285610cd6197c51082d713c603f45af8227222e0ab48168a190dd6125450b876b088e0e9c2fe90d70b5d30e651c8a04981f11543aa4bd3851a1d525aec4b5097615ca02cc05912410e8e1d19042950315b4704405980b227c2531c1510139294e7728e791d5206848d849cd85ae273251bc679146d293e15288990c2203dc2798a4d81ba06740e04a3f81ba03da51cca3923590ab611387410e7a1bbc37b9117040e0ab251cd06d23a528de0af865e941303f480249fb8ce619c404b8081025201f47e249eb8b8e19423a4cdc10e9227324dcc52f0aad25e629c8b688cbf11642da865f092925ae88f86170ef618e24b4c4f30a392596884815a92c3441c07e90c692bf) (ReplayFast.packedGroup 6 0x213441088471006108436d493f89fa0712456c27d115924c627d8735066915ee27d8735009a15ea488c4db12bd1d76463821512211a1e58b8b131612239c566868702be1d72485c93112150abe5888507055d249e33986650ce23c4c4af890f895615ca08dcaa3153e233433c84070235232e33f8b6e8de72c5c58c8b1311ce1a1c86c811a860b17f434286f3050e0a341828a8f152609e446546f3a37a24bc37945fd921e24fc2da85fd0506249c565493f962a23a45b58b0e9263085446145fd92621a148de86f304621c143b785fd21e6178456c493195ee141c11187730ed61d143758931112a31d40af910111a924c658391011595243e54f8a9d16d6233236ec6730cca19c43358fdf0db922d645a91089213173c61546f39206242446c890f09021bca497c15d046242cc08c492785062486567823511a922f62b0889511920bdc45e8a8c919322fc46f86db11a922f617b8a37159d22e60ae90b504611da63b48b129153296c5838afd011622a245ac4c1047522b68de88ad116922ae33986650ce222aa3a4c6730cca19c43a448b785a20baa45acb6d237a2c5a459cf6f1f420d0c7c548b196da2c4c456c215150922ae0e581c505321d22454cafd06f62b2a453cb61042a2c1a44acb0b11c228dc54d47dd96962d8c1bd8ada8ed3297c5848aff0db62b32032c06700ca056a34ccfcd20260d946c144998ce619c41048f571fe1039605a82b7046d0136026833881ab03540728059060625dc24c8ec90d32027404786d10ad615b402385211ba21f7234cc3030da2161421486988c37019c46440e581ca126606a8059008e126488889690ed202741c7812712b2186c25984fb1d6604aa3b4c095093d126602c8047013e025c1c9808d09310e366b68cea81cb039402380d50aea25a402c8219041e15848e086d1127e24ec1c6830d052e10a413e892f0b02079c0f890f712f2386a34cc0591e2e14e4763449992b23564202c53903b50ab60d48e0b03ce37f2072c0e501aa01644cf805901aa1a64368830b061a0a5c02389690d0610a420284b309f615c4759812b0aae400416b8495127a262c452895112ba259c0af80fd055a1262202c0d50da20c2c02389690c36101418d87350ae60ce425f852f0016005404789fb0a7201640438d588e6b02441c1809c8d3326641058a82880b016402384051d661a6230dc059008e186c2b780911d6602741c186998ab204aa30dc573066a101629c852f025738740f181f11dce3b541a88d1081cb011c06a856b0a42016409580e512ed08a64cd841d132d04ae11480e582560c2c023866b215e15ac2b6831b0672002c00a8019011e38a4072412b8ada15ac19a85691d6604aa17bc68302be1012095c059008e1f742c28d591f6e04aa114c5690ada016476484290452186c2b482f700b10f36038815a85ef161478b42299d920bdc1058698825738740f181f1239d0356023812b079a257c0e5827d00b208a4106821b01aa15845448a4b0ed21a142f08387071e29cc0938a7d08420dec4a9814323521cd2093c66b215e049c81847fd9612109c581412789f6049a3b4c6730cca19c404e81c5011e1d26815819c8dfb42bc214841d16c90f3602c8229043604ac8368e2f076e016410d820d02562a245258287085246f40dd838720ce29ca11ac15f239108a6114812b20da01648d98a5c845341b40958059041e2bda095d111076e08d411485870b0a15a4759856b00b219cc3328671038a356437e819d012a03740ad81290256195a114c56920da016433986650ce219ac6258fdf0ed20f34534856d04510f362b68059041a1a5211ac23504e7072c2c387f2846b15a4759906d00b2011c3328671053215741e6823504e61d223fcca7114920dec53d4749813a027c0a5808f011a0b3c16882f11a4e08ec04084c1004d0f362b480470aba0a64759856b20da0164339867105d23eb480d87f90ad215b475980470aba41b417480591f5a406c77882990e9219942b0809d0ed2052c53a8a3d14da16d41e685d30b42111453746998d32296a3a4c5690ada41b402c86730cca19c4335820d0e92072c7ef85870d2a1da23a4c0470532016410685691d6615b483686650ce21ff411a855d0d2a2274139c5870e92041c1688d59012a071413990ea8ffb011c14c8059041a15a4759856b0ada41b4339867105d2157434a8fad113a406c3fcc587038a1bf40ce808100fa037464b87f920211fee0f88ec08ff319cc338809502b61fd609280868fe702743f3c15101ed1ec611e827a8ed3439444e474980b219cc3328671038a40ac37e474187ea0ff42d085d28e7b0c7c18c83f28dfb35640e290ed033916b62d683f8846b0094011823520851ba62b4855c8d2b2bd41c48aec8cbf0d7465e465b804a02bc6f6461b9cd207bc0f18dad16d23b622d7cebb1c7903962b686730ce219ac821855f01ca2592279c459213213cc37e81f30d723302279d0991f5e4452203c44b15510e8e830827a84f311646569002841314e40ec410588c2044a02cc10509e6016428c86e880b313cc2b5856d0ad20414023866b22fe16bc88886950cb6082402c83310b8a1d24307860b083a0a742c383a3032e1d02104c10522fe13cc2b680470ad215ac2d791110d2a196c2b084230cbe09e42038f250411101e2b0866b1236245448f861b02c2))) (q (q (ReplayFast.packedGroup 6 0x1b7634186dc9223160c488495f8ace41fa1f5c4d31ffd0e661f58398866317b4198495d8a0646d229bc53720a9256e16e902892b3136c8bb4383870637424abc21d042a24d2324c6491675254e3b883d507a60ee46fa494589b6156221cc21114d501ce039843902252506108821d14f124fe2c3809e9277161404f4937960e108458948ff91fe109c486493189fa065a461c8c30422087454148bd917a25ca493d05d01ed248627d91be921f05840af889e92170d741a28f8e835735dc72681aa921324e44b8821513212006109821d1001241e0168710920b0a4414489d0899713442658e7c899b133426984d91ee10e7e27e8198800300041cf400f801e2eca46cc20d126d23261e287108927057c24948c39622084c52d48bd9332085449d48b594c6430404e8c61009922c60218c8c845308a42108429132921e643c8d051a1e0d5468548799a260d8c43c48ad9afe07c46d781ef1afd22ae6ac80588dfb057c37e48a9889a2c923fec15d0ff90eb687883ac803f004400f8086914f19ac27d8945024d225665f8da3068a369a43cc3571d951aee57281cd14d118ee35d863a909b437c23a484b8dce095a1b4c6730ce214e40ef836900da056a423cefb028b0514158484588c2194239ac4610e6916ee2dd8e368e9b05b40ff46f9844e1d3437c9106831701240c546dd8d0a1b721bec38106f909be0e5826f0389207e33986710ada41640ce480385d608023fec5e1050e15ea3fcc3891d551f762da896a86670ccc02a476d868a3e223aec15d0af51d1605783f28e6b19944f546fd81fa124a379c3430ec11b7633c8b148d2b13842aa436980e20da2343c22715a515ce25c84bf0ae5180634283068bfb113457945ad890236f22c0c5a3047515ee34286008ae3023c02a456d809e1d222b0c9e71acd123e6fb8e7487030e041ac83651a510e0679d835b1a610df67a28f3906ba34ba1b4c53903bd0abe19f8d511ab509ce6ad8f5f06ba3e520b3d0310729049e27d833481cf023c0738054824712a4487411b8b4616b2082c16d0405022604486dd020a0e1c04e808f0122046a082c0d501121b742978543076e41b433986710ac219ac0828077010a049c2b880910e6a0274857838f22960da413981cb038a02ec7e5827d02f603ec0b388ad237a048a0b3c687055e2bdc0b3858111a9059e0af8166824f15cc493893e820b022436e8097228a023c4af88aa811304141c3809d01220224047811a82471a14497890a820b02243358105215e1cd4093857a820b0224836866b1262048c048809d071e04141b4c36911621bf420e8a7f042a2c221b4c4290842229c53d4305860a1ff4445430588521db2082c123012202741c7838112620354082807f0106021404483b70ce619c413980a9060a257c1d484b11f72009c07b81bf00a90c1605d807720da19cc33286710ac23d543a18fb707ce0fb40e281cb121210f40bd8fcb01f60da418288ac86d317f4379427380fe020c078827312be0ea42588fb884e703c406e88aa824724c406a81050106021403b808920da19cc33889270246037404780f101ee02740ad80bb04fa0e5407d8f552062126c1f6874304e60da43ae892f0cfe1a245b843698e861a142108369042a29921b4c92f120909ce578842115f1048e044811b924e22aa082c0970112024406a808f115619cc33286711e2615cc29c8202811341b406a856d0ad64444139827d01120e1c04e809f0b260544047808d009a01dc042811b1f7e03c434a80bb020a0cfc3b48b40820b0584345833f091e10a447b82312166048a044c27304fa44442b683b701aa1584082884d010601fc08d893106d202245b18adb150a222c5a58889103e022c19780f10fba0df420c872116b21bbc06490e1220244240bd80548113046c03f808500ee09cc13e91110ce619c43428089103e03c405d8769011e056c07d84210e891da6210876d10ea109c8708b4e8113046c042807704e609f4888856d076e19cc3388561103e03c405d8089011e056c07d8745125e23ec4618ee111b11d16497890281130edc2b691110236207c07885690e92200c03f80830cca1584044814b012a1fe4795816d03ee077c17b82cc86d3213408d808500ee0414139827d22220edc33986710d161da48de87fd103e03c405d873106d2023c0ad80fb125e107448343698ada01fc04283688e63107443c43698d160584870839d0e0a1c1c398874506d240d456b8b4720ea2d4240fc15101ba200e423809c8ffb107443d476d884221da3b4c27d23290bde05688b4820b44442b683b720da158408d810516262c2420e8768820b046c888856d076e41b42b081050ff9046e2b5856d0cd642bc026809d0b0e377a082c84d00fe020c888856d076e41b42b088030852207c7dc80f101ee02ec13e856120da15b440189310d0615a4778807f010a01dc33986650ce2207c17b8017011e01546f9815b037e03ec08290430eda139c1f383ed121210f444a811b119228dc0af8b01094e29823b6c76d0b9e2482082c56d0cca22f42e3903718560b6c08242f784fa15a42b5856d20da0bdc28a88aa903f212c40f88450db62002426c097013e023c423c5871155208620e8b0885ef158417b87fd9152108458342f78ac2200c26290e10ffa423417b47fd883e1ff217bc56115922bc417b88c89007) (ReplayFast.packedGroup 6 0x18cc50a817480672f140198001186e134405f811518b607b411f82ff05fa0bac31984a301461d4a05fc1ed047e2fac34f80a39f8201ee10384328003000462d40098c120702000c2ff062632240028ca909a20c4411f816506021d945e2803300ba00045f080a3001207443268ca1022e0f6446088d71fde05fc3c84009800a32a417f8313191208fc0b28765178a00045f0852909a200243718c990066054c0ab814d05fa045409c864d07c206044ea807b03c20ba203dc24301460174019807b0d4a3f5c05f41818c9a0bfc17e89d919460ba42ea81e10bf2301c0d3850d02e9002617f831300022f840518765178a0014654823f09e231f40c0864d03a204540048185030608aa004c2ff0626322402e80330a521344188823f02ca002434687170e3a1a7c1918ba706d6459c03d83b5193210ac1bc81e107620762115c301148d074617f82fd05d506065f08bc5047e053418081391942045c460818111ad00066448005195219a40a686bd088632847dd8c99085a0efc000400585fe1c2c1e28c99185e311c4218c070072316c0028c3706261d946448bc500ba3f840fa8c22800b301c01c870b076a0f745f083d719420f1464c80af185e311c421859909a20c4411f81650a5607ac0bc86c31f821b8435f88bb0456001410381d0917708fc0c08433224e2f12421c249180d1c2e45d8c3712ae2f1438587170d9a210c5f08cc5180d210e3668c0705fe0c047f082491085255e3b28c5a9177301c17f830103d6300c423c25104922f84421d0d1188d1e2625a84ad0a411d3e24490a6887f12b42aa43678e4a0d9a1bac3fd06ea0fe21d2c10d074a10fa371c311174e166c3c446b1847e06a45bd45cd8aae1e1a2decbd1165e305a2bcc64512d5147649890230b210f360eb806d079913be4f385a91e9d13b64218841004d10e628c8592879312fc258855c85e70bcc4b68a5504262bda179c9570872260a155c4b90962146a12fc16d1ab21fa20e7c0610209061e4f88eff048e3792080c1011ea5034e25c84b10a39018625f84b10aa9017e25984ab0a35016e821858c805308fc5c781a9008616f40528c3f177a00a463b83c9186214ac2e6805b03c22dcc17f82f305fa2fec894820109a6000c015812f01a605d406082eb00c2017c36184ef09da18cc7e086cf0a8a073c0c385790556097c113874f117628ec0ae86b08b7b01dc60d43c9879208fc0d48b8e87930f245de82ff062631a402d81e1005231dc5fd83eb006230521e4c76518a502e6015805680b7016c6108c1a80b700a463b82ff060230c42e681e7134e269402d89a321a2089c61f405b98a60c044d282ff134e2f6402d8c3f044e268a02dc66905fe0c0417e80b9227a31b463c82e905ce0f24328846d135d00a611f8c530d5a30c42e68b8f008606a42de81e103fa2ef4014805b17f516f662986ad186216f40f18bfa8b7b314c35685cd0b7a31e45fd912905fe0c044d190d119051ab60fc8c1e81a730c411f85cd0342034a2e6c23f040e30c2162c0df06020b12285c0df060217d4162c67704f60b1463244a58ace3b82251c52b0a910f3e4768b2d08b22c9a0c4c485091606241e784a3000e0d8c5d143cf872a325212ac489091628aa0c4c3cf04aa31c401e818909470f3c12a8fbf18e1095612a8ba2879f1c4c5e442b1840e016a12ac48909160d741a2800714563202116c03b229d062633889e30b1904067c483c51f01016e02d80d381a6128c250818903a1034e0ba80c10d8612947e081d081833f540ba40358506089c2f086170cf216d42e686e30ed61dec12b82551c6e17ec31c8637079e132406986fb220e0ac4116810103d6142c01a81750d961ab406040d38b6a185c11382830b9a1b8c12b80bb0dde3bec06980f08b9b1bac37b88468b8b17342e284c4946b021409e4a33a0861642515c4f706690dce25d85d880df01bc1b94a2985460c22192c4e5064928968498306944342cc1834a1982961112313c11120f90cae313862b098900fe01f832a8bdb13d42f684c4942b14ac8124a138bd24052508c4d915d128360b08cae94170c042f586768a07014c2814a098a26143c2624047808e3ed24fdcfa7033927c64f8825104923722301cec51d960d44682453b93f614ec30145038a060ce24fdcce919b60d0c66e49f78be2104a0eec2bd03b927c66dd824b1c4127ae25984ab0a4127a626b8c288b67346c68c83411a2d16a62d98eda8b4b16a42d28676882b17b433b85a90829279e5968aa50b6a2caa4f1c4e31f79167e27c819a8b3b167c2ce867693bb06fc82249d98c1204fa4ebc62505a127566288c4f02b5274e26d851a939f154c2c945e78bce179426249cd8aa644624e1c29d0eed26f61c3859093730e4483349b78b86182a0d3c23f180e069c65149b58bd2104a1d8c4b309760ec400b8338824f0cd409384ff89fe19da4d8cf130a3526b680881388edb3db43b68d68933f0ff45e083f4932f2dfc5f5474b8c2e1d2c4af43ab8b420eaa4c8c6170e951fb625c87ec8aaf12a4259855684cb00fc19341458e0a1c0437786f7028a09924c5c6650b1925ae332889f0b1903ae0758f331fb225748e249698cc6182a4b2c5130a1e187a44fc5110a2a187a017c02f000d225e44b88a5042a227a471cf9f06a23e22461c8e3162a114c58648bd918622f2265c4d90995)) (q (ReplayFast.packedGroup 6 0x5d2010c31906361d0c18c80491ca2030428c84c1004a008478e82a10c120a6c2188f6d0476135c77e82491036086c10a80a680430c640248e510042004c79c80791b42421c0978ffd00920c6479c80791b4234fc01580c1033e0c6c7a98045025e45fc02b81b70d8a05d426984d71ed63db40fe85c080f30c640248d3f005603040cf831b1ea6011418e8f5b03de017403c86a1036e015a060c319009234fc3e381b11ca1029e0cf831b06321d0c0248d3f1ea601140df8e5b1d2e00ac27880c080c719f413c404980920c6c18c8743055e12bc25e8e5b0b92029c1d38063068a33ec0c586cf0d8628440f081f10ac216242ac4063814e0e9c18c831b1cb613642e4831d1eee040403181c11e46058c3db4101814e0c6c74f831d1eee0c6472d84d90b921d0c15784af096e146c8a585750ac207c42948b751421018e18c831b1cb6029c63f831f1f020e9c2e48743055e130401284af096e18247c4859700c609247808f41047608f414d82b90a3e161c50540a78b920c6418d8e5b0e860abc25784b7063a0c7c05381bf13ba147c30485750b1215840f88169068a3ddc080871082d30c7418f8d5f1aaa23246b440a786320c6c72d84d90b9201243a182af063a05a41a281b11eee3c8c0b1869f02ee0ea436487ff0dea029a0b1c24d049e09046f48f891e023d041f282b50552058c768416986320c6c72d84d90b920c746aa8d25035e2044126824f0482332c6b485b31a5e0f9415a82a91a1a058e0f18bbf02e9029e3db85f90a320a4c10a881a8093006c25b825b033a0c6c18c84c104b6009411d8e5b014e16cc18e8d5509b217243a182af095e12dc12e80490492058c6b440a7863e0c6c1a28f810982096c012823b1e02166c18e8f77005a0c643a182af095e12dc0d880a704ba018c1248f8902c7182428d85d7229615d41da856103e21c42031c4d906360c747bb83190e860abc18f869f02ee0ea436485f90c121d6c03140a784b6006c25b819c80c704042df8f8880930c7c6af80a70b360c746aa831b1a9a058c25e830f074e33ec0bb80490d861a34370806300ba05a46868cbd055244e212ec31b0d4a0d147808f2304ba3a7a352c319063616cc692825d19f51a7e2ba85891f0e07c42948ffa8b9300b401c8ce4874f46bc0d083a68aef13640ba44ed8aca201a0c5c4f103150f1e6fc83c71f2d10c6012801b0042004c2764403880610c20bcc5770b921eb20b2c17902c9190e69a8d1504923362248c31d063e03fc07e87f10c4e1f8a1e0c3c1092117d617183088b93223c22688848b870c7418f91708aef15dc2298459110115de3d3844b0f45116e2bb845b08b221c22bbc79d08aa1e9a2a4c5cb0e79151e18d831f181914c618f8423084e10644458a1310ed016e25484b50a1e016a297d08b04ca04e2295c29d01e91436268899b084e263a268c4290846264a266c6430ced132e42684788993163c2c884f72095128e1c8859288871914062443381220e4404d442b935624741098a0487d711640af878a87c314f415e81de87bb085c3dc418593e206121ebc3d7128d0f663e987b3042a1f0a1ebc951042a24b21e2c52f0a6219da1d8c4a922910e066fc8dbf0492373a1bcc4ab228d0dce0ee867682130424318436b8e3e257a189c4cd099639542648e528623170c2e484c48563250452c821316090a260fc90e680df0244037424381aa1642115c553040108861448a8c83a3037c84141a780b216320c3c5f519d906160c38e568307089c86990fb2191060614c913682ff12d4256851a82f309241288dc682cb37641238ef8817f17ac4e1407b89560dca002c3810e85000611f8c5b000a329c0bc8c0709a601ec5e28765186e07ac0008ca3034e081c2bb80030a8d000603d8bc500023efc014407b800a329c60381f5006202fc11f82ff03420fac36186cb1f821a9c03d8c37062645946444005980e316c11f82ff05fa059432582e903fa06845e28031000a010c5ce41659952059451e8c5b0d5a29da05fcc5b047e0bfc17e811505d602fc65386ad0c9630dc6038ca902ca081c51e40bf85fa316c17f811505ce07841758633047e05e460384d3017e2f143b28c37040e06840018548817f301c2698669017e0bf417f8c5b022a0bac2a1865102f2328417381e10c66054c0ab814d0602045c819854917c21d6486886cd188e0fac1208bed13a905e617f852b0a5230dc1898c88817f045405f8c1a82cb0bfc1808846817f0bf417f8c5b05d61934654864f194e133c17381e10c660004014823f0eca30dc603852b0342081c00185450aee3efc651400583c208fc35682b1186d00060008ca718b600145e280a5806644a2002c001194e316c3568c37000a192c6038039047e0bfc17e81e905d604544cb8a108147081c11040059952301c0008ca7225200145e28c5b00670bfc17e81fd183900160008ca705fe0bf400283d7194200cc62d4005800a311c1248c5b0002329c3568c3703d2300a019c133224900166178c99227a32a419080a505fe0c048688239046e2f8425d801d03be1cec61b400185fe0c040028ca9000230646234001980e00cc8948001025e316a000c001186e07ac2688039014605e43638fe7094618cc0e88c5a814700cc8948001186e07ac01c8005195213440a982ff02ae053417e824118b6275409782eb17da) (ReplayFast.packedGroup 6 0x5bc0b6862f05a105de15185f4826306143798bb6814f0a84053411d99ee33fc1a18cf481a3159c36d40c19cfe323c1a88e9280f307dc0ee40498a321832022c35d1da5009631282db206d00862b384a680370e4c2c740138042151c00d8319063e030402281c720621e9c00983f307ea062c2d880bb111e00940bc888100921ae43c181d300f1012608e8078804b011400d81c72062012444380130316223c06087a710320c7c18c83f501760fcc2d884c1004a0c74313843d107a08f46f8882d044e441c37d86e704ae09f414090190a321f42024c0450036071c81880130316223c40c817701821e9c09884810982009418e831f009219ec0688627087a20f411e86131be220b42f186f881a3011400d81c72062004c0c5888f0cf6012406087a7063e0c641f985b102ee04c42408179110203fc30a90170f061dec37f84030d81004e00980c1004a011400d903110e20344120888e81a3011400d903110e203043d380250026170c440845101a1090622d80d083d30a74077418b80361522098c0c100360c6418e831f0f3e04c443583f307ea16c405d8815031621dc0af81c70b9621f422c867d1dba21cc313883907ca25846f88227104d071e182818b803640c2098c01b084640c443b40d181a2006c18c831f079637841de8f648183030400d903103d2106400d9031049a030600d8319063e0302053c519038d006e2a3885b083a2184888801b098212bc18c831f0316218c120813108d211ac05388588483151c42d801b00ee111c3cc841922fe226442c843110461174344885d102203fc13f88b88317062c43241b7854a03e20bbc2fb101101262b28808803701240bb801b083206dc2338858836f0894210848104821174432885d10ce37c424f861510460e1c17c85e32222444c431885709da19ec19786610e46257c40340a78bb2254a00dc54710b6029c0db824f00361e6423688668037029c00d81b7049e1e642238463019a218442e9039026e19f430a85b1020e18e441b90cf0ef5093e430841710b1093620e8870836f06dc120c41910b106de2348798814f029c0c5c42102ef151c42d40a78a8e216c0248547003605dc0c5846708ba2194433885d014e16c41f78811145210c4295882304fe0932053c45d08ce0c6418f83f90176029c42e80ff10ce1854223815d0cfe18ec0f98543040a1faa0c5c115031621640128013063e0ed40db83b901a237520f4c53110d506de18c831f077a0f4c79b418b86320c6c18f8f3708023cd20bbc31b063e365c2008d988093151c4308045883a216a00dc54702ee216400d842110b5006e4088447063a0c7c022827d009202ec09981e90862006c14e87ab03161c1c35c904f023a20fc313888283170e74751888b0936224a00dc13303d210c405d827d088e130400d84b70bb60904152819b03161f343cf81b70d6e1b9c12d8252836f0c7418f904f023a20e431388728317006c25b819b036e062c864825b0f7d062e00d84b7033610c422386f10dd61ae4380839d049e062c08e879304b706c40d08cee849f111c24d84610f4e220408ec15d01fe0472120c87b0f5620bc0db815d21921bc437586b90e02048408e904f0e8e07bc248883f05b6224a0f4c4c1003612dc14f829705461f5c0cd85db105e21ec40581b702fa06c46774049808a09f426084af207219342e980491be207a4151818b8862062c4398885105243243758701073a3a8c44084690f4507a602290390b62193426084af0ba601246f8827d054610c4120824d10fa07a4864424d888e42440e987810f0a1bbc38490c91d4621dc234879e8483111c418909103a620b43c284690e123a8c3cb41e9888e1bb43b1886703a7185433f863883170c7418f862708c60baa024d039098212bc32685d3004a0122022c81102ee1304012818b0476011443d85eb0a560fbc30740458982009411e82b505520c6c0f480450482093c12d825d04f2074c6c8824d1ae509e618d831d1bce093478f425d9d6a09346e1425b86320c6c78c824d1bb5093e18c831b1cb5090618c831f0802090412783411c9d093e18c831d063e09346ba8ddd1bde074c6e241e98982009411e82b505520c6418e831f049e07a42008f911b6239c476f81d31ecd07a618c831b063a3dec6d58f591cc63b5c0e9c05d006213640f4852d03a60c8a127c31906360c7412d825d09ae093c78f8d911d6a3c6402e8fef03d214b40e9c1d30e19097618c831b063a392472c8e131afa13547f7870d1f8207947fb425b895e12f418c831d063e1004120824f1c9e39946c08e1709aa1b547f78e6f0e1a193c7e0917b1fed090618c831f06823c6a0c5c81106360c7c12d818b036e0fbc12e824f0481097618d831f1e121004783425b902221ec6f8882706320c6c8bf843104fe3bac1a08eec83170c6c18f818b036e0934120ceed08023bba0dbc31b063e38942008e2283170c6c18f8dcd0802372a0bbc3b5004a0c64009831f02ee3d8c4a94177876a130425786a282d3053c33b404587de01120b1c4d5099e3daa080c4d92235030606683f4814f28a42184079a2fe10c2024c29d0475011601280131ec500860108049063212dc18d82af0e86452c7b5804503e23942022c319063a01247ad802106361d0c25b82af22963dac29484af0a3615d4060819f1a7e394401584d316ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2b820a1c3b520da05340a78299037e09f40f085190a22145405585050aea0b2412c85b10b3a0fa457c81430bba177c2f084ff202a2092111c36b0d65050e13e8429236e088c2af814302be3cb43b98577117e159c1b342c996022b3c47487f9163109660128163845e044a001d00b037e00ec03380ab21823efc2c38589072626e428c85110a2a0524282857502c6096401d814b029a053c092829904fa0e1c0cf814901f601dc7aa80030662116c3f690af081e198c1f183e907421944164881d1122186444642c98cfe0b2450688b90f49096619a84030ae2009a001c03b029a04940a7814b1eaa0ed4181827d0a8e07840558067029202ec29384bb097e176c013804100aa0cd4001825903ee15e40ea81690226102421e83ef086a125c71c8e3b1c8a241c66c4497892e34a47ba88b0892f00e41ad8d2d1a6510d6679835b1d1d096625f82010a8211ac06cc2bf05d5000e1ff83b50606078424b806b1f8e05a40888435074208042ee82eb07e618cc2d8800301b2096474d8e951d0a134c2a283170e5e1d5a12cc40109b20d6c3638c2d1a010366668835b1c05000e0f0800301b21a2c1ce87050dce1dbc12c85fb155903662508e11040e29045288a8501b22922250c35b0b32334a001c003080213641ad86c30d8e1ca47f385451ac20c5c6904003894222c46828d45040e000c2a244a18942134c3698ecc82c70c0c01d814b029a053c09281bf04fa151c0f08fbf070e067c2b08f55076a058c10091bd0aee125c2968ef08aef15dc2cd8f6b1a7e134c458459b89b200e44588d550e22359a2bbc5771ca114b6293854100d6044417586330a5a38642ccc20714d114b629684d909a63daa296c8b11a7e359c865840082c700ec0a68125029e052c7aa854703c202ac033814902da07dc2578fc70af201540b48335081214b40ea8113087a0fbc7a48d2f1c7e058c458457986560b1c089457799ca00b473b87111ccd158601d854703c2157e0cf8cfb1d2e38140168401068a1b2c74f869d0672010402b455594762a6454684a51535152645f88d511be1294470454780ce1fd227fc45b0c42146a04cc0c7013113ee27d84fe86230a342dd87468027004c188405b8026016a29cc0130af114c600985c48657004c195452d802617b2295c013146514a6009889e89fb004c4b244f38026179a278c013141113b600990ba89ab004c84744cf80263092262c0131bd913060099108897b004c84644b780264382257c0130e31129e009907a893f004c82844998026410a248c0130ef111b60098fec88d7004c30f40e38026038a234c0131f71119e009855e804f004c013445b80261312218c1ef03e236920e9c59903a5100e20184290e61100e444842110e90f66332859082d305340b4411b895a046a031c15f00c5070e0e183d8845f188c42240d1883a0342001c1eb0005042e085822e880300e42bb43d5a2ba1ac2141c5e5136d01e60348078823712d408d40d9850603621e5c53909310c76146875c85ef05bc17b4021883a0082182c67d09e5000e269800285f313f440f42cb8d0a226a115c6090ba5041e402822b0596041c1069001108108ae17c810702da08ac3f442f9863a0b2c18282f90fed0c760b68805063a073470782cb060a12c425f85590ff50c760b7816d020e40bc1658805060a40041e587e085f30b2c0838805042a40043f242cb85f20b2c1ea831d096205ac25c851b054a07021eac3d505f20b2c18587db07b10f5617c819f059605ac0d5831d896212e428f41c38386201217cc7e9003e0c720e1c21103850b2e17c8106838720044284107900a070c08381cd03c205b41e482cb1d81041e08381c3061620141e5c20d10650b2e0b681c3100a07340f88e0e85930b2c22c82c885971e8422587a48593114c43f4107859605bc0b682c9020e070c0f0801e85970c740e1c3cb03860b2c15284c309621f7c2e983d508010b2e2db83ca8387070c1e5816b0382130c25882cb103a0f5420082a50ba51006402816b02da1002165c74d010a0b2a1eac3d5100a05ac0b68430859709f4201880f07aa05b4100880502d60b2c218c2491c1e081c70042cb9d461c0c3b1867f0a860b2c31b4403854a1e5440284c3096205ac0b685d308061ea2165c16f02da184c30b82cb1069070e1e5830b0fca070c1528430838705b410081c308630c2c4068855100a130c258816b02da214c2e984038b6a100674882071d850f56402816f02d605b475782071d05070e25884bf038614642aa43cb87aa0c2c1e587c287ab201410887c487a7444423a43cb861620141088840878f3dfc40243bd81c226d21d4c16b03550d1e4eb82e6863f0c7c43f87a508a221ba18fc31f0f4211243cd431f889a115c436425f820a097a18ec16d06320c6e6bc81e51c1d0c660f181ef1b110c3e7a58e4104923bda182c0850e990be60b6822a82f304440bc42af8962130c2ec42938546175204cc01301964234884807d01310a06009809f013a023c83d422f845e0b4213cc68322750976171865684b70b34164853d16d1095e0f386d284a716142ce424f87aa1dc44a983c6849b099407841c7838e21d420c886e838f108c20e886883170abc0e3818b06a60d046a5424188461d0a0eec0130c5218b450441d3849227a20e3c18b1a6e0d1c69d418b869e0d841ad8f5082f3) (q (ReplayFast.packedGroup 6 0x3ce2438489231203cc0248487091614cc0bb85e70c96151462b40f38092168c24281771406111c0a7813b01e6401a09ccc01085a3012079c4850cda03cc30882a3054a3b22024c487088e122402485e70432040c8c480cd07ed040e0668598809312140bb8119020609f4024830d15e9012613e84850cda0a2c146898100922d02081c48502ee121c59b8667088e195450181190272050408182e305ba2bd4572825d0e021bdc8358a68820712140bb8489166204e406b8ad3090e2cdc33384470caa040c08c854f0a96122c299885f140623cc0a3898102e230045fa842d052e0a746028af51682466434285790e2624ba0a3c1550cda41b414c8fe5031a063c17382771c56116a09cc48502ee121c59b8667088e19540818119091614cc09c81cd11e61c4c1b7898120da2bd40ae814686df11bc242848702ee2cdc5018667029e05c45e88c01176a033c2168087180a01a48cc8bef05a21aea0e6c667088e19540ac81cc820703fc08188f305ba2b920e6c563012d04e60bb8485090e122c2998b371406122409c8af520da26040b885791802462421685b0827302ec0bb84850cce111c32a8119090e122c2998b37140612240a7814702ba23cc16e81390af22b948aa91890b6229a421681cd1865051e242848b1642280c12e8707028e29a212ec4850cda18045a0821713020a94024421b8bfa23720bbc25d02ee086c0aa878d0abe159c460425d8232111c243846f0bea10bc243825d0bea122c224836f17fa0e742b08c05230e0ddc03583bf18262fbc5da81ed13f90e762448487231646641d585bc86df11bc2238667090e0dba0bbc4470cce121c0bb839d0bea097423f84490a5e0dbe1b7844f180219448c686d7180a0f0c5e8452f890e0e740a7844702ee097423f84490b8614bc09c918b0ac22ff46028bb506ee0efc5f7918713fa07b460944498b361124500817112fd166e4fe817112f514be243848b00d617b424484870c1e166429791890b35183e243918d0ac2166c12380f3225e168c62283c3188503ce0aa860901e5170e1ce81770b86183c591452f8912121c2cc91890ac216c4128852e8c1f121c245806b0bdb462c09781ba8b871c4c5a94563825e2c8a297c3c3192111fe08c8177073a111c243842f0be9113e0a790c30b2a04e2217c1591296053c297866702b20554078842f012e04bc32b86550b124224017442f972e31ac1ad8c92873b05dc0aa878c863b38d45a2428f95e6112c57d425d9552112455241bb890e315c62a8b5518b105de10d855f08de179c47781bb11ee05dc12e88dd051a16ea12ed06d0b760a3c4504177843623bc08c855f08de179c0dd88f7083e22bc12e88dd20da16ec0bb88a084bb058417a88ef0abe11bc2f381bb11ee177c341841f090e23c4338847b091615ec8de839d0a0a0e1c380858b0d8214cc2178c8a837719b488585ed04fa06ec46e421b823219b424381150b86113458d855f08de086c579825d1676442c13e81bb883a06ea12ec487083e177c5548671051a0c748de85051379086e243844d140204542378b1b0b8619b42f6906d0b762cec4bf841f02ef05c46044119890e2c8c05d8177022a157c23785e70b7609741c58541089a2ce4500821b15e61c4c0af866d090e17b459d841f18ea1cfc793811901fa2b8c16b8c5c84bb121459f866d1406158c12e85ed16821a042448b310bbe121c59b830d053e0a5c4c08ad302e211fc5fc82d715c9086624284870bea2cdc5a1844f164d05de0bb82188ac3121c6028bfd16aa30020bbcb23019a05dc12e856113fa1836594821b15dd158624384491672280410d8af284bb121459f8af5090a086c50141779646111c3338485090e097459b80cd164e113c0bb8b4284bb2c8c2238667090e03342fa817784ba0b8c0bb85610caa13842eb45f58bea11542248b3c8beb2cb42258b24843322bc47a821b11ba086483688a08bdb0a8c88545e7890a121c2f2c5c916862cdc22988f28b93170c47c844b11e117160f98be68b87113422c8b3c880f12142438407155d1706242848705ce16ec1238c45056a30d40f58f15140516ee2428487062916c664f825118090f0e21683c31649166e2438bdd17be2d545ed45998af22fa45e8824917a915e65978c4d048e305a1c5c38b11ea113459c446f890e11bc2bbc57708ae22a22bbc8f1089223b22b0c4bb095a15622afc485090e122c58f8b21089a23aa2a2c485090e2cdc2168c588a4f149c562446f890a23cc242846f164d150658d88ee8a7f14640e5452d92ba3cca203c4071555149e46984531581142e402882502fa1f2a27fc4d7116100260b5800903890d9e2298366839f041c17281ce89a711a407844a189c219720edc051193501d603a853f03b5125e0bd902b09f200ba125ce470496387a235c149026e10d603e808108d10d9e07f878f0e6e3a8a198c3e922610b2625c84b10a41096625c84f909ee0154013414d8a26077419581128287053c2854003824a019c0a7814d029600ec2ba85110a3243044dc8387072616242c38fbf0a8e078480581bf00063d5483683b5028618cc57a8af90852157c2bb806b1f8e04444014143829a053c0a5906d1eaa0a640df827d0a22145405581490176050c4278a9f15fa296c5658b15004e11ac12c805502d216c41f7832d2152257c16d87211096) (ReplayFast.packedGroup 6 0x325a0c1c0071e2505de0038fea82e3001c4ac415b800e428a0acc00721d5055600384ae829f001c8784147800e42920a2c0070c4104f600384908277001c8154139800e3fa208cc00708d9045e0038696822b001c7e540a9800e02a2079c0070ced035e003815a81870574510904e8143001c2d2916e80d7001c0ed833880633f840188c22809312d4256851e805f10745a84007805e2e7c244848b0092464c003404981860282017c0d701e600bc5d7806b064a2e42017c15501e22df426b80f3009200bc0c486a91736165c1dd81150b7e1d9c366811716fa0124017818907320e6c5bb8fe11755045601781890d522e6c1dd811481e700bc0c4815500d603cc5c8406b864201aa08bcb9100d70d040354115809212142448ab7083e2ad2081c41f155903ce1f680f08187056406140d782b20d941a7800700d6030e7df80968143095405040a7896a175a050c0a100d631fa024c02f03120554078804907da02840aa80f1005e062402483ed014e01ae035800704aa2e541ad8c6680930124017818902aa1abc07840a7809200bc0c48485090e029c5f1813308e22e7c017818907da31bc0618c7f06ba095400340c3805e06241f680a0814f029c6558251181101ae1ac806a814f0124017818908e62c8a024cb8d014e00bc0c480c301ae012401781890e262c8c6248263178d030e0618365000d035e1f78b22818731741ad815501e2029c26e8b330c120124017818902b20fbc292912f18823f4c04b40a798c6012461e8bf904a22f5c056802f03121c4c5dd912707da317462a835b171901268ce822500922c8c05380c3181200bc0c480d71f4a2ff206bc35b16f9030e124802f031211cc0998cab005e06242428487018611c2053c02f031211cc11280d7049232ac017818908e6001c1b280a681af3024003836516f9012606b804917f1035e5eb802f03120fbc24284870e262e045dd40c3805e06241f68c7b0682095464340a181422e7c1a28c6e8093012463140a7975e09245c340a1869e0d045c8406b98de0d945c84049849230f201bc421169d00be223814f005e012401b8a3508dd00de223804900d6199c0a7868f21b6028401b8485090e150420f86488143012462e406b809200dc223814f090e172486d8218809300dc0178487009201ac16c82df05ca0a3c10c8b35080e05840508b3d15c644745688155019a07a2050c02f00d60b9410c8155014209f485540a1806e112c017806b05ca121c16f828f166a101c0b0868b05b22b9c30e80a115aa012418387010dee1a6c1128df08143178c13f8227028a0c1a035c049006e00bc2238667090e11bc2f382e10b96086c328855300d6113447a8215118101ae59c821514cd012601b802f090a121c02485e705c2086c324803702c216ec2a085e70abe00bc3388487083e177c146857b237a14141c3838b0aa6162a024c037005e056424382df05ca0a3c59a8407063a107c14691bd070e407201bc02f088e012401b82e50432053c042900c806f01242428037090e2cdc223814f091604f462c806b01ad012624280a115ca012457a8aab005e111c333846f0bce23cc0ae80c3014e2d02061c2f50912121459885df051a1a1430080c30e0102862428037090e2cdc017814f0142179c16d902106ee316406bc42d18ad02860178447029e0b6451a4037890a00dc57a8049805e0c2c88182e10bcd00de242919900922b942448b31005e056417a803701422d042ef868501861c0411890b111e5030e2428487166e18742458b2108f61b042b38a6881431214555919900922b9401b80a0814f172c3288553167e085453440a1890a121c59b84891662060c6f88ad2809300bc333814f059a0b6c16c85e6806f0554242866d04fa09dc569827f155500be24281771556121c2448037231200bc2428177166e280c24580a700d61cac0f88138806f00bc3338447006e194410c81030bcd00de017848502ee121c2458b211406122459881190ce2012408a80d722820eac5e580c3076a028400b803702e2260488c833716820cbc2108c7e806f304c5fe8bd1006e3fcc39c40d7805e12142438177166e280c06b80a7814e03cc1bb871b182607b45f740f38e5607d409c40d7809212142438177166e122c035813901ae10b462c8c45025e091c5ef40d798ae310c097824717b9029e5e68bb5178607ac216872c809312140bb846f0bce172c5a0802f1406121c24580a700920ddc0358d58814f05dc24288f308de00bc50183e91796003c06b80a71769035e08b85c4814f2ee45d84049890a121c0bb8b37140604e40b8898120da12142438177166e00bc3958a0303ea23cc07f8667088e179c32b8af5051a1a1449782470b8210b4621402f82ee0464223814f090e122c299804909c203cc0a380d7005e12ec2d0855d0c96171c09d8595037500be242885f005e029c56940d78cce053c4ad82cd22da0b42017c4e10cea199c0aa866d04ee09ec0bd8497005e127c11540a7890a280c5728487166e122459885e301ae434c11386fb17e230f437781710c96401c134898105d205ec053414781e60124242817710be046433a866702aa053c336846f0bce171c325849f187a0b3424b8ae504f61a1a079c0490cce053c2d180f307ca051c2f3864b0e260b3c0fd8bba828f0334223814f0432128485681fb0279))) (q (ReplayFast.packedGroup 6 0x7c0f78097011e421417e905d18c201b40f082ef05ae086416242ef80da07bc00f8097011e421417e905d18c207842ad82ef03e6356415e83cc858b356415dc1e50c8a0f32115c12f099d007e0f7830d03de0a5c00f41d7852a072a00fc01f007a07bc17e806d03c22c747db91b9095212ac5b4812b08de22d2003c0070675007e0f782fd03c20eb40eb900121da06540d583bb03c645fc0f0806d05fa0b5c80090ed001e0aec00f82c5071e08ac114833b1d8e01e411842c584560cda15dc3831ff219141e6823101e60dfc19d82c5081210f422c422b81c2416c03284b71be5075e0f0855b05760c1403e81d704550c1615d83ad077607bc17e81e303c2156c03690ed060a0e3c1e6807904550aee1dd81ef05fa078c0f0855b057608ae1c6822b1d8d0aee0f0806d05aa43b41c1809505fa01a415d80d7058a086a238c04f03290c160f090ed032a06ac182820f126908ae1b2835b0ebd078e1dd81e1045622d40f184b316d221e21d6c3ad03dd11661cc83bf80ca044a0f7c3bf03de11644ba81c5039611c40f2869900da138c218916c88e325d40e2845921fa140a1dfc1ef08b225d40f081c503960efc218855a83df1164842897503c2071489b81ef03c911be04a80070ea20cea236c17b047e19148dc844c88b325d40e281cb05321162218c06d03c210c222cc1e1226e0eec58e844f889e04aa1ddc53b0776078c0fd8044889f2da401e84ab1f7910c63228430889b04ec0c7444b88d20e62218c17b047e09c414d80d501e50e361c681f121d110be32380f283df025c27481ee8733025406b41ef9eae12cc0c741e5885e07bc0f2839908620d446694449896e03c2222c007066d07ce8098fcd03e60d446db81f11af907ce0f781f3202639847e6419b8276066a218cd7d03ca384a217ccb503c60e646398cb2885b12f407844158c52116a1c0c74f0be2116a168c38105a21ef473c440b89c645b2203c5c90ea90fde0a7902687cb2d645ad845912010f36118833886bb0d746f18ccd068a37aa1aec3cd06ba0d0c66443cd998e0d446ed43c585ce0bc418389d6878717cc2f7845a877f404c7e6835d086235ec6c343bb8a7607c450e43ad853e072a1d5c60501e50e7629d874303de22541b2834d19750e6670d81e51b090e2e15d80d686ef191407942c580a20b121b7c15701390cbe339858c8637119c1a540458c060c6c0228d0686370d0c1a28d0e861336cc32f8da0860b259c49e88a513320c144d0425b80d2096c0eb42cd82f608fc06b80e3031d08ae28b822b19b60d8c729422b86aa0d5c67441e789c215742a7822b0c7a0dba0d9c1b3036234c204dc4f3023101b6185806d0136414c1dd8308813701b404d8b1d03f638e418481e70b120e2c2d7409b83ce0c2403681e1063614d47ab832f0135079e1bb806d20a60c2416681e117ee39140f38e0f12f22da425984ab0a7a04e428d437780da33641bb8b1d07590dde036830909b607848b5831a861301b4184905303c239140f38e0f16d212ac7218cd91f6e0d7471c430980da0c2458e83bf1c710c6625484b50a550c26036831b03c20c22105c20b073901b60f881ef06ee01b46ce83ab1a6501b6185837703c601b40fd839880db136c0f0831921ce14d4036809b065e15621cdc589013d0cbe2c190e70a6a425c038832e86ef07c40f181e107360ddc7608f4d1a662da425583c286ef078c1cd81fb06ed05662bf819902b243b21cdc1ef03e2078418c8d9d06133ab487342cd87360c2416683bb877633621cdc39b03c20c245b484ab059a0f147db8e38878b0b341dfccd906ba390a184c1e107360b34184905321ce14d4036807103b20f1426d809b077e15621e2c39b03c20b3482990e7001a390c4f18e3906b238fa166c39b03e20b340fd8d33078a07ec1d543c5873607841668b69095607c40fd8d331e9a0f0e1ae8fb71e790b360f781f106120e6c0f08d9d013e0f0c1668589038225d21e1c1ef03e236740f0839b21ce00344f18d95196e0d746cd43bf8b060cba04dc9750b12026a1ddcfbf075b43d471c43ab9f7e3cf41ad8f46859b13e408390e70a6a136c00a807103b2116c715862905990e7646c896e87370e6c70781e51af2079c7228b1d21f10e6e0f181f106323b041cccb1d1d72340c1ad8ebc87170d5c66c43779d7e2c748714373827606721b7c13b08b50cbe083851109b6051c22d4325a306272a143d1a7137626fc1438aac864319140c1431da15e1b9216fc66b0b1d085e16f8aac8417085c1058a5684a309447a4430782b608ea17ac777017e13d4290414d802e006400a850f02990b9605f824b0a4213d40f642e38656028202ec2ff03ba03ca018c05d00610b7e214842115750b76079865105fe0baa168c38104a2091c78742c5881642fa147c28d0b263efc04f428d963a027a145c3911fa1092e18080df01ad043e00e810f1fba11120b2c165049636e213fc36d0c5628641c24269856a1dfa131c0f3000e0e0a027c04f0096035a12ec18d024a035a12ac413136a4272129c3ef224d076e4aa8943155a0a1c4a34007800e076a118c00709f508ae0038252844f001c1e24225800e133210dc00706e5086600383cc83db001c16241eb800e0eb20f4c0070829073600389b080cb001c03241bb800e1672093c007024d063e00389fa831b001c7aa4189800e) (q (ReplayFast.packedGroup 6 0xd3469541258a1e0ce409c806b024a0532190cf250dc90c6e1a382f0834b08fc0d281ad03462dea142c90513f20a144ef41a5847e2e240d28bf2863305ec0cb823f0275040e4e48103138d0c1621282ef883e285a176ca1f0852286a171c34b05c508c6118800685c72574882833485af181c02e42d19366283c2b382d085ab14b40c342d1945e27d44d989251446276c4f2867f02fa16b2166cb01159e2c2c0688a60858b0384271913e857715dc59b8b2708a223ca156c8a108ae25ea148cf2504510a0e0dd85d083d307a44fb845a84ef0bfc06b41db92aa076a009c1070026194a137c03b0319014602880e10679029605284ec8457025407c8a3f02a908860c385031e65086e6b3915f1f3908660cb91910329076e0ed8aad05220882094c07d010204a4225420b89ea17da0ebc22f08b107068878610830b004c8a9411995a62cc453484a5164103562138aa480db0d6c1a78ca4804f0f0c13b401f99860b441ad8fbf0309006e10c81c0801f007c03681e103ae009c007801b12ea0bf418686070455006e36882fd0035003e0078c1b01aa009c0eb801f00da07844ba830d012e181c0468d59080a086a013c00f003e0e6c00781d7003e01b40f080d5051645fc8888ec904160e2408c85871ab2009c0fdcc1b0272249a08cc00f115903560eb801f13d6003c0f080971eae3562007c01f03ae04648bf800f0a45006e0fd85cc801f003c00f811903ae07848bf806d05fa09ba007c1e1023245fc0eb801f001e27ac5b4829720460e3400d81b10559006e036811903ae07848bf80d50036163c00f809513d62da417e8283237200ec8084289836206a470342838ea208a4763411983ae25d40eb81e1001e007c03682830512160c26d83c70a1e181c02e82e905ce0464097912885130a0c0eb801f00da0784144428383ae07841e3800f003e01b415d91110c0e0a2c764820b07120b1402e869105060b9a162c01f03c2161c4bc889c8577078400f81d701aa25dc00d8ec913d62da4177428383ae07841e3807d010211a40368129025e44a41cc8c6105050a6e53180f08457089c4a241fb86421e1a0bbd0452209003e186800e814b00ec07c400f83ae07841e3806d045605dc05281d712ea0784036801f078e08ac0bb8589218207ec26d8583001d0a262c185891f7e1324825826f09ea08fc1768465093a06848578229000105de0eb801f1f7e25d40f090ed05120e448ba81768513075c4ba81e12222163c1458ec912f20a0e1058389113909be26d89eb0a420c842ae4263898202720ebd06d03ad08365218a911566129455e420989ba06ec2e941f396ce0f920ebc20d03ae082404b8c1b011e023413184b70c1a09bc15290cd003e01b40f0805f03e6109c7ab8ec684df08244934263a0be082603681e10412098c076803b025e0b9c17f808684c70834104801f054a03c482d912901ba3efc00f806d03c207cc89081768413007c0e084f90411090e3b08185068a330a10cc4f9031d083600f85110a2a26e41068097013e4174026858901e20ca40bb420d841a007c2c4851106de22d458e818a81ff152424986fd01fe2b7a106c1e100da007c28c80d50b1e3efc4dc8511041a05240a9806b02ed08360788003025e07641cc4209876e293407b41f389b6274c2ab8645039907c601d854683df0b8c07941779cb607c4667411785fe03cc08b8414801f003c0bb41e5871608620f1c4f30c15075e402820f03ad009e29e802683b30bfc17341d7900a0834428412b8c5e38b2043c065010d042e0dd90dc804f0af40ec401f8216025c00f8027137207846ac8f57096601340f9410b803e009c2c9806d03ae04a419781e10216163416a866b0cca0824131812a8217007c0eb802700fa020403681290b260cbc1cc810b137207841e381e30636113a085c1c502d611a2013c1e100da007c4dc80271836421482e818905ae025c046828903c9009e00f81d7137201b40f0807d010204a4097802702162c74894839903c640041e4846883c707841e3831b0775042e00f836f0216153c7db81e282170784121402780da075c094808103f601f400f81e1038a072c0b5817b047e013c013810b012a0e64166826f08da0312085c17b047e05ac03681e107b20c640c782950862042c17441d7803e01b40f081d70b1a07bc82e83cb115507be0f0801f0b1a164c4bc90ed070604aa0ebc01f00da075c04f8c1b0722025c047808d05120aec0f080c506720b120ebc01f00da07840eb82fd13720a0c32290ed03dd0a0e00f89b903c243b40628b1d06720eea121c591008e1ba20ebc06d03ae007c0f082f105ce0f1c322854f05fe43b414d852b0506090a177c4291d8d0b5e1e6844306710b1603681e508160e7214dc01f072207be58e83cd0775075e00f806d03c207bc0eb858d01aa43fc173801f03c216342b48d59208e0a6a0bbc2f105ce0f142a583c302ed075e00f81ef210a078403681c5039605ac0bd823f058a075c0c780c50a721132162c17b047e01b40f082f10c8a10c422641ef83c201b400f90ed03de163406a90ff05ce0a6e00f806d03c207140e582c5052a09c414d82f101aa05da162c7490b1907be0f090ed00da07140e5817b047e07bc322843106e507be0e282f1018a075c0ce401f83c207bc16290010ab601b416a801f05fa417410c8d58858b) (ReplayFast.packedGroup 6 0x25c0478195050603d60d582ad09a2358c7538e7309fe3e6a017c3f5029e267a00cc423085200ba008c27d001645fc07a80110962006408381250c12181c7de89b922ea0ef409883870b0e16240828095010a2de417580f302f20afc1e985c9014204541fe8a0d049e2122098c01109623ef40c5412582d606ac3e24023898605bc01182af204e093c098881281eb45fc00580f50a26143c30389b90282065c2c38589022e0bac0d2809500fe020c23484d3034e12dc303850f091a408c02a8335024a437c26585c918bd069e2468479031a0f541568c5e834b081400541978a1e027c1b788b51f7e062a0b0c41d08462c0a0accac914aa2bc42528aec81eb03d413e815900b6065c0d5858d0ad2443c02d838722fe182c0a08531055a28344b6415982b203d2031d1bd059a018c2a44159801615342a8858503c605640fe8b1d06f9056660d809720ba06ec046808f01e212dc2ec414180160214858905d011a023c21640f580160a044dc859307b2164400b828d0ce60f341a44099801641741b4820281170f3c22a845711f1011e1f08202801703d41db800f01160c340058287011614fc07a400b81160c340078159034e141400589b9008e0e4c19083b7028228b44fa8a0f0132276a0a0c00f034e002c0458159008e0e4c19083870a0a0c340b089f913a2178413c91b70ed60504375915704cd0586007808b02b2011c1c38393064246f204cc2cb0ee61ccc8398f251445011e045800b0b6e027404f808d011e41dc25b8099179d002e0ac808b061a002c007891b12520694007808b061a002c48d81a702b226e448f892b125214140b08389236e011c2f0904505ea24620d3c08b03960564045830d0016003c48d892905da06961c38393232a24920acc08b0016003c88881590a3224940d283911e4a248c8d58a2b083a3c8a0d2c00f0016056428c9111124a022c4dc891f018a0e241de91ab1e410566045853f2222022c186800b001e246c492868b02c20bb41c8891f122a008449185e90c21050e7978f2306a23492062d06f22e9022e0078159018a06fc0d3800f04fa031414f81a9070e0e441c98299054a05640b5817b0a0606fc0a1823f0b0a153c2a58383011626cc50789db094a06c4511408b801e06a41c9858502b205ec11f827d02d60e1c1c88503018a06fc152829f0532050c2a5854f070606944f789d11352159c045837b13e606c61628742834b003c0d483930b0a05640bd823f04fa05ac1c383910a0603140df82a5053e0a640a1854b0a9e0e0c8de41438286272451689f513b628bc36e85e10b6a1dd42fd8e3706ca06c4178833882770e0407940c582b205ec11f81a506160a5c4988197204603142c686450275079e27e8138835305640bd823f035e06a40df829907b20dca0d4c159035206be0bd823f2182013a0d4c17b047e418483283d902750566005800f13c209f4005800f035206bc0ac41b18dca03843c681ac835f0a9448e41a9834a071402cc9b9013a023c8ba8058834b06944dc827d0016003c48d891f1256098449441a5937209f4005800f22220a7415289251232245448d868b02c2247c068838912460ef4196895f23521c9a0acc3870726280c0a1c9ed232a281a07ac00b001e247202cc28f0315014645a818a8017067c0058059034a014427c814301ea0d140f8908480a301641868051001e04247d482848213068466b81a91bfd01660058051033e01640bd84f9047e050c13890450f1227ac82584dd20c2161c079817b047e13e4832808f009e025c0ac90ed068e04220a1c00b033e408a02cc00b1372067c007805906021aac06f81af0b0e06c404a8fbf07320b940f681f102861374331826d024e090c2dc41b1801e014402c81af0726002c0cf82c901be0b420d7c05900160274047830101be027c032819f00a20b24007911103cd01660058051033e003c1ea82c900b20e4c0d7830b060a025409481b121da052403381e6860b003c02880590726002c0cf82c920ba0b4604b808d011e079e07883a7096e06b20d8c3d50ea21b941d340598362003c02c858e836306bc185800b0b12027c1ea8a6300ca08b407841af80a2067c153400b837206ac005827100a2067c007895d035e0e4c18e8494835f06ac0cf895d013e164c58e8348801706ac0cf817b047e003c2388195210a002c8dc830b067902fe007805880a3067c02880bf0a1e074407b819f00a202fc28781d102f608fc14e80f10b3e023c02781f1012d02fe0dc8051033e0a74498858d033e014414e851d1c6605ec11f816b22fe003c0ca8471032e005c84284b3096a30440f881e7060901461ea81ab017e143c4dc81a1124e03dc7df80511cb506860d081b1035e33c205fc00f00b202fa0eec571096d02fe8bf81ab033e04e41c580bf078e13f205fc00f137244448bf80bf04fa067c1d3860703ba041c02e82d08717143c4dc83bd20b60134092809685a30b4420e89fe87071b9418e837f8cc60e021a3c00b009e186c8dc8658868b013c0cc4289851233f40d08ce6867b367c4f641dd833e0ba41e381dc860b0c1468489be860b34241ee40c59262065c062858c85db003c02c8590836b06ec89741ad85da108c2138a2c8347068c0da81ad1c01068e66c81a319e50bbe1778305145a106c5114305860a105c51342ef943e0bbc50d43399a62)))) (q (q (ReplayFast.packedGroup 6 0xd4528417d832e06940d386f10ee6071c56e8aeb02fa445a0e3c6790b6a17ea0d3c6b90e4a04844af88fa834b24345a582230241065e17d8ab1158a2ab454a84830ace257c33c899082b305040938197001624fc04b808d02b2057a0cbc00b03fa0e6a0afc2a705ae0baa0acd17f13d6065a0a8c21114d1049e8888011024e24c40a841278b1a0564093800b0106278c1be40a387aa028a093c00b010601fc0429111002207f42c984a313160cbc00984d3012a11a4054818d0b1a129c4988571114e049c1f383e909ce1fba0acd1110022306c842847102a306ac4c04147900a1f3c108884e80bb041c02e91390a7a03cc031c00100520d6c5c5401382d606ac3e740118022002c009855300c6020c03f828b04fa002405081bf018a02540a3810708d2134c294811f206e19bc0008331082206920a3c00b1f7e031404a8387001230ec0cf800f0aea07dc05181a7237a210408fc00b010601fc23484d30006035a051c23f005211948a884d902ea22c43638b830dbe028a062c00b0012022485e40a18016020c03f8553139e262c19780950142041c81b865708d2134c1f7825c8143002c4e780950aa61634197808300fe021416d81c502d61d242b684d3002e097422c8735045e173c24c40098aa6273428c805b0012454a031c00b0026154c082801104fa016c04b814102a2055c046808f01e212dc031406f81121632031c09f070e002c2a9828b1876081410182db07c202640ef83cd0b1a03cc255811f04aa14142ee903b088e283457c8e8b11b9016e28c805a80b310dc23a401380de0044031800b00fe020c0508059012a0e1c083846901e226e4185827d0026000406b8003221e071428190af02b1004e005806f002202844dc806304023f1c009808500fe020c083846901e2123413e800f018a06fc7df8003034a069c3378669047e00a423284cb20f213642e488b117410316005820106160cbc062913909563edc1be405980b2164a08fc4bb0a7a082c07940a1801601bc041807f010a004c03181070022153458e846901e226e477880a1023e16240e291370e85047e24682630192047c2ea847909de3e6a050c00b010601fc0838b1d0aa21534050858906f9028623480f1013a0dbc13182f7015e03242ea8019098a071a037c063001608140098063020e1234005854d0aa2027c60d908520ba24ec1c885890142025c078808d011e01bc19484b708f207740a39009201e071c0af41dd811a453400541c786fe4052070cf991f060d446b140a1820e0502045c077070e0e648de80fb0222172424988e911ce0acc46640638022028400581fd010a09f4031829f13720bac5bc80c5037e3efc0d381c701c2416c04580030731071e515833f02b1069e0058fbf1372020c03f8161012a069482d80030ea106962468a2b0806006423481dd09a505864dc81a8818b26e4005808300fe021403b8593221e07141c3816b0a0611a426990af073202ec0ac81110b9228341668429046a239a045ca6305be031420940638016028400881fd010a01dc13e82a10a3210e488c828b065e07141c385690ad615b48a9839902d644dc29880fb136a022c0318a0d02c1028600580110142027c2c48203020a0e441c3893f20ba306c28a851904fa0a7c04b814101e2023404782eb096e0f840ea813b003205668de8158830b0fac46e40a1813e0e4482e80130022002c0508105221e025c078808d011e12dc132815f215e140c0e2415f866e00643a140a1813e0e441c3905d210a306c009801104fa002c2a68551127607140b5913703d20a7c04b814101e21134027808d05d612dc33186930032101c0ac4013854a004600580111876028400980ff854e041c27e8609206d0286005815f010a01dc0088553051630ec00782db03ee0a9c0c286090a263efc0988387012a161c0d287ed077a028411f8001083a142a050c6090c0e123413e8139085e188c05083f3063e071c50680fe834b1824303827d09fa079c16e823f07aa00a4232844709b228344588933040e2e0a098c00b0106154c145809d14c642f4062808f01e204c425382f70cb5061600585530b1a24c40d587c50016154c02d40138016154c61d858d13160a9c2b4856b0025057e00580110aa6041460d809f18760a9c0af858703cd057e008800b0aa6041461d82a700b7016c2c685690309047e22385c9074a022a07ac09f0b120692008c01120ae03d400882c90a0a09f400589b9034e01dc042807f01063efc234902303c60e1c2c38095054e2de410482d3073203ec07880bb031a02a425b81130ae20cb451590df074217741f98447023e1a0c21483c0823f11f408f88c7122623f446d82fb0ace19f43a5411f82be047c11a86b3169a0dac545426188522ab20f1c0f5034e06c64dc8fbf035303140c541a781ea00444f5800b013e025c2c4808d032f080c0ef82d3054d053e03881de81eb04944dc8011001603d40a7808500fe020c2348197096e0324153808f05fa0c2c16980d703fa044c4c5910f0b1a437c093893100a9065e005814f00fe020c269414f81ea025c82e808d011e1122045c48d011503d60a0800b029e164c19780f500fe020c04a818d09a503d60a7832f02820044007908508e2123423c85d501e9053e0a080110016053c0fe9056829f002c2a8848d08f200440078c1b1276) (q (ReplayFast.packedGroup 6 0x6bc83240c580ba137401240a38b0e05a202ec9eb029e0802013c06f006a000c16f83a2801301bc00183010016028c04f905d07221aac04b808f011a038c2a985511276042c00480f104420ca419b8403028212dc23c8019026201740fc812b05d5004e08384bd026d002600480030016038c2a6905d00de1544013809f0d560e1c0518035002609ec0b58140802709f413883c30356004a004c0e3013e24ec005855300060c042a6905d00de1544013810b0722025c046808f210a1aac1c380a301d6198c309827b0a0604c413e854303f20bac0958009018a3422004c009237a061455140eb860203cc1e1816d116e041a071d08500060c0482e80a300de00d4887898b04f60d1425484b5027903161948742804f009c0b58274814701bc01a80030602002c04f908520ba0e442c482c913d61e2404c84a909ba080c10283451f8e025c0c3808f011a077c16c802501e212dc1d784790c4e0aec277828904523e6a04cc1770a4101be0778099014601bc00183010bd6002c042809500fe05bc04180e301ae02d425380eb021202d406240eb8b0e053407940c58bd6467c3054099814603142c6800b01860262062c0ef000601bc2f580a302de0c04005858701e6056c278853d040501be077800301be028c180800b022e028c07e910f01de0e4400180df02de00d4180800b00de0e6405a84a7047a12d4805826b01ce03ac19a406f814603f4887800301be00d4180800b00de12cc25d9085068a03143d840fd81de028c01a80030016161c4f580df060203f408bc0c30732042615b82c1040103f606f830100de31941cc406f840601bc04b40ef8006037c0b780fd0015030e10182b50409028e001800b018601fc0b7808301c615442a683c3060204243bb80ef015a129c14081930b0a028a084c00b0006030c03f816f0106038c2a8854d078609ac084810f860216140f683988213000c00580c300fe05bc04180e301fb0a04062c0ad01e1030e219800b0006154407e809f02de15341e183010b0a03cc061815b0aa6031416181fe81fb002c00180df0aa205bc2a683c30602027c2c2815b01e60ae41ed80f081a3358c0de8f98818b1dfc318810f2299030e8b48533003a3f7202dcaad1556465454b4035876e000e00189270016000c01a85b7010601fc2764043930246f44b64035800600d4005805b010601fc02182c909d902a605a80d6814703cc04a800b010601fc0428117065602a201ac0c300b6028c145800b00fe000c0528f25006a2012054c46909aa02a422c40c38086002c02d808501460a2c06185870006408c0d08fbf07aa396c2878a2b22ea01ac2f4814d02d1030e00187f28147010c81185130a1e002c02d80030a9a160c0fe8589020e116c1b781bb02b609144a481a3021100de01b8b588143172450640438086041c02d800b00fe000c052404380b6002c001830d0aea07f40fb81b90142076c14880431c66050a050c05b0006002c0fe81c08027004c8de87c28137041c26040439e5e3cc46928eb700863a32037c08d03bd016e82e800301ed01468de81508087010c2758256806b1f3c3dd87c901a21f2a00fca9f151e2ab43fe88d2802305741884009953e2b14469852702ba19fc5124003801600d40018553003e01fc04180090142145406280950022041c10084d30a52047c81b865722b20fbc85c4011803e444401a8003001602847df80c5012a1414004808500ee30ec008827d001e15d416d81f70146047c415884f11121e9441d815d0bc21a142bd80fd125e3fd4201401f8006002c2a9803518764444008827d020a016c0a0809720ba023404780f1096e02ec03785150a52081410182db03be12ec2eb8651088e2bd45a08ae50d0a030c4794003806a002c04d8511023201fc0418fbf003e041c269846900060144031839880a30dbc028401f806a026c08c8fbf0a221464888801116f201442c380950412047c0b78817003e000c08a4119806a026c28a851922220044005809f1836417449f83870722162410281050406050414f809701e20bac046808f057a075409d8b410ed2046204dc03501360a94037409b806a002c0a280830136041c03f84d3017611a403b8141054a0c2c888801104fa15342a881c502f644dc11f8b1d03161d0c2c2839903d203ec07a41458136025c046808f0263417408380f1096e09341be41279bae38fc1238ef481ff3d1469783511e81026e01a82a5013601ba07ac0f5126e24bc36e88ca81eb24342108902813700d44dc82a5053e4444008800b0aa207f48b6893b012e306c842905d038a042c046808f031e03c40b58503096e12d44fb84bd04ca176c23c82eb02561d0c02ec8ff0ed207cc5b78b590b5222ca01ac00b006a30ec09380ff024e002c01a8c3b222200440078575054e143c30386090a2601740fb8fbf0262161c0518145028e026a02ec00b006a30ec15381270aa6041427e893f03f500d60058127006a041c185814101ea01fc04181590b12161c7df9123054e03d4303805c82b3049c01a81b101e900d6888801110be049c4dc85052222004413e800b0282056403b807f0106134c23480bb20462de47df8161070e02542c38399015206340af84a722fe0b4c2b8820902260cb451590df074217741f98447006a065c0d281a702fa1dcc0e3899c806b2a1c5248a851482) (ReplayFast.packedGroup 6 0x41a4808824b2252025c5a4803d095a12c408584a709a601a418d401f8a0e007a0acc119225241a480880f10496036c06e905b012e2d247df84a9095a12c40e8833b0216129c0d58d09021905464c2842112f904de00786e4823b0ce41b2834f1e85040e08186e5024d04661f884e51f6e417a050c13b0bb60282030c061060d040e4df8103237a2722086c00f122d038e08c82ea81af339c6b582491a3900c60fa80308183000c3e9403b80760972059c00f138902a605482368143375c1288e3e80d7238c6b4406185fe08da013cc6108890046013801101c60a94013801109b6146c27b818a804f004401381fd183605c426d81fd183619140e68183054a147a013c011004e018c0b840279876009c15282f2804f00440138061071e018c26d89110a3613d40c24061812a136c041807f0a3613dc4888107072a05dc899810d00c6136c28d84f5096a24440b4822501ae04547e780b308ce02841fb40279222136c28d84f5183608940b3401182a2061c0fe82fd20ba421463081f918760c0c0f0816102b201841d88027035601ac09b853b008a135c5ff81750d8e1b7c0088207018204720b0d085076205820c3c30b02a30df40fe815105e5036606c836506b63d720b3cc1b20ba42146308166830b08940b340d99a92355c1a18d38818b031406b80d901e505261f98149076506066a382491a2d05f611b85ab059d05de04a90ee82d3136c31e81cc82931d141fe410d8292043412c407b80f6027a0b0c2fd052a063c0e24151812e023c8428c1b0532071417c8151033a14041bb4159812e023c0ac415182f608fc842815082bf2efc0b9407ba1fa0e52028c4bd09a5009e02883b1004e01ea0aec1810389056e0e2829906e505661d8819882a30ec40c741438982025a07ac0f5028605441ac83651a7505460a18f6106b63572013c02721b9038e071818a809725740ca893100960e120a6c08f096d051e20c8b62828b00a4000835b06b22e92071c4db01c5050e1b0835306be350a0a0ce391de6092479f413d94263f6415340b78bb608ec06d80f080e702dc039413b9e923bd41248e3e815702ac11d4037803200da09bd09b12163d641a88f7282633d5c0f240e9861203a465f8359197103a61ad83651b45024e0748093066504b6327903c8257171c2e7845a823f253c20e894c823725244b188a1130e1ad44c04119825611d208bc4df007d043e2848a30821702a411d4109861a02d207ec12f020e10d207dc4f7000d03d613980f51aca0d5469f40f586c60d5c7b440efa2c23392075c2c10225039e7ec8e33081a103c280908281c713dc28f40a3a21a028a068c8d315822a7c1b38ac4818b04b406b40b1801e02c205ac0030da102c640287af04261fda054c0b10151022e04583d6815702d405882770471028e22082ea81430dd41fc84bb06da0eca045c08b043a084c51d409996ba06ea045caa10422290a03dc07b0d2901be320896880b3003c215405580b2015410e889680bb12cc255851e80b70ac4484405991ca225c10888c480ab225c10988be80a312ec21f403587fa0fe422e83b2804f18141138530804b041c23540178976046a008c00f043d002e2b7827e80130fe41fe84630765000e888800300de37c4001830100160024042808301be00442a980170b26262c2c680f1012a0e6412e85370156022c22c802505b6017200bc00301be01bc01a8099001600442a9800301be00240418085060212a426e8025002e02540288398802f002c00885530006037c0134011806a000c06f80170012002c037854d0aa207f408383c304f6015400882d500b208a202ac58901c5005e00880030d56037c0058009010a01dc03780350602005c2c984a301e203dc1c38399044202ec13e80fb045203d402a8059836633640de8e4280ab0bac08880a10852208200bc00301be002c004806f006a0c04073820100b20e4404a83990456161c11080f1002e03cc515815504e2015202cc1b10011004600180df00120c0400580eb0732004402c855301e202ac02d898b206e0176129865680b7002c008800900060c0406f80eb073201642a9806f006a031404c40598022041c00480030602037c0758399012a0e440058083010a01bc07882210156129c12e805b0a9a15442c28b1d0786042c0b4810f00b2064c0f783f280b7004400180df01d601bc02d910f04f60e4428180fe80b7002c00881070012000c18080df01d60e6407880ab094e01bc1c882212016025401a8a2b002e028c02a401784020b1c02e40118012000c18080df01d602540058083010a01bc01a81fd00220b6c02d910f1316163413d8537073e005c22c80f104ba022e117846107d210f202dc00b00220b6c00481fd00060c0406f80eb07320254041808500de00d404c84dd00a303c405581d704b90046005800903fa000c18080df01d60e641c386ab010a01bc01a80e7221e41c413e82eb0222022c02d82d500a22654451899b133a25cc2ef801080a311d406880511185039e005800900060c0406f80eb07320e44355808500de00d416480f120160b5405582e305d6129c15f80e7014709c405140eb8006037c005806f006a03bc0838281002e03ac2a68551078609ec4ae9065051a0d22075c00301be01bc01a80ea81df000c06f800900de00d400581fd01d7164c16f827b01c7))) (q (q (ReplayFast.packedGroup 6 0x2c1698c3b05460a7c06480e900fe000c8608113070e471c08d8523072a06ac18c843b0095012607682a701d217e400f83b50006010c0248609016e01141cc8c6103510116014800122a20d6c06b4043828a0e6407a40398b66396c0c0818504920d043b6400b801600aa016c921027100ae00182f280170074076800d04fa067c152800b037e00ac06480e90106078400f83b500060aac2608115047e00a48a884650802136436588b10e2a1ce45d4402b801603a403f80830192052c12c90c100060aac28d84b7098e12b426e8571181600ac0b182ea805703a403f800300160aac25b8041218203940fb819f0176078403b801f076a0aa416d811100560e3c08e83ff2062111c1f1802d000600e446781211e4e1c0c0358ea3152d00b6022802d19c63354669804319bd01167278e4b1c223884021cff722c60c5a01cc079080200e4365869d0e2a02e439c804280570e5404980e68017067c06480e903ee01fc0f0801f076a0c4c0e2816b02f612dc140823f009e064402980e500160bac154811100ae0e3c1b8806707de0fa43a18e5b008a03647fb86d91f821cbc361840102ea00ac2d98d4107f634f2033c01f06261d0c72d804501de057c06c405785d60444074801f0006038c2f2805706f2364c044817680af03841f9839701de0984068400b81d20324140807f003e000c24d82db072a044c230805707d2002c095405780060fcc615807302ed0076006801d05360b4c61d82a3053e416c00f80e92252020c03f8003012a02a426984b10986201406983a90e82174c3e587b501821f543ec87c1088e12042ef8bb70afa15943ee401d81d20034041807f003a134c00181c2803b03a40068015810601fc00182a509a605ac15581c4801b000c006814b011a023c00a80cf05ee12dc0b6807b06350056834800d81d2015c033800d022a0bf40ec400d81d2015c033801f001a01a400a801706360a8c086809c801b03a40348067003a003400f829f06360b9c2c0847701d60fe202bc0e9045a01d2016c02d06461c3c02b4079830200ac642407581e20374808801f01d2416c03a9129002e02d4151810f00f2066c00f80030a4608c40d580fe821f027407880dd021b0654078905b003e000c29181ab021a043c114838f069603fa087c5231d8e043c2474075853e0b9c178801f000603c4808801701ba275c04e849b072a047c20280750709047e890815c823b413451581c481d303a4493410f82c217fc0874119825a156a074c0e920be032406782a3053e000c0a180d3024903a682f80c9019e007c07440ff82a21d0a074c003210a050c0b6816f020e0c6c008820281cf11d40a440d7970a2eb40e98b7a806303a40778e5b199e00c406c40a3838a05ac0a1401781e2037c00b80b6805f3e8c017407b853e02c2038c00300f5007e0518071003e03dc06e80db094e12c47db40a3803e0424038801f1f7e072a038c927003f007c038807d01020334269880502d602147df81c50356030410787ae80e3007c01ec0cd20bd007e01e80cf0192007c04e84c109623ef2035ca45158e085455140439a4233ac1248d70803f00f41f383ed0192033c07689e3003e041c0a184c10086456c0388201010d010e01e80cf0192007c08381431f6e12ac2548fbf098204641f689e30cb20f9c0768043184e04540329123096e028c07f805300d60a244a440a39f6e12ac2548fbf0cb204ec187818300d701ac18580a280d71794886814e8087033c06481070286130432c838701da0edc152829f038a05ec11f811500ca448c25b814f00a6443460680ef00860e3c06b811d00d5035e08e80e080870c540b8401f807a033c4f183e707da032408c8003023e035c0be8fb71f7e12c400f8043129206ac10c82970115010e01e80cf13c603241f683e7023e05f407681191f7e035c7db84b1003e309c0438065096e03bc0018053035640c402140a3871e04f419a4043870e0e54073804304520a8c4b4865101461792021c27d00860b840ac401f870e03b413e83b7054a0a7c0e2817b047e019425b8053181a007c24d838f05d644340778aad00d6108455f88d108a62ae2035c0030aaa086c106806b0c6a0854522401f870e000c0778217003d03be0c180ee830b063466e4183831e065c1a7819281df01ac07781871ce903be07782491a360d44780417d807a0324067814309620ca208fc0ed02de456c0758199028613041df811481af00f406789e307ce0fb406480ed023206747db8fbf098e12c40c18c27010e0784253903100060e5407380d7023e08644ae829d02e3085c070411f8356047c0b840d782fa035c1b2818483070edc15281c5226e30340708183155a1084553418381ae060c1a88184833b42140a1816d02d604146ac828906360a7c3d740eb85fe05bc15b84c1022901c68ad8199022a01c407540e781ce024a0ccd10d07b612b47de419799f235ba0c9ce5f1f1e0924782418f869a0d94077818d9a3209246a9418784923c320c2ce7b1f42092478841839e0639741248f8a82fb3c2c7cd82491ce505c67538d63116239ca0b4c2fd210a11c20acc2d30235007e00f91bd152d007e556801f158500f682f8fbf20be056407880dd20b600f47de84a9067603fe08e80fe82cf05f405b41618bfe24a2077c0ef06ca0d3466e415982b20a7c07880dd01b6) (ReplayFast.packedGroup 6 0x2c00380050006031c07e8b570076041c0084003800e002c03e80810006041c2694003800e002c03e80810012000c2698013054a0aaa009c0070016021403e8081000604bc05884d28023001c046808f097a41a2005c0110016001c0018097011a023c83480b10979002e0058007012e4214046808f0025002e003800b000e04cc82f400b801626b2008c009000e00140018097011a023c82f8117097a12fc2db8011128a097a008c01102090036063800c8013001c00a808500fa02040028009018e03f40f88b570312041c02840098536005404a8007000a00640038015010a01f40408003002e134c078810700f600240e14017802a001c042807d0102000c0e58016803303f401d40178162135200ac015000e417c06380cb012e001c00280030296023404780910fce130400984b1098615cc15785d700de0eaa00ac00720be031c0658015012e050c04884b90099005600a800720be031c065814302d605bc0d580ef0f690056003905f018e032c051400d81fa00ec5ab809a8017031c0658007000602140e781428013001c82e81c502d604a2003c0090016137c0038005013a00fc834400b8012001c04e808f012245d40c540098012002c0028bcf000e0a6a005c007013d0026003800521020c9c07a4007800e44a40048005179e306a004c00b03c2001c0008153000a000c894915b022e00a400680090a4617e402283d106b62eb2004c0f70c1200246e9400d8052054c07b912922b60784000823f02ae19bc002819f012e37cc3be80af08ca405420084d90d8622c43948b8517320ee45f2811f1725002e0038c1b000a422c0a24007800e1f9c07c800504de249a003c005000e422c0174007800e00340018058800f003400280030016025403f808304de134c82d9011097212c4003851f004630ec00d400b80060044006905f01da005429191c30c0e01c41c79031001604e41028019011a011a00ac00520be1df40018011002a0e3c00b8297003a025c862830b04063f1c04690d107c20f340188742803310bc0624017801a00aa00ac097000a417c3be8003002200340a5808d0122080c10283e1002a0a5c1518169079a06ac2868742802b0f84002877d01da005444c81950356005c1e689b4802f00140018027002e007a00ac0050efa03b41538015004e006200bc241117900567ec826905a90036002802521160014012809504de0edc00a82a5053e000c00b802d071e09bc82d80f101ba047c06d9011054a0a7c006800f02ce00cc81889c102ca18fc010815a805b025400280030059005e0028025012a09bc82d80f101ba0edc00a811f01b60a9414f82f1002e117c0f59031027e093c0598243017e018200bc025000a02541378015076e000c80880f120b60a9414f801702fe017c05b8b690635005e06e811f054a005a016c0f101b6404482d800d001e059c01640198e86006401b8769028d00960028025005f4174126402580e20e3c0178039076e00140019085012e023c0128035054a0a7c0078033007a40c2019c5d500660c9201ec00f006a0a944e080bf006618fc0da815a806700cc09d4039805e000c0088204805f00bc14f82f105ce189415283b70006421482e844d038a05fc02f80b702620c6a017c3b70006025c0089069005e030c868402f80e200bc8184035a2ea0572017c097011a000c008820307c20e3c04782a5000a04fc0ad83cd00be077c16d802f0066035455640339cb601b401c402f800a13bc3b6402d864a0bbc0934025a0d202dc05684bb1eae059a010c099225d007e4c7898912e224e44c6890f0d16008200ec00518760a4a00dc05b00aa022c05e835c801b2da412d84bb0155002e0918232801312a40534005800a0334001800b010201f404284d301620014066800b010201f4269878d01b6007c82d8025026a267c0bc80f90986002425c80df225240448348085053e06dc17485f7005e190407985370139002e01e8005800a1aac00182f3076e0016074800500fe002c083808308d2078400f8003014a134c00880c9096e0a04006801b2386148c02e804904024564811857103be0b1c016401b8016007c1be400d800a002c08380e9010601fc26980c90036126c05282a5033e12dc02084c10006007c23481e1076a0df402f817f04b2176c22d9063098e003400e835b0202336200ecd291c7201e4019401b81d2002c083800500fe0294152808309a6032414084b708d2078400f8003072a067c02081070982000c1be81bf02fe096404985db0a36131c26e800d042e05041ad8642801b38fc69780a100650016006912d1e4a402c084801d0016007c084801b00090036005810701d20034531809d06de03c4032814c801b002c18580b50016007c031800d019e03b404380e8802f04dc3a1400d853e0a94005801f0006416c078801701b6037408f800d093600140bf90630069003613e8387001e040a005c00b01d2000c006807f014a0c342db81c2806705cc1ef80b8801b002c006906d0211003600682e705fe0bc400580e9003e28fc3f3900b02aa0c6c23b810b1f560fcc2d380bf085d007607d91370391003607c800b81d2007c001800b0022003407680cf0066021a006c003003e002c0088118801703a400f8003001a020c00e80ed0192002c17e829f0546012c08a84c101a6010a025c01d001a)) (q (ReplayFast.packedGroup 1 0xbf4004808501690006001912d000e00240428003001600140639127054a0004818800f0359002e89480028013306c001c007000a002c040800d01f2) (ReplayFast.packedGroup 0 0x80070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25237 : (runProg 6 (evenMask 217) (s25237,get4 s25237 0) p25237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h30 h36 h38 h68 h72 h76 h82 h87 h88 h90 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25237 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4326 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5385 u38 38) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2191,(R Z6204 u82 82),Z2191,Z2191⟩,⟨Z3096,(R (R Z7177 u30 30) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u72 Z284 72),Z4696,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1396,(R Z5499 u87 87),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6588,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),Z7298,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z630 15),Z5176,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5731,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6777 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3614,(R Z7600 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z935,(R (R Z5281 u38 38) u102 102),Z935,Z935⟩,⟨Z2006,(R Z5968 u68 68),Z2006,Z2006⟩,⟨Z2880,(R Z6911 u82 82),Z2880,Z2880⟩,⟨Z3876,(R Z7782 u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4428,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R Z1205 u8 8) 24),Z5402,(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,⟨(R u36 Z2250 36),Z6270,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3152 127),(R Z7217 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,(R (R Z5064 u38 38) u102 102),Z406,Z406⟩,⟨Z1438,(R Z5539 u90 90),Z1438,Z1438⟩,⟨(R u49 Z2509 49),(R Z6674 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3373,Z7367,Z3373,Z3373⟩⟩,⟨⟨(R Z696 u30 30),Z5201,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1712,(R (R Z5792 u38 38) u102 102),Z1712,Z1712⟩,⟨(R Z2697 u100 100),(R Z6816 u68 68),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3683,Z7653,Z3683,Z3683⟩⟩,⟨⟨(R u24 Z971 24),Z5311,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2110,(R Z6014 u68 68),Z2110,Z2110⟩,⟨(R u113 Z2946 113),(R Z6996 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z4170,Z7850,Z4170,Z4170⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4518 u38 38) u102 102),Z88,Z88⟩,⟨Z1290,(R (R Z5427 u87 87) u90 90),Z1290,Z1290⟩,⟨Z2344,Z6412,Z2344,Z2344⟩,⟨Z3210,(R (R Z7244 u30 30) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z5093 u38 38) u87 87) u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1490,(R Z5577 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2537 113),(R Z6729 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,(R Z7442 u30 30),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z727 15),(R Z5221 u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1820 36),(R (R Z5812 u38 38) u102 102),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2750,(R Z6844 u68 68),Z2750,Z2750⟩,⟨Z3760,(R (R Z7700 u30 30) u108 108),Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z5331 u38 38) u90 90) u102 102),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2142,Z6072,Z2142,Z2142⟩,⟨Z2990,(R Z7050 u82 82),Z2990,Z2990⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4608 u38 38) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1362,(R Z5463 u87 87),Z1362,Z1362⟩,⟨Z2380,(R Z6524 u30 30),Z2380,Z2380⟩,⟨(R u63 Z3247 63),(R Z7263 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5142,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1541,Z5659,Z1541,Z1541⟩,⟨(R u113 Z2572 113),(R (R Z6757 u68 68) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3553,(R Z7480 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z768 15),Z5246,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1836 36),Z5857,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2806,(R Z6872 u68 68),Z2806,Z2806⟩,⟨Z3830,Z7751,Z3830,Z3830⟩⟩,⟨⟨Z1076,Z5351,Z1076,Z1076⟩,⟨Z2168,(R Z6150 u108 108),Z2168,Z2168⟩,⟨(R u63 Z3025 63),Z7133,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4356 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1155,(R (R Z5389 u38 38) u102 102),Z1155,Z1155⟩,⟨Z2229,(R (R Z6216 u82 82) u108 108),Z2229,Z2229⟩,⟨Z3112,(R Z7185 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z300,Z4714,Z300,Z300⟩,⟨Z1403,(R Z5506 u87 87),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6610 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),Z7329,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z648 79),Z5183,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5741,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u36 Z2666 36),(R Z6785 u68 68),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3619,Z7622,Z3619,Z3619⟩⟩,⟨⟨Z940,Z5285,Z940,Z940⟩,⟨(R u36 Z2035 36),(R Z5982 u68 68),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2897,(R Z6935 u30 30),Z2897,Z2897⟩,⟨Z3881,(R Z7790 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4452,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1241,Z5409,Z1241,Z1241⟩,⟨(R u36 Z2259 36),Z6282,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3163 127),(R Z7224 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5074 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z6686 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R Z7391 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z705,Z5206,Z705,Z705⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5799 u38 38) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2706 49),(R (R Z6829 u30 30) u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3697,Z7672,Z3697,Z3697⟩⟩,⟨⟨(R u24 Z976 24),(R Z5316 u87 87),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2125,(R Z6022 u68 68),Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z7007,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4526,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1297,(R Z5439 u87 87),Z1297,Z1297⟩,⟨Z2349,(R Z6432 u108 108),Z2349,Z2349⟩,⟨Z3220,(R Z7248 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u76 Z489 76),(R Z5101 u87 87),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1494,(R (R Z5599 u38 38) u102 102),Z1494,Z1494⟩,⟨(R u49 Z2542 49),(R Z6739 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3493,(R Z7448 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1824 36),Z5823,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2778 u38 38),(R Z6848 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3764,(R (R Z7726 u30 30) u108 108),Z3764,Z3764⟩⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z5336 u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2146,Z6088,Z2146,Z2146⟩,⟨Z3002,Z7097,Z3002,Z3002⟩,Z4222⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4650,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1367,(R (R (R Z5477 u38 38) u87 87) u102 102),Z1367,Z1367⟩,⟨Z2387,Z6538,Z2387,Z2387⟩,⟨(R u127 Z3256 127),(R (R Z7273 u82 82) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5147,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1548 u90 90),Z5688,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2597 49),(R (R Z6761 u68 68) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3570,(R Z7567 u30 30),Z3570,Z3570⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5256,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),Z5865,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),(R (R Z6877 u68 68) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3854,(R Z7760 u108 108),Z3854,Z3854⟩⟩,⟨⟨Z1082,Z5361,Z1082,Z1082⟩,⟨Z2172,Z6168,Z2172,Z2172⟩,⟨(R u127 Z3050 127),(R Z7140 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4278 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1187 24),Z5394,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2238 u108 108),(R Z6226 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3122 u108 108) u128 128),(R Z7192 u82 82),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4730,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1412,(R Z5518 u90 90),Z1412,Z1412⟩,⟨Z2475,Z6628,Z2475,Z2475⟩,⟨Z3320,(R Z7352 u30 30),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),Z5190,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5747,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2680,(R Z6791 u68 68),Z2680,Z2680⟩,⟨Z3635,Z7627,Z3635,Z3635⟩⟩,⟨⟨Z953,Z5295,Z953,Z953⟩,⟨(R u72 Z2066 72),(R Z5992 u68 68),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R (R Z2910 u88 88) u128 128),Z6973,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,⟨Z3886,Z7807,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4468,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1274,Z5415,Z1274,Z1274⟩,⟨Z2318,Z6310,Z2318,Z2318⟩,⟨Z3175,(R Z7231 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),Z5081,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1470 u30 30),(R Z5562 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2529 113),Z6708,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3424,(R Z7418 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z715,(R Z5210 u87 87),Z715,Z715⟩,⟨(R u36 Z1771 36),(R (R Z5803 u38 38) u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2731 113),(R (R Z6836 u30 30) u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3719,(R Z7680 u108 108),Z3719,Z3719⟩⟩,⟨⟨(R u24 Z982 24),(R Z5321 u87 87),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2134,Z6032,Z2134,Z2134⟩,⟨Z2965,Z7026,Z2965,Z2965⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4542,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1308,(R Z5450 u87 87),Z1308,Z1308⟩,⟨Z2355,(R Z6476 u108 108),Z2355,Z2355⟩,⟨(R Z3224 u128 128),(R (R Z7252 u82 82) u108 108),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R Z510 u90 90),(R Z5109 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1499,(R (R Z5620 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2547 49),(R (R Z6748 u68 68) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3500,(R Z7456 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z751 79),(R Z5232 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1828 36),Z5841,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2792,(R Z6854 u68 68),Z2792,Z2792⟩,⟨Z3794,Z7734,Z3794,Z3794⟩⟩,⟨⟨Z1046,Z5341,Z1046,Z1046⟩,⟨Z2150,(R Z6104 u82 82),Z2150,Z2150⟩,⟨Z3012,Z7104,Z3012,Z3012⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4660,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1376,(R Z5484 u87 87),Z1376,Z1376⟩,⟨(R Z2396 u102 102),Z6556,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3260 127),(R Z7282 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R Z5160 u38 38) u102 102),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨(R Z1552 u90 90),(R (R Z5719 u38 38) u102 102),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2610 49),(R Z6767 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3578,(R Z7573 u108 108),Z3578,Z3578⟩⟩,⟨⟨Z875,Z5261,Z875,Z875⟩,⟨(R Z1919 u102 102),Z5872,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2849 127),(R Z6883 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3861,Z7766,Z3861,Z3861⟩⟩,⟨⟨(R u24 Z1089 24),Z5366,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2182,(R Z6184 u82 82),Z2182,Z2182⟩,⟨(R u127 Z3061 127),(R Z7158 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4408 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1195 24),Z5398,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u36 Z2244 36),Z6242,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3137 63),(R (R Z7197 u82 82) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R Z5059 u90 90),(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u76 Z1428 76),(R Z5534 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2479,(R Z6654 u108 108),Z2479,Z2479⟩,⟨Z3327,Z7359,Z3327,Z3327⟩⟩,⟨⟨(R Z692 u30 30),Z5195,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5752,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2691,(R Z6809 u68 68),Z2691,Z2691⟩,⟨Z3661,Z7643,Z3661,Z3661⟩⟩,⟨⟨(R Z966 u87 87),Z5307,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2087,(R Z6006 u68 68),Z2087,Z2087⟩,⟨(R u49 Z2921 49),(R Z6986 u30 30),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R (R Z4156 u38 38) u102 102),(R Z7843 u108 108),(R (R Z4156 u38 38) u102 102),(R (R Z4156 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4492,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1283 u90 90),(R (R Z5419 u87 87) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2339,Z6340,Z2339,Z2339⟩,⟨(R Z3200 u30 30),(R (R Z7238 u30 30) u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z5087,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1480,(R Z5572 u90 90),Z1480,Z1480⟩,⟨(R u113 Z2533 113),(R Z6721 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R Z7434 u30 30),Z3456,Z3456⟩⟩,⟨⟨(R Z719 u80 80),(R Z5215 u87 87),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1814 u100 100),(R (R Z5808 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6840 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3739,(R (R Z7692 u30 30) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u24 Z987 24),(R Z5326 u87 87),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2138,Z6052,Z2138,Z2138⟩,⟨Z2984,(R (R Z7042 u30 30) u82 82),Z2984,Z2984⟩,Z4201⟩⟩,⟨⟨⟨Z194,(R (R Z4596 u38 38) u102 102),Z194,Z194⟩,⟨(R Z1314 u30 30),(R Z5457 u87 87),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2364,(R Z6512 u30 30),Z2364,Z2364⟩,⟨(R Z3229 u128 128),(R Z7257 u82 82),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R Z536 u12 12),Z5123,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1534,Z5639,Z1534,Z1534⟩,⟨(R u49 Z2551 49),(R (R (R Z6753 u30 30) u68 68) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,(R Z7469 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z755 79),Z5239,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1832 36),Z5848,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2802 u102 102),(R Z6861 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3817,Z7740,Z3817,Z3817⟩⟩,⟨⟨(R Z1071 u87 87),Z5346,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2154,Z6130,Z2154,Z2154⟩,⟨(R Z3016 u90 90),(R Z7127 u30 30),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4250⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4686,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1392,(R Z5491 u87 87),Z1392,Z1392⟩,⟨(R Z2400 u102 102),Z6566,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3265 63),(R (R Z7286 u82 82) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R Z5164 u38 38) u102 102),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5723 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6771 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3591,(R Z7587 u30 30),Z3591,Z3591⟩⟩,⟨⟨Z889,(R (R Z5277 u38 38) u102 102),Z889,Z889⟩,⟨Z1977,(R Z5958 u68 68),Z1977,Z1977⟩,⟨(R u24 Z2874 24),(R (R Z6906 u30 30) u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3868,Z7773,Z3868,Z3868⟩⟩,⟨⟨Z1111,Z5371,Z1111,Z1111⟩,⟨(R Z2186 u108 108),(R (R Z6192 u30 30) u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3071,(R Z7166 u108 108),Z3071,Z3071⟩,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4328 u87 87),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5386 u38 38) u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2192,(R Z6210 u82 82),Z2192,Z2192⟩,⟨Z3097,(R Z7178 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u72 Z285 72),Z4704,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1398,(R Z5503 u87 87),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6590,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7321 u30 30),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z634 15),Z5179,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,Z5732,Z1606,Z1606⟩,⟨(R u113 Z2636 113),(R (R Z6782 u30 30) u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3615,Z7601,Z3615,Z3615⟩⟩,⟨⟨Z936,(R (R Z5282 u38 38) u102 102),Z936,Z936⟩,⟨Z2009,(R Z5970 u68 68),Z2009,Z2009⟩,⟨Z2886,(R (R Z6912 u82 82) u108 108),Z2886,Z2886⟩,⟨Z3878,(R Z7787 u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4436 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R Z1207 u8 8) 24),Z5404,(R u24 (R Z1207 u8 8) 24),(R u24 (R Z1207 u8 8) 24)⟩,⟨(R u36 Z2253 36),(R Z6274 u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3153 127),(R Z7218 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z414 1),Z5069,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1439 76),(R Z5541 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2510 49),(R Z6678 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,Z7368,Z3375,Z3375⟩⟩,⟨⟨(R Z697 u30 30),Z5202,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1737 u38 38),(R (R Z5796 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2698 u100 100),(R Z6817 u68 68),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3684,(R Z7655 u108 108),Z3684,Z3684⟩⟩,⟨⟨Z972,(R (R Z5313 u87 87) u90 90),Z972,Z972⟩,⟨Z2112,(R Z6016 u68 68),Z2112,Z2112⟩,⟨(R u113 Z2947 113),Z6998,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4520 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1291,(R (R Z5428 u87 87) u90 90),Z1291,Z1291⟩,⟨Z2345,Z6420,Z2345,Z2345⟩,⟨Z3211,(R (R Z7245 u30 30) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R Z483 u12 12),(R Z5098 u87 87),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1491,(R Z5581 u90 90),Z1491,Z1491⟩,⟨(R u113 Z2538 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,(R Z7443 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z728 15),(R Z5222 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1821 36),(R (R Z5813 u38 38) u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2753,(R Z6845 u68 68),Z2753,Z2753⟩,⟨Z3761,(R Z7702 u30 30),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z5332 u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2143,Z6080,Z2143,Z2143⟩,⟨Z2992,Z7073,Z2992,Z2992⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4612 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1363,(R (R (R Z5473 u38 38) u87 87) u102 102),Z1363,Z1363⟩,⟨Z2381,(R Z6532 u30 30),Z2381,Z2381⟩,⟨(R u127 Z3253 127),(R Z7264 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5144,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1542,(R (R Z5675 u38 38) u102 102),Z1542,Z1542⟩,⟨(R u113 Z2573 113),(R (R Z6758 u68 68) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3563,(R Z7481 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5249 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1837 36),Z5858,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2814 63),(R (R Z6874 u68 68) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3847,(R Z7754 u108 108),Z3847,Z3847⟩⟩,⟨⟨(R u24 Z1077 24),Z5356,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2169,(R Z6152 u108 108),Z2169,Z2169⟩,⟨(R u63 Z3037 63),Z7134,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4364 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1183 24),Z5390,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2235,(R Z6218 u82 82),Z2235,Z2235⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7186 u82 82),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z320 15),Z4716,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1405,(R Z5508 u87 87),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6612 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),Z7331,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z656 79),Z5187,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5742,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u36 Z2667 36),(R Z6786 u68 68),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3620,(R Z7623 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z941,Z5289,Z941,Z941⟩,⟨Z2038,(R (R Z5986 u30 30) u68 68),Z2038,Z2038⟩,⟨(R Z2906 u128 128),Z6937,(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨Z3882,Z7793,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4454,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1259,Z5412,Z1259,Z1259⟩,⟨Z2295,Z6284,Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R (R Z7227 u30 30) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),Z5075,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1465,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2526 113),(R Z6688 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,Z7394,Z3417,Z3417⟩⟩,⟨⟨Z706,Z5207,Z706,Z706⟩,⟨(R Z1763 u102 102),(R (R Z5800 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2707 49),(R (R Z6830 u30 30) u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3701,(R Z7673 u108 108),Z3701,Z3701⟩⟩,⟨⟨(R u24 Z977 24),(R (R (R Z5318 u38 38) u87 87) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2130,(R Z6024 u68 68),Z2130,Z2130⟩,⟨(R u113 Z2956 113),Z7008,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4530,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1298,(R Z5440 u87 87),Z1298,Z1298⟩,⟨Z2351,Z6440,Z2351,Z2351⟩,⟨Z3221,(R Z7249 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u76 Z496 76),(R Z5102 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1495,Z5604,Z1495,Z1495⟩,⟨(R u49 Z2544 49),(R (R Z6743 u68 68) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,Z7450,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),(R Z5227 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1825 36),Z5833,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2781,(R Z6849 u68 68),Z2781,Z2781⟩,⟨Z3765,(R Z7729 u30 30),Z3765,Z3765⟩⟩,⟨⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z5337 u90 90),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2147,Z6092,Z2147,Z2147⟩,⟨Z3003,Z7098,Z3003,Z3003⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4652,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,(R (R (R Z5478 u38 38) u87 87) u102 102),Z1369,Z1369⟩,⟨Z2390,Z6544,Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R Z7275 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5157 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1549 u90 90),Z5704,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2598 49),(R (R Z6762 u68 68) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,Z7568,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5257,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u38 38),Z5868,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6880 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3858,(R Z7761 u108 108),Z3858,Z3858⟩⟩,⟨⟨Z1083,Z5362,Z1083,Z1083⟩,⟨Z2179,(R Z6170 u82 82),Z2179,Z2179⟩,⟨(R u127 Z3051 127),Z7142,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4280 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4394 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1189 24),Z5395,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2240 u108 108),(R Z6228 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,(R Z7193 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),Z4732,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1416,(R Z5520 u90 90),Z1416,Z1416⟩,⟨Z2476,(R Z6636 u108 108),Z2476,Z2476⟩,⟨Z3322,Z7353,Z3322,Z3322⟩⟩,⟨⟨Z669,Z5192,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5748,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2684,(R Z6792 u68 68),Z2684,Z2684⟩,⟨Z3637,Z7631,Z3637,Z3637⟩⟩,⟨⟨Z963,Z5296,Z963,Z963⟩,⟨(R u72 Z2076 72),(R Z5994 u68 68),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z6977 u108 108),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩,⟨Z4124,(R Z7809 u108 108),Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4470,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1277,Z5416,Z1277,Z1277⟩,⟨Z2326,Z6320,Z2326,Z2326⟩,⟨Z3177,(R (R Z7233 u82 82) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),Z5084,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1471 u30 30),(R Z5563 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2530 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,Z7421,Z3451,Z3451⟩⟩,⟨⟨Z716,(R Z5211 u87 87),Z716,Z716⟩,⟨Z1809,(R (R Z5804 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u113 Z2732 113),(R (R Z6837 u30 30) u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3722,(R Z7681 u108 108),Z3722,Z3722⟩⟩,⟨⟨(R u24 Z983 24),(R Z5323 u87 87),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2135,(R Z6034 u82 82),Z2135,Z2135⟩,⟨Z2977,(R Z7028 u108 108),Z2977,Z2977⟩,(R Z4194 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1309 u30 30),(R Z5453 u87 87),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2358,(R Z6494 u30 30),Z2358,Z2358⟩,⟨(R Z3225 u128 128),(R Z7254 u82 82),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z512,(R Z5111 u90 90),Z512,Z512⟩,⟨Z1528,(R (R Z5621 u38 38) u102 102),Z1528,Z1528⟩,⟨(R u49 Z2548 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3501,Z7458,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z752 79),Z5235,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1829 36),Z5843,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2794,(R Z6855 u68 68),Z2794,Z2794⟩,⟨Z3810,(R Z7736 u108 108),Z3810,Z3810⟩⟩,⟨⟨Z1048,(R (R Z5343 u38 38) u102 102),Z1048,Z1048⟩,⟨Z2151,Z6106,Z2151,Z2151⟩,⟨(R Z3013 u90 90),(R Z7113 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4676,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,(R Z5485 u87 87),Z1381,Z1381⟩,⟨Z2397,Z6558,Z2397,Z2397⟩,⟨(R u127 Z3261 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R (R Z5161 u38 38) u102 102),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1553,(R (R Z5720 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2621 113),(R (R Z6768 u30 30) u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3579,(R Z7578 u30 30),Z3579,Z3579⟩⟩,⟨⟨Z886,Z5264,Z886,Z886⟩,⟨(R Z1920 u102 102),Z5915,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2855 u87 87),Z6892,(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3863,Z7767,Z3863,Z3863⟩⟩,⟨⟨(R u24 Z1092 24),Z5367,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2183 u108 108),(R Z6186 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3062 127),Z7159,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4412 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1197 24),Z5399,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2245,Z6246,Z2245,Z2245⟩,⟨(R u63 Z3139 63),(R Z7199 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5060,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1429,(R Z5536 u90 90),Z1429,Z1429⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6664,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3352,Z7360,Z3352,Z3352⟩⟩,⟨⟨Z693,Z5197,Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5789 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u100 100),(R (R Z6813 u68 68) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3665,Z7646,Z3665,Z3665⟩⟩,⟨⟨Z967,Z5308,Z967,Z967⟩,⟨Z2096,(R Z6008 u68 68),Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R Z6989 u30 30),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z4162,(R Z7845 u108 108),Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4498,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1285 u90 90),(R (R Z5420 u87 87) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2341,Z6344,Z2341,Z2341⟩,⟨(R Z3201 u30 30),(R (R Z7240 u30 30) u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z459,(R (R Z5088 u87 87) u90 90),Z459,Z459⟩,⟨Z1481,(R Z5573 u90 90),Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R Z6722 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R Z7437 u30 30),Z3458,Z3458⟩⟩,⟨⟨(R Z720 u80 80),(R Z5218 u87 87),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1815 u100 100),(R (R Z5809 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6841 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3756,(R Z7694 u30 30),Z3756,Z3756⟩⟩,⟨⟨(R u24 Z988 24),(R Z5327 u90 90),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2139,(R Z6060 u30 30),Z2139,Z2139⟩,⟨Z2986,(R Z7043 u82 82),Z2986,Z2986⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4600 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R Z5460 u87 87),Z1341,Z1341⟩,⟨Z2367,(R (R Z6514 u30 30) u108 108),Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R (R Z7260 u82 82) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5136,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1535,Z5648,Z1535,Z1535⟩,⟨(R u113 Z2568 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3536,Z7471,Z3536,Z3536⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z5243,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R u36 Z1833 36),Z5852,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2803 u102 102),(R (R Z6864 u68 68) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3823,(R Z7743 u108 108),Z3823,Z3823⟩⟩,⟨⟨(R Z1072 u87 87),Z5348,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2155,Z6132,Z2155,Z2155⟩,⟨(R Z3017 u90 90),Z7128,(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4254 u87 87)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4688,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1393,(R Z5495 u87 87),Z1393,Z1393⟩,⟨Z2401,Z6568,Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z7287 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,Z5168,Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5724 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6774 u68 68) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3593,Z7588,Z3593,Z3593⟩⟩,⟨⟨Z917,(R (R Z5278 u38 38) u102 102),Z917,Z917⟩,⟨Z2001,(R (R Z5962 u68 68) u82 82),Z2001,Z2001⟩,⟨(R u24 Z2875 24),(R Z6907 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3873,Z7775,Z3873,Z3873⟩⟩,⟨⟨Z1112,(R (R Z5382 u38 38) u102 102),Z1112,Z1112⟩,⟨Z2187,(R Z6194 u82 82),Z2187,Z2187⟩,⟨Z3093,Z7171,Z3093,Z3093⟩,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4334 u38 38) u87 87) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5387 u38 38) u102 102),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2212,(R Z6212 u82 82),Z2212,Z2212⟩,⟨Z3101,(R (R Z7183 u82 82) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u72 Z287 72),Z4708,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1399,(R Z5504 u87 87),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6592,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),Z7322,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z646 79),Z5180,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u24 Z1623 24),Z5735,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2647,(R Z6783 u68 68),Z2647,Z2647⟩,⟨Z3616,Z7602,Z3616,Z3616⟩⟩,⟨⟨Z937,(R (R Z5283 u38 38) u102 102),Z937,Z937⟩,⟨Z2029,(R Z5978 u68 68),Z2029,Z2029⟩,⟨Z2888,(R Z6914 u82 82),Z2888,Z2888⟩,⟨Z3879,(R Z7788 u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,Z5405,Z1235,Z1235⟩,⟨Z2254,(R Z6276 u108 108),Z2254,Z2254⟩,⟨(R u127 Z3154 127),(R Z7221 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z415 1),Z5070,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1440 76),(R (R (R Z5552 u38 38) u90 90) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2514 49),(R Z6680 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3376,(R Z7378 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z702,Z5204,Z702,Z702⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5797 u38 38) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2699 u100 100),(R (R Z6824 u68 68) u108 108),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3686,(R Z7662 u108 108),Z3686,Z3686⟩⟩,⟨⟨Z973,(R Z5314 u87 87),Z973,Z973⟩,⟨Z2116,(R Z6018 u68 68),Z2116,Z2116⟩,⟨(R u113 Z2952 113),Z6999,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4174⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4522,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1292,(R (R Z5430 u87 87) u90 90),Z1292,Z1292⟩,⟨Z2347,Z6428,Z2347,Z2347⟩,⟨Z3212,(R (R Z7246 u30 30) u82 82),Z3212,Z3212⟩⟩,⟨⟨Z484,(R Z5099 u87 87),Z484,Z484⟩,⟨Z1492,(R Z5583 u90 90),Z1492,Z1492⟩,⟨(R u113 Z2540 113),(R Z6735 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,Z7444,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z731 15),(R Z5223 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1822 36),(R (R Z5816 u38 38) u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2775,(R Z6846 u68 68),Z2775,Z2775⟩,⟨Z3762,(R (R Z7724 u30 30) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5333 u90 90),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2144,(R Z6082 u108 108),Z2144,Z2144⟩,⟨Z2994,Z7076,Z2994,Z2994⟩,(R (R Z4218 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4616 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1364,(R (R (R Z5475 u38 38) u87 87) u102 102),Z1364,Z1364⟩,⟨Z2384,Z6534,Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R Z7266 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5145,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1546,(R (R Z5676 u38 38) u102 102),Z1546,Z1546⟩,⟨(R u113 Z2575 113),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3564,(R Z7482 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5250,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1838 36),Z5860,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2815 63),(R (R Z6875 u68 68) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3848,Z7755,Z3848,Z3848⟩⟩,⟨⟨(R u24 Z1079 24),Z5359,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2170,Z6160,Z2170,Z2170⟩,⟨(R u127 Z3045 127),Z7136,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4378 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1184 24),Z5391,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2236 u108 108),(R Z6222 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3119 u128 128),(R Z7189 u82 82),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4718,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1407,(R Z5510 u90 90),Z1407,Z1407⟩,⟨Z2454,Z6620,Z2454,Z2454⟩,⟨Z3317,(R Z7338 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z657 79),Z5188,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5743,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2669,(R (R Z6788 u68 68) u108 108),Z2669,Z2669⟩,⟨Z3632,(R Z7624 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z951,Z5292,Z951,Z951⟩,⟨(R u36 Z2047 36),(R (R Z5988 u30 30) u68 68),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2907 u88 88) u128 128),Z6943,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,⟨Z3884,Z7794,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4456,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1260,Z5413,Z1260,Z1260⟩,⟨Z2300,Z6286,Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R Z7228 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),Z5076,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1468 u30 30),(R (R (R Z5557 u38 38) u90 90) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2527 113),Z6692,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,Z7396,Z3418,Z3418⟩⟩,⟨⟨Z707,(R (R Z5208 u87 87) u90 90),Z707,Z707⟩,⟨Z1765,(R (R Z5801 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R (R Z6831 u30 30) u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3703,(R Z7678 u108 108),Z3703,Z3703⟩⟩,⟨⟨Z978,(R Z5319 u87 87),Z978,Z978⟩,⟨Z2131,(R Z6026 u68 68),Z2131,Z2131⟩,⟨(R u113 Z2958 113),(R Z7017 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4532,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1302,(R Z5442 u87 87),Z1302,Z1302⟩,⟨Z2352,Z6448,Z2352,Z2352⟩,⟨Z3222,(R Z7250 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u76 Z498 76),(R Z5104 u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1496,Z5606,Z1496,Z1496⟩,⟨(R u49 Z2545 49),(R Z6745 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,Z7451,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z749 79),(R Z5229 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1826 36),Z5837,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2783,(R (R Z6851 u68 68) u108 108),Z2783,Z2783⟩,⟨Z3767,(R Z7730 u30 30),Z3767,Z3767⟩⟩,⟨⟨Z1025,(R Z5339 u90 90),Z1025,Z1025⟩,⟨Z2148,Z6096,Z2148,Z2148⟩,⟨Z3005,Z7101,Z3005,Z3005⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4654,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1371,(R (R (R Z5479 u38 38) u87 87) u102 102),Z1371,Z1371⟩,⟨Z2393,Z6546,Z2393,Z2393⟩,⟨(R u127 Z3258 127),(R Z7276 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5158 u38 38) u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1550,(R (R Z5717 u38 38) u102 102),Z1550,Z1550⟩,⟨(R u49 Z2607 49),(R (R Z6763 u68 68) u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3574,Z7569,Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5259 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z5869,Z1911,Z1911⟩,⟨(R u127 Z2840 127),(R Z6881 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3859,(R Z7762 u108 108),Z3859,Z3859⟩⟩,⟨⟨Z1086,(R (R Z5364 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2180,(R Z6174 u82 82),Z2180,Z2180⟩,⟨(R u127 Z3056 127),Z7144,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4400 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1191 24),Z5396,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2241,(R Z6230 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z7195 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u72 Z383 72),Z5057,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1425,(R Z5528 u90 90),Z1425,Z1425⟩,⟨Z2477,Z6640,Z2477,Z2477⟩,⟨Z3324,Z7356,Z3324,Z3324⟩⟩,⟨⟨Z671,(R Z5193 u87 87),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5749,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2686,(R (R Z6807 u30 30) u68 68),Z2686,Z2686⟩,⟨Z3639,(R (R Z7638 u30 30) u108 108),Z3639,Z3639⟩⟩,⟨⟨(R Z964 u87 87),Z5299,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5996 u68 68),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2912,(R Z6982 u30 30),Z2912,Z2912⟩,⟨(R Z4134 u90 90),(R Z7824 u108 108),(R Z4134 u90 90),(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4478 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1280,Z5417,Z1280,Z1280⟩,⟨Z2330,Z6328,Z2330,Z2330⟩,⟨Z3194,(R Z7235 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),Z5085,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,(R Z5566 u90 90),Z1478,Z1478⟩,⟨(R u113 Z2531 113),(R Z6716 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,Z7425,Z3452,Z3452⟩⟩,⟨⟨Z717,(R (R (R Z5213 u38 38) u87 87) u102 102),Z717,Z717⟩,⟨(R Z1812 u100 100),(R (R Z5806 u38 38) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2733 113),(R (R Z6838 u30 30) u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3724,(R Z7688 u30 30),Z3724,Z3724⟩⟩,⟨⟨Z984,(R Z5324 u87 87),Z984,Z984⟩,⟨Z2136,(R Z6036 u82 82),Z2136,Z2136⟩,⟨Z2978,(R Z7029 u108 108),Z2978,Z2978⟩,(R Z4198 u90 90)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4550,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1310 u30 30),(R (R (R Z5455 u38 38) u87 87) u102 102),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2360,(R Z6496 u30 30),Z2360,Z2360⟩,⟨(R Z3226 u128 128),(R Z7255 u82 82),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u15 Z529 15),Z5116,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1529,(R (R Z5624 u38 38) u102 102),Z1529,Z1529⟩,⟨(R u49 Z2549 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,Z7459,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z753 79),Z5236,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1830 36),Z5845,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2800 u102 102),(R (R Z6858 u68 68) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3813,Z7738,Z3813,Z3813⟩⟩,⟨⟨Z1058,Z5344,Z1058,Z1058⟩,⟨Z2152,Z6120,Z2152,Z2152⟩,⟨(R Z3014 u90 90),(R Z7122 u30 30),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4678,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1388,(R Z5487 u87 87),Z1388,Z1388⟩,⟨(R Z2398 u102 102),Z6560,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3262 127),(R (R Z7284 u82 82) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z5162 u38 38) u102 102),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5721 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6769 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3585,(R (R Z7583 u30 30) u108 108),Z3585,Z3585⟩⟩,⟨⟨Z887,Z5265,Z887,Z887⟩,⟨(R Z1922 u102 102),(R Z5954 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,Z6895,Z2859,Z2859⟩,⟨Z3864,Z7768,Z3864,Z3864⟩⟩,⟨⟨Z1095,Z5369,Z1095,Z1095⟩,⟨(R Z2184 u108 108),(R Z6188 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3063 127),Z7162,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4418 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1200 24),Z5400,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u36 Z2247 36),(R Z6250 u30 30),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3140 63),(R Z7200 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z5061,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨(R u76 Z1430 76),(R Z5537 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6668,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3357,Z7362,Z3357,Z3357⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5199 u38 38) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5790 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2695,(R Z6814 u68 68),Z2695,Z2695⟩,⟨Z3670,(R Z7647 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R Z969 u87 87),Z5309,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2107,(R (R Z6010 u68 68) u108 108),Z2107,Z2107⟩,⟨(R u113 Z2940 113),(R Z6990 u30 30),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z4164,(R Z7846 u108 108),Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4500,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1286 u90 90),(R (R (R (R Z5422 u38 38) u87 87) u90 90) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2342,(R Z6408 u30 30),Z2342,Z2342⟩,⟨Z3208,(R (R Z7241 u30 30) u82 82),Z3208,Z3208⟩⟩,⟨⟨Z478,(R Z5090 u87 87),Z478,Z478⟩,⟨Z1482,(R Z5574 u90 90),Z1482,Z1482⟩,⟨(R u113 Z2535 113),(R (R Z6726 u68 68) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R (R Z7439 u30 30) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R Z721 u80 80),(R Z5219 u87 87),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1817,(R (R Z5810 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z6842 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3758,(R Z7695 u30 30),Z3758,Z3758⟩⟩,⟨⟨(R u24 Z989 24),(R Z5328 u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2140,Z6062,Z2140,Z2140⟩,⟨Z2987,(R Z7044 u82 82),Z2987,Z2987⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4604 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,(R Z5461 u87 87),Z1343,Z1343⟩,⟨Z2375,(R (R Z6516 u30 30) u108 108),Z2375,Z2375⟩,⟨(R u63 Z3233 63),(R Z7261 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5139 u38 38) u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1536,Z5649,Z1536,Z1536⟩,⟨(R u113 Z2569 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3545,Z7472,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z761 15),Z5244,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1834 36),Z5853,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2804 u102 102),(R Z6866 u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3828,Z7745,Z3828,Z3828⟩⟩,⟨⟨Z1074,Z5349,Z1074,Z1074⟩,⟨Z2156,Z6140,Z2156,Z2156⟩,⟨Z3018,Z7131,Z3018,Z3018⟩,(R Z4256 u87 87)⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4692,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1394,(R Z5496 u87 87),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6582 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7290 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z621 15),Z5170,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5728,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6775 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R Z7592 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z922,(R (R Z5279 u38 38) u102 102),Z922,Z922⟩,⟨Z2002,(R (R Z5964 u68 68) u82 82),Z2002,Z2002⟩,⟨(R u24 Z2877 24),(R Z6908 u82 82),(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3874,(R Z7777 u108 108),Z3874,Z3874⟩⟩,⟨⟨Z1122,(R (R Z5383 u38 38) u102 102),Z1122,Z1122⟩,⟨(R Z2188 u108 108),(R Z6196 u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3094,(R Z7173 u82 82),Z3094,Z3094⟩,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4336 u38 38) u87 87) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1130 24),(R (R Z5388 u38 38) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2214,(R (R Z6214 u82 82) u108 108),Z2214,Z2214⟩,⟨Z3106,(R Z7184 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R Z298 u102 102),Z4712,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1401,(R Z5505 u87 87),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6600,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),Z7325,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z647 79),Z5181,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1629 u30 30),Z5739,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u36 Z2664 36),(R Z6784 u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3618,Z7604,Z3618,Z3618⟩⟩,⟨⟨Z938,(R (R Z5284 u38 38) u102 102),Z938,Z938⟩,⟨Z2030,(R Z5980 u68 68),Z2030,Z2030⟩,⟨Z2891,(R Z6915 u82 82),Z2891,Z2891⟩,⟨Z3880,(R Z7789 u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4448,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1236,Z5406,Z1236,Z1236⟩,⟨(R u36 Z2256 36),Z6278,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3162 127),(R (R Z7222 u82 82) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5073 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1442 u90 90),(R (R (R Z5553 u38 38) u90 90) u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2524 49),(R Z6682 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R Z7388 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z704,Z5205,Z704,Z704⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5798 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2700,(R Z6826 u68 68),Z2700,Z2700⟩,⟨Z3688,(R Z7668 u108 108),Z3688,Z3688⟩⟩,⟨⟨Z974,(R Z5315 u87 87),Z974,Z974⟩,⟨Z2121,(R Z6020 u68 68),Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z7006,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4524,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1296,(R (R (R Z5434 u38 38) u87 87) u102 102),Z1296,Z1296⟩,⟨Z2348,(R Z6430 u108 108),Z2348,Z2348⟩,⟨Z3213,(R (R Z7247 u30 30) u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u76 Z486 76),(R Z5100 u87 87),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1493,(R Z5585 u90 90),Z1493,Z1493⟩,⟨Z2541,(R Z6738 u68 68),Z2541,Z2541⟩,⟨Z3491,Z7446,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z741 15),(R Z5224 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1823 36),Z5821,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2776 u38 38),(R Z6847 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3763,(R (R Z7725 u30 30) u108 108),Z3763,Z3763⟩⟩,⟨⟨(R (R Z1020 u68 68) u82 82),(R Z5334 u90 90),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z2145,(R Z6084 u108 108),Z2145,Z2145⟩,⟨Z2997,(R Z7096 u30 30),Z2997,Z2997⟩,(R (R Z4220 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4620 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1366,(R (R (R Z5476 u38 38) u87 87) u102 102),Z1366,Z1366⟩,⟨Z2386,Z6536,Z2386,Z2386⟩,⟨(R u127 Z3255 127),(R (R Z7267 u82 82) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5146,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1547 u90 90),(R (R Z5679 u38 38) u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2593 u82 82),(R (R Z6760 u68 68) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3566,Z7486,Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5255,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5864,Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R (R Z6876 u68 68) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3849,Z7758,Z3849,Z3849⟩⟩,⟨⟨(R u24 Z1080 24),Z5360,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2171,Z6164,Z2171,Z2171⟩,⟨(R u127 Z3049 127),Z7137,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4386 u38 38) u90 90) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1186 24),Z5393,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2237 u108 108),(R Z6224 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z7191 u30 30) u82 82),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4720,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1409,(R Z5517 u90 90),Z1409,Z1409⟩,⟨Z2465,Z6624,Z2465,Z2465⟩,⟨Z3318,(R Z7343 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),Z5189,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,Z5746,Z1659,Z1659⟩,⟨Z2678,(R Z6790 u68 68),Z2678,Z2678⟩,⟨Z3633,(R Z7626 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z952,Z5294,Z952,Z952⟩,⟨(R u72 Z2065 72),(R Z5990 u68 68),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R (R Z2909 u88 88) u128 128),Z6944,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,⟨Z3885,Z7795,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4464,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1273,Z5414,Z1273,Z1273⟩,⟨Z2303,Z6290,Z2303,Z2303⟩,⟨(R u127 Z3166 127),(R Z7229 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5079 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5558 u38 38) u90 90) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2528 113),Z6704,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R Z7412 u30 30),Z3420,Z3420⟩⟩,⟨⟨Z714,(R Z5209 u87 87),Z714,Z714⟩,⟨(R u36 Z1770 36),(R (R Z5802 u38 38) u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2727 113),(R (R (R Z6834 u30 30) u68 68) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3704,(R Z7679 u108 108),Z3704,Z3704⟩⟩,⟨⟨(R u24 Z981 24),(R Z5320 u87 87),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2133,(R Z6028 u68 68),Z2133,Z2133⟩,⟨Z2961,Z7020,Z2961,Z2961⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4538,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1303,(R (R (R Z5445 u38 38) u87 87) u102 102),Z1303,Z1303⟩,⟨Z2354,(R Z6474 u108 108),Z2354,Z2354⟩,⟨Z3223,(R Z7251 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1497,Z5607,Z1497,Z1497⟩,⟨(R u49 Z2546 49),(R Z6747 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,Z7453,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z750 79),(R Z5231 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1827 36),Z5839,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2790,(R Z6853 u68 68),Z2790,Z2790⟩,⟨Z3773,Z7733,Z3773,Z3773⟩⟩,⟨⟨Z1045,Z5340,Z1045,Z1045⟩,⟨Z2149,(R Z6102 u82 82),Z2149,Z2149⟩,⟨Z3008,(R Z7102 u108 108),Z3008,Z3008⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4658,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,(R (R (R Z5480 u38 38) u87 87) u102 102),Z1375,Z1375⟩,⟨(R Z2395 u102 102),(R Z6552 u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3259 127),(R Z7281 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R Z5159 u38 38) u102 102),(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R Z1551 u90 90),(R (R Z5718 u38 38) u102 102),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2609 49),(R Z6766 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3575,Z7572,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5260,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),Z5871,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6882 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3860,Z7765,Z3860,Z3860⟩⟩,⟨⟨(R u24 Z1088 24),Z5365,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2181,(R Z6176 u82 82),Z2181,Z2181⟩,⟨(R u127 Z3057 127),Z7146,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4406 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1193 24),Z5397,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2243,(R Z6232 u82 82),Z2243,Z2243⟩,⟨(R u63 Z3128 63),(R Z7196 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R Z5058 u87 87),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨(R u76 Z1426 76),(R (R (R Z5533 u38 38) u90 90) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2478,Z6644,Z2478,Z2478⟩,⟨Z3326,(R Z7357 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z689,(R Z5194 u90 90),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5750,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2688,(R Z6808 u68 68),Z2688,Z2688⟩,⟨Z3641,(R Z7642 u30 30),Z3641,Z3641⟩⟩,⟨⟨(R Z965 u87 87),Z5301,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z2083,(R Z6004 u68 68),Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R Z6983 u30 30),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z4140,(R Z7836 u108 108),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4480 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1282 u90 90),(R (R Z5418 u87 87) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2331,(R Z6330 u108 108),Z2331,Z2331⟩,⟨(R Z3199 u30 30),(R Z7236 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),Z5086,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1479,(R Z5568 u90 90),Z1479,Z1479⟩,⟨(R u113 Z2532 113),(R (R Z6720 u30 30) u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3454,(R Z7429 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R Z718 u80 80),(R Z5214 u87 87),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1813 u100 100),(R (R Z5807 u38 38) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6839 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3735,(R Z7691 u30 30),Z3735,Z3735⟩⟩,⟨⟨Z986,(R Z5325 u87 87),Z986,Z986⟩,⟨Z2137,Z6044,Z2137,Z2137⟩,⟨Z2981,Z7034,Z2981,Z2981⟩,(R Z4200 u90 90)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4592 u38 38) u102 102),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1311 u30 30),(R Z5456 u87 87),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2361,(R Z6504 u30 30),Z2361,Z2361⟩,⟨(R Z3227 u128 128),(R Z7256 u82 82),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5118 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1530,Z5636,Z1530,Z1530⟩,⟨(R u49 Z2550 49),(R (R Z6752 u68 68) u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3519,Z7460,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5238 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1831 36),Z5846,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2801,(R Z6860 u68 68),Z2801,Z2801⟩,⟨Z3816,Z7739,Z3816,Z3816⟩⟩,⟨⟨(R Z1070 u87 87),Z5345,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2153,(R Z6128 u30 30),Z2153,Z2153⟩,⟨(R Z3015 u90 90),(R (R Z7123 u30 30) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4248⟩⟩,⟨⟨⟨Z247,Z4680,Z247,Z247⟩,⟨Z1390,(R Z5489 u87 87),Z1390,Z1390⟩,⟨(R Z2399 u102 102),Z6562,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z7285 u82 82) u108 108),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R Z5163 u38 38) u102 102),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5722 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6770 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3589,(R Z7584 u30 30),Z3589,Z3589⟩⟩,⟨⟨Z888,Z5266,Z888,Z888⟩,⟨Z1923,(R Z5956 u68 68),Z1923,Z1923⟩,⟨(R u24 Z2872 24),(R Z6902 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3866,(R Z7771 u108 108),Z3866,Z3866⟩⟩,⟨⟨Z1110,Z5370,Z1110,Z1110⟩,⟨(R Z2185 u108 108),(R (R Z6190 u30 30) u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3068,(R Z7164 u108 108),Z3068,Z3068⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4426,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R Z1203 u8 8) 24),Z5401,(R u24 (R Z1203 u8 8) 24),(R u24 (R Z1203 u8 8) 24)⟩,⟨Z2248,Z6254,Z2248,Z2248⟩,⟨(R u127 Z3151 127),(R (R Z7216 u30 30) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),Z5062,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨(R u76 Z1437 76),(R Z5538 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6672,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3372,(R Z7365 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z695 u30 30),Z5200,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5791 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2696 u100 100),(R Z6815 u68 68),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3680,Z7652,Z3680,Z3680⟩⟩,⟨⟨Z970,Z5310,Z970,Z970⟩,⟨Z2108,(R (R Z6012 u68 68) u108 108),Z2108,Z2108⟩,⟨(R u113 Z2943 113),(R Z6991 u30 30),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z4168,(R Z7847 u108 108),Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4508,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1287,(R (R Z5423 u87 87) u90 90),Z1287,Z1287⟩,⟨Z2343,Z6410,Z2343,Z2343⟩,⟨Z3209,(R (R (R Z7243 u30 30) u82 82) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z480 u12 12),(R Z5091 u87 87),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1483,(R Z5576 u90 90),Z1483,Z1483⟩,⟨(R u113 Z2536 113),(R Z6728 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R Z7441 u30 30),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z726 15),(R Z5220 u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1819 36),(R (R Z5811 u38 38) u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2745 113),(R (R Z6843 u68 68) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3759,(R Z7696 u30 30),Z3759,Z3759⟩⟩,⟨⟨Z1005,(R Z5329 u90 90),Z1005,Z1005⟩,⟨Z2141,Z6064,Z2141,Z2141⟩,⟨Z2989,(R (R Z7048 u82 82) u108 108),Z2989,Z2989⟩,Z4204⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4606 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1355,(R Z5462 u87 87),Z1355,Z1355⟩,⟨Z2377,(R Z6518 u30 30),Z2377,Z2377⟩,⟨(R u63 Z3237 63),(R Z7262 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5140,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1540,Z5658,Z1540,Z1540⟩,⟨(R u113 Z2570 113),(R (R Z6756 u68 68) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3547,Z7478,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z762 15),Z5245,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1835 36),Z5854,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2805 u102 102),(R (R Z6869 u68 68) u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3829,(R Z7749 u108 108),Z3829,Z3829⟩⟩,⟨⟨(R Z1075 u87 87),Z5350,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2167,Z6148,Z2167,Z2167⟩,⟨(R u63 Z3024 63),(R Z7132 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4694,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1395,(R Z5497 u87 87),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6584 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7291 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5174,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5730,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6776 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3613,Z7596,Z3613,Z3613⟩⟩,⟨⟨Z934,(R (R Z5280 u38 38) u102 102),Z934,Z934⟩,⟨Z2004,(R Z5966 u68 68),Z2004,Z2004⟩,⟨(R u24 Z2878 24),(R Z6910 u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3875,Z7779,Z3875,Z3875⟩⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R (R Z5384 u38 38) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2189,(R Z6202 u82 82),Z2189,Z2189⟩,⟨Z3095,(R Z7176 u82 82),Z3095,Z3095⟩,(R (R Z4316 u87 87) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25237 ok25237)

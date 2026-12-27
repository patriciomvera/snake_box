import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s38601 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 108863999754296) (lf 90117)) (node (lf 516119) (lf 1080971125167358006) (lf 516119) (lf 516119)) (node (lf 118210990497927) (lf 1117010363385823272) (lf 118210990497927) (lf 118210990497927)) (node (lf 106390194929471084095537232) (lf 108860778528776) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 79791760605869319544422404) (lf 3539287) (lf 118760812511306) (lf 79791760605869319544422404)) (node (lf 1333096278779019300) (lf 810727101253877776) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 59928551661581) (lf 136354072559706) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 972854491232206860) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187857) (lf 878300893047848976) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 12482723864) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973254165) (lf 9150666047623862812768) (lf 5973254165) (lf 5973254165)) (node (lf 9150697582724241866934) (lf 6936741473815424745508) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054252200188107210772) (lf 112163272884264) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 7527082315773431414812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 630578721870413832) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 909818389160558630) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597579) (lf 3424565) (lf 12617023548) (lf 1597579)) (node (lf 2214797329) (lf 1117002669690388552) (lf 2214797329) (lf 2214797329)) (node (lf 44535120437257) (lf 113261777895476) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892581) (lf 990866692060708872) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3309923) (lf 14093746258) (lf 9597722763)) (node (lf 25841409253391) (lf 131951059927056) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 7527172400960118521908) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358860) (lf 90169885884436) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1543675923) (lf 13086556184) (lf 1543675923) (lf 1543675923)) (node (lf 846777897163456660) (lf 1080962874132037656) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311441649815) (lf 14966489108) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615723) (lf 846766895268331556) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627475) (lf 13087719478) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 9298140883638609985564) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 7453223270889304653832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105585) (lf 97867943788586) (lf 2105585) (lf 2105585)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 111056043720772) (lf 10000343173)) (node (lf 1400995) (lf 1135020368882270286) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 138550679928886) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1876069) (lf 6567788564747913576460) (lf 1876069) (lf 1876069))) (node (node (lf 9887797105876965343236) (lf 3375481) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1974447) (lf 8265042144118633463824) (lf 1974447) (lf 1974447)) (node (lf 53331750412305) (lf 8043618185729653817398) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323242064) (lf 945837291111743508) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 29139004497941) (lf 123158389325848) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 1117004865827602456) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 1004421477447696454) (lf 53332287348809) (lf 53332287348809)) (node (lf 68726792364093) (lf 909817291930681380) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 16107724912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429913244) (lf 900815587817930792) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 53332555702301) (lf 6789167505832317108232) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293453) (lf 120957688315946) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 14764703812) (lf 13355835527)) (node (lf 25841275035655) (lf 702640708586242064) (lf 25841275035655) (lf 25841275035655)) (node (lf 59928820162635) (lf 119860458373196) (lf 59928820162635) (lf 59928820162635)) (node (lf 16712081639) (lf 101164465455116) (lf 16712081639) (lf 16712081639))) (node (node (lf 918820095555379332) (lf 3359103) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816619585683) (lf 900805692213133336) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 8265069198701746569292) (lf 1728595) (lf 1728595)) (node (lf 1126035163082014898) (lf 8117513229723985657876) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5838921751) (lf 963877533110681628) (lf 5838921751) (lf 5838921751)) (node (lf 66524279021593) (lf 1080949679992406044) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709622509769) (lf 14966997074) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056879) (lf 6789203551122010554406) (lf 1056879) (lf 1056879))) (node (node (lf 121506572181645) (lf 918833290969448500) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 918844280247222312) (lf 1663171) (lf 1663171)) (node (lf 1135030266232520908) (lf 828737105475076104) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3391773) (lf 11946033202) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 111063023042616) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 927848738104918074) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 1117024657037197352) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 106390194929471083827036192) (lf 111059801817096) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 79174032212100) (lf 3473755) (lf 972892974139195472) (lf 79174032212100)) (node (lf 58827831894059) (lf 927820693310341136) (lf 58827831894059) (lf 58827831894059)) (node (lf 120960038027404) (lf 138553498501216) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943819) (lf 7969939272735994298380) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035172900632860393480) (lf 918841536031588368) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101716973740181) (lf 14362001432) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531274456746983444) (lf 14966390792) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 13872528070710259286072) (lf 6936777502612443775012) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1269787) (lf 119859854393384) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 7527091322972686172188) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439131) (lf 666607516205088776) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067553) (lf 891803991053746214) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1089541) (lf 3506487) (lf 990895278289190972) (lf 1089541)) (node (lf 1319069) (lf 963882483530252364) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039095304) (lf 131953475846196) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1876131) (lf 6789068428839538032652) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3309933) (lf 14764834908) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 6862999522521609830416) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 999912930287337614) (lf 7600977391653600460852) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449731119) (lf 765693305882492948) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570453523) (lf 107214463729688) (lf 5570453523) (lf 5570453523)) (node (lf 30239992635415) (lf 927841584031383576) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 14966620196) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599027) (lf 891802890871013412) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 13423370312) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 12080021544) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057755) (lf 738665112927502344) (lf 68725987057755) (lf 68725987057755)) (node (lf 3219847) (lf 7969822195638356869162) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 13556596804) (lf 11074183301)) (node (lf 55528894308389) (lf 1117010368419266646) (lf 55528894308389) (lf 55528894308389)) (node (lf 113813212455051) (lf 123157785346106) (lf 113813212455051) (lf 113813212455051)) (node (lf 1876133) (lf 7453232280287582666764) (lf 1876133) (lf 1876133))) (node (node (lf 86321394720907) (lf 3473785) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 8265060158517142978576) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 7600977402648716738632) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657395039200723024) (lf 9932668948) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 83417800140907063963435012) (lf 107212853018652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986675685179542) (lf 1008923970718318616) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 48934106505241) (lf 122609103372362) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852675792889672121417788) (lf 90167201890340) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186389) (lf 16913031292) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548473) (lf 900818886352863272) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 7969759126551875895304) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 101167015591986) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 990900775847329862) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 918813493921251344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 138552156323916) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175112393) (lf 891789696731480076) (lf 16175112393) (lf 16175112393))) (node (node (lf 3154239499) (lf 3473791) (lf 3154239499) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 327704) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 981902380672499858) (lf 8265123241897275113548) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 118757188632596) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 1116999920441557020) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297269) (lf 102265050841116) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454570696) (lf 14967079004) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 974959) (lf 97867675353126) (lf 974959) (lf 974959))) (node (node (lf 8117288054694580748428) (lf 981891933230809140) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5167947781) (lf 1117002666804314152) (lf 5167947781) (lf 5167947781)) (node (lf 1135028616763637916) (lf 8117414143935113560072) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3522845) (lf 11946262578) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 12348686392) (lf 1335429)) (node (lf 1826971) (lf 1080971125435793466) (lf 1826971) (lf 1826971)) (node (lf 1646665) (lf 112161863598126) (lf 1646665) (lf 1646665)) (node (lf 9445746397716005191840) (lf 74774039101448) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 109960827576454) (lf 3375457) (lf 118754504278096) (lf 109960827576454)) (node (lf 102816082649227) (lf 100065222246416) (lf 102816082649227) (lf 102816082649227)) (node (lf 14765629580) (lf 7527082325669036064814) (lf 14765629580) (lf 14765629580)) (node (lf 15772246187) (lf 118756651761676) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389081661512712200) (lf 981891930814890000) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 103916265447573) (lf 16643981336) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 14966423564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130777) (lf 828752495953510436) (lf 16712130777) (lf 16712130777))) (node (node (lf 6107144219) (lf 136352529055784) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 8043699236229295472668) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855819) (lf 7969660047360073564168) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050873) (lf 972868784883367974) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 8117540273311982485564) (lf 4630585349)) (node (lf 1843361) (lf 1117004870861127756) (lf 1843361) (lf 1843361)) (node (lf 13490512009) (lf 109963377180726) (lf 13490512009) (lf 13490512009)) (node (lf 1892515) (lf 7969660049559096819724) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3408241) (lf 13624500363) (lf 13624500363)) (node (lf 11745452175) (lf 7896017190651223769104) (lf 11745452175) (lf 11745452175)) (node (lf 44535523156041) (lf 8855355988668131672116) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194287) (lf 7969795161945964691476) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 109964249595928) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 927851479636181016) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 14966734898) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 972867685371641892) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537051025421) (lf 13826023502) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091067) (lf 13690830888) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 6789149491433807593480) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 93463857627178) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 7248412740) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 1117012567442522202) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478226456770) (lf 113263120072776) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2023655) (lf 93467883945996) (lf 2023655) (lf 2023655))) (node (node (lf 112709673787525) (lf 3219847) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 9150512881256066826256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192777) (lf 8855355999663247949896) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990771) (lf 7748542319452104507412) (lf 1990771) (lf 1990771))) (node (node (lf 85771907383428) (lf 13087506460) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772813337) (lf 1117015860944044056) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288921) (lf 118753631862864) (lf 6510288921) (lf 6510288921)) (node (lf 140754468946140) (lf 115459727441956) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 121508719730843) (lf 927848737299611694) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105529) (lf 1008905279020367912) (lf 2105529) (lf 2105529)) (node (lf 123709890977949) (lf 7969795155348894924808) (lf 123709890977949) (lf 123709890977949)) (node (lf 3227925) (lf 97861904138290) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40133852209157) (lf 3391829) (lf 120959567364166) (lf 40133852209157)) (node (lf 1035927981531652258) (lf 702640709391581200) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132727140421) (lf 131955220676686) (lf 51132727140421) (lf 51132727140421)) (node (lf 136355549855972) (lf 990868890010025996) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 11745239183) (lf 89619861536784) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579237) (lf 112155286634520) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241853523) (lf 9298167931624653324364) (lf 6241853523) (lf 6241853523)) (node (lf 16712130791) (lf 6936723459416915230756) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759301641) (lf 548904) (lf 31337759301641) (lf 31337759301641)) (node (lf 1531963) (lf 117658213859356) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 6051162634893771505672) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105591) (lf 7969822193439333613606) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615890572) (lf 1135014320561684532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821735768226848834) (lf 1080976068271767592) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 778331) (lf 74772159954952) (lf 778331) (lf 778331)) (node (lf 3490079) (lf 101160439021624) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 990893080339775544) (lf 1335431)) (node (lf 1318945) (lf 963880284506996808) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 100067638165556) (lf 48933703852103) (lf 48933703852103)) (node (lf 876647) (lf 115457848393736) (lf 876647) (lf 876647))) (node (node (lf 1812045835) (lf 3490145) (lf 884816) (lf 1812045835)) (node (lf 1053937981793255562) (lf 113259361976336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 61028331806791) (lf 8264961099116549947444) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727060930637) (lf 738671708118220820) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731940489) (lf 1116999919636250640) (lf 9731940489) (lf 9731940489)) (node (lf 846777897163571364) (lf 918833285130780696) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441748167) (lf 1004411578487455764) (lf 119311441748167) (lf 119311441748167)) (node (lf 16711884985) (lf 8117396144929766834212) (lf 16711884985) (lf 16711884985))) (node (node (lf 10537361555) (lf 13087653934) (lf 10537361555) (lf 10537361555)) (node (lf 1126003273486450858) (lf 9298077833243826683932) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9224371956933029675210) (lf 6272631650169745866760) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018097) (lf 118758396592166) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483200005) (lf 3178813) (lf 108857020432452) (lf 2483200005)) (node (lf 352291) (lf 1008919577168183374) (lf 352291) (lf 352291)) (node (lf 50033081294923) (lf 119858981978166) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990851) (lf 7453223273088327909388) (lf 1990851) (lf 1990851))) (node (node (lf 15944059559941) (lf 3506545) (lf 15944059559941) (lf 15944059559941)) (node (lf 96218744414351) (lf 9297969740255699828752) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 8265105214304626065460) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911023) (lf 846758099175309332) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 117658683621400) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 1117002666804314136) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288983) (lf 14966816828) (lf 6510288983) (lf 6510288983)) (node (lf 16846119099) (lf 891802891542118436) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 14631329882) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685058205) (lf 15033172008) (lf 12685058205) (lf 12685058205)) (node (lf 6510321741) (lf 7969741112153366380552) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 93465736773674) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 990910671452045380) (lf 10134560903)) (node (lf 125355399856260) (lf 1117015865977405536) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478159274122) (lf 136352864600136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911015) (lf 828739302619283468) (lf 16040911015) (lf 16040911015))) (node (node (lf 7526974222789667537028) (lf 3441021) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100617462112403) (lf 9150666003643397701648) (lf 100617462112403) (lf 100617462112403)) (node (lf 101553901350691461298487368) (lf 8265105225299742343240) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16577880243) (lf 990873288056635412) (lf 16577880243) (lf 16577880243))) (node (node (lf 98966516703364) (lf 878304192388087836) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524279136281) (lf 900805692213231644) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769417) (lf 778320) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104999932092) (lf 11006738468) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 103914654638221) (lf 1080971124630487086) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 927841584031383592) (lf 581699) (lf 581699)) (node (lf 139103322218701) (lf 828737103596027912) (lf 139103322218701) (lf 139103322218701)) (node (lf 3424537) (lf 108863597101106) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 13556645962) (lf 40134926082057)) (node (lf 31338833174565) (lf 7600761199080276983824) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132727140365) (lf 131955757547606) (lf 51132727140365) (lf 51132727140365)) (node (lf 136355549839560) (lf 7969903243938975268876) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 11745222791) (lf 10939924496) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 136347495235608) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241804309) (lf 9150666037728258162766) (lf 6241804309) (lf 6241804309)) (node (lf 16577880247) (lf 8117315080136474017828) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846101) (lf 107214597963816) (lf 48932092846101) (lf 48932092846101)) (node (lf 67624059232299) (lf 136349911810076) (lf 67624059232299) (lf 67624059232299)) (node (lf 67626206978131) (lf 7453115184498247565320) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056431) (lf 7453331373773036159014) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 927848737836482614) (lf 221207) (lf 221207)) (node (lf 118211393167559) (lf 981897974504865832) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827035) (lf 74774039003144) (lf 1827035) (lf 1827035)) (node (lf 3227941) (lf 101162318069816) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 909828285167910968) (lf 155653)) (node (lf 86441664369572614215221262) (lf 1135014320695902262) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 1080987063388209192) (lf 127008023109831) (lf 127008023109831)) (node (lf 106389051217826615441096736) (lf 909801896888844296) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 79791760605869320014209028) (lf 3359067) (lf 990902975944425546) (lf 79791760605869320014209028)) (node (lf 1333088032240467976) (lf 819734300642836496) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 59929625468941) (lf 138553095848026) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315742763) (lf 990868890010124300) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 878301992559493136) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363464594523139899412) (lf 13422362648) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6241689621) (lf 9298240000213807661152) (lf 6241689621) (lf 6241689621)) (node (lf 2039929) (lf 765702101975515172) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252196339615170568) (lf 113260637044776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916399648939) (lf 8264952078723155656732) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 76974940848136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058960071049438) (lf 91264834371622) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1335443) (lf 3359031) (lf 108864268189756) (lf 1335443)) (node (lf 6509830169) (lf 1117002671837872200) (lf 6509830169) (lf 6509830169)) (node (lf 48933166948361) (lf 117659824472116) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925349) (lf 120955406614536) (lf 1925349) (lf 1925349))) (node (node (lf 10403029131) (lf 3342691) (lf 990910672525819992) (lf 10403029131)) (node (lf 61026049810471) (lf 136349106503696) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 7600959377255090946100) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 6936723450620822208532) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 1335320) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 1135006070465789976) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1004418176631062564) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389615707) (lf 7969840206738331500580) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 12483584058) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 8855446047466539712540) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 738665111048454152) (lf 1810525) (lf 1810525)) (node (lf 2105569) (lf 6936804527508742930474) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 972888576092618820) (lf 11074084997)) (node (lf 1466531) (lf 981902379597906006) (lf 1466531) (lf 1466531)) (node (lf 99740291233316286277107722) (lf 109963645616186) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315693637) (lf 6789149493632830849036) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797112474236461066) (lf 3408249) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16174669969) (lf 8855337954478412857360) (lf 16174669969) (lf 16174669969)) (node (lf 62127843434513) (lf 7527172402059630149686) (lf 62127843434513) (lf 62127843434513)) (node (lf 1657395039200723052) (lf 972858889278619668) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1946361877) (lf 136350381572120) (lf 1946361877) (lf 1946361877)) (node (lf 828762948696850582) (lf 1135019264605519896) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526963769431) (lf 13288333382) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020102025499227553884) (lf 111061680865316) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 85837127663780156267462668) (lf 16644333688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 927837185984806952) (lf 516155) (lf 516155)) (node (lf 68725987057693) (lf 6936741458422261956616) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326221) (lf 11409391658) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 884804) (lf 11208417415)) (node (lf 56628003282983) (lf 9663873040) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921869) (lf 123158993305676) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175128777) (lf 846753701128798220) (lf 16175128777) (lf 16175128777))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 6863008549520194945170) (lf 918820090991050776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 8855365009061525962828) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 115458653700116) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 981891931620196380) (lf 12282159251) (lf 12282159251)) (node (lf 11511308765289750364200) (lf 95667980976156) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 136904298930391) (lf 14496292952) (lf 136904298930391) (lf 136904298930391)) (node (lf 1056863) (lf 6936777503711955402790) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730837) (lf 918841538447507508) (lf 121508719730837) (lf 121508719730837)) (node (lf 1728707) (lf 927851479636181032) (lf 1728707) (lf 1728707)) (node (lf 1008927827197264028) (lf 101164197019656) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3440925) (lf 115460666966066) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3522857) (lf 972878680488017976) (lf 1106053)) (node (lf 1826977) (lf 963877535123947578) (lf 1826977) (lf 1826977)) (node (lf 8486430125394151096454) (lf 98967723868206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345474265) (lf 945830694042075144) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 900799099506311300) (lf 3490139) (lf 115455969345616) (lf 900799099506311300)) (node (lf 10994736881380318601250) (lf 1008885487810969616) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 13758972044) (lf 136355548954736) (lf 13758972044) (lf 13758972044)) (node (lf 16040943787) (lf 115458116829196) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389073414974177288) (lf 927831143100301328) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103915996995749) (lf 14630469656) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 122604942295052) (lf 1761367) (lf 1761367)) (node (lf 1693419988264353848) (lf 801730898994544676) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1946378259) (lf 123158389325864) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393259) (lf 7527109337371195686940) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139083) (lf 7305577260705321746440) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034801) (lf 909818389563260966) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3522871) (lf 103361341423676) (lf 872488965)) (node (lf 15100813469) (lf 981896882039767116) (lf 15100813469) (lf 15100813469)) (node (lf 12101460473106039078920) (lf 136351522422836) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1925351) (lf 666609715228344332) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 7379508356586416799760) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 7896125296833490157620) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194347) (lf 93468420816916) (lf 16175194347) (lf 16175194347))) (node (node (lf 10134659219) (lf 107214597963800) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 1008906378532012056) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 11140849702) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599019) (lf 909817289648930852) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 13691543628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734477227950108) (lf 12214255656) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 53332555816989) (lf 90169080578056) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227907) (lf 101166478721066) (lf 3227907) (lf 3227907)))) (node (node (node (lf 738671712145571973) (lf 3162439) (lf 115454224498756) (lf 738671712145571973)) (node (lf 10773132748219717271556) (lf 1135024766928781398) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 129207314784459) (lf 131953878499386) (lf 129207314784459) (lf 129207314784459)) (node (lf 1892455) (lf 747674511205515276) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787531) (lf 3506553) (lf 112709673787531) (lf 112709673787531)) (node (lf 32439284441139) (lf 8855355968876922372112) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192781) (lf 7896125307828606435400) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657395039200706640) (lf 891794095449096212) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 99516339626131) (lf 10469269532) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986125593821334) (lf 1080981565829988376) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882073) (lf 13556768842) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025498287898684) (lf 11006509092) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 121506572230805) (lf 878300895061114926) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548449) (lf 918833285130780712) (lf 1548449) (lf 1548449)) (node (lf 68725718491165) (lf 93467615510536) (lf 68725718491165) (lf 68725718491165)) (node (lf 3490065) (lf 846774591849726002) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3211601) (lf 108858899562566) (lf 1122313)) (node (lf 100617059360903) (lf 927820693310210064) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625469003) (lf 117661569302606) (lf 59929625469003) (lf 59929625469003)) (node (lf 16711983305) (lf 909804095509397516) (lf 16711983305) (lf 16711983305))) (node (node (lf 5301985295) (lf 3506559) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 98959536488472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089988771729391762) (lf 9298140910026889052236) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 120956211920916) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 1135014318951071772) (lf 14429905047) (lf 14429905047)) (node (lf 16711622839) (lf 109961632350236) (lf 16711622839) (lf 16711622839)) (node (lf 123159866687688) (lf 884831) (lf 123159866687688) (lf 123159866687688)) (node (lf 909375) (lf 828753595465138214) (lf 909375) (lf 909375))) (node (node (lf 8117414157133615939732) (lf 1008905279020367907) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 97926681079912863791333380) (lf 1135017065582231592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135030266232406172) (lf 103363220307976) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3359007) (lf 103366441533496) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 115461069619256) (lf 1597573)) (node (lf 1237135) (lf 1135014320964337722) (lf 1237135) (lf 1237135)) (node (lf 44535120453701) (lf 123156980039726) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564941984) (lf 9127460872) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 109960827576452) (lf 3408225) (lf 14496235600) (lf 109960827576452)) (node (lf 129205167055019) (lf 102264245534736) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 8264952088618760306734) (lf 1695823) (lf 1695823)) (node (lf 1126030764498567338) (lf 990868891083964428) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9731956877) (lf 1008895936393117712) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 16912449560) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 1004392886789505044) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130745) (lf 828752496758816804) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107127827) (lf 138549404860456) (lf 6107127827) (lf 6107127827)) (node (lf 138001260109979) (lf 8265060165114212745244) (lf 138001260109979) (lf 138001260109979)) (node (lf 120410684874907) (lf 8117233999950018412552) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050865) (lf 91266713518118) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 118759872987196) (lf 1409392645)) (node (lf 1335331) (lf 1135019269370642508) (lf 1335331) (lf 1335331)) (node (lf 14564270217) (lf 112162400469046) (lf 14564270217) (lf 14564270217)) (node (lf 1990891) (lf 81373255860236) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 8043591143241168617488) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412365) (lf 9298077846437966217268) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 97866467393556) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 112161125400600) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 963880277192015896) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 12348547128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 990882084149559332) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143888187405) (lf 14362632278) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399665309) (lf 13825065000) (lf 103916399665309) (lf 103916399665309)) (node (lf 68725718605901) (lf 6936723444023752441864) (lf 68725718605901) (lf 68725718605901)) (node (lf 3482023) (lf 93465736675370) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3375433) (lf 655428) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 1135026965952036954) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8043708269824413548682) (lf 119860189937736) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1892551) (lf 801717704855011340) (lf 1892551) (lf 1892551))) (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (node (lf 92487031319405306755432466) (lf 9298140877041540218896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750363153) (lf 8265069196502723313736) (lf 53331750363153) (lf 53331750363153)) (node (lf 7718199347) (lf 111060607123476) (lf 7718199347) (lf 7718199347))) (node (node (lf 98966516703378) (lf 878297595318222876) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524279136309) (lf 10469310492) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 122610042732624) (lf 8120901705) (lf 8120901705)) (node (lf 140754468946108) (lf 8117540260117842952228) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 88521223348365) (lf 963877534318641198) (lf 88521223348365) (lf 88521223348365)) (node (lf 140750106329248) (lf 1080962874132037672) (lf 140750106329248) (lf 140750106329248)) (node (lf 139103053766861) (lf 97865662087176) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326229) (lf 945853783786160178) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666230281) (lf 3424597) (lf 13288439878) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 85771570872336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 136353267253326) (lf 59928820162629) (lf 59928820162629)) (node (lf 131956832239816) (lf 76973062258700) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 13892722831) (lf 107212047581200) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 117653515862040) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973368901) (lf 9298140911126400680014) (lf 5973368901) (lf 5973368901)) (node (lf 16712130775) (lf 747687702660694052) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945346057) (lf 1597480) (lf 48929945346057) (lf 48929945346057)) (node (lf 33539064487979) (lf 119857237147676) (lf 33539064487979) (lf 33539064487979)) (node (lf 136354476007624) (lf 6789032397843495747592) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105583) (lf 8117396146029278461990) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 878304194132918326) (lf 270363) (lf 270363)) (node (lf 98530627489893313900199942) (lf 1117004865827602472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 778327) (lf 945830694041976840) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 945857082321043512) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 120958627840056) (lf 1597575)) (node (lf 2214830105) (lf 981894683016511560) (lf 2214830105) (lf 2214830105)) (node (lf 44535120453641) (lf 102266661453876) (lf 44535120453641) (lf 44535120453641)) (node (lf 942183) (lf 8117540244724680163336) (lf 942183) (lf 942183))) (node (node (lf 2885787659) (lf 3514795) (lf 8117540285406610391122) (lf 2885787659)) (node (lf 1053944578863022218) (lf 117657408552976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028197556295) (lf 8855256909476329340980) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429734148749317144652) (lf 7748371182666264117268) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10805715085) (lf 1135014318145765392) (lf 10805715085) (lf 10805715085)) (node (lf 846777897163571348) (lf 963869282075574296) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 135804250415315) (lf 1004413777510744084) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315055288) (lf 828752498637864996) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10537361547) (lf 12080930868) (lf 10537361547) (lf 10537361547)) (node (lf 1126003273486450842) (lf 8265069172313467502620) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8191345281055680184474) (lf 6789140484234552836104) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018081) (lf 120957419880486) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 972886377069330500) (lf 4630683653)) (node (lf 417827) (lf 1008919579315667022) (lf 417827) (lf 417827)) (node (lf 58829979639883) (lf 123157516910646) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990819) (lf 738667310071709708) (lf 1990819) (lf 1990819))) (node (node (lf 42333143965709) (lf 3539313) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971407) (lf 7379517363785671557136) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843434569) (lf 8265123228703135580212) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040714415) (lf 7969840197942238478356) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161436819) (lf 117660831105048) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 963882476215304216) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 14966161476) (lf 5973401673) (lf 5973401673)) (node (lf 9298289549712696230074) (lf 7969885242734605287460) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569869) (lf 15033720928) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091061) (lf 16107044904) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 8117315064743311228936) (lf 8389402717) (lf 8389402717)) (node (lf 3326217) (lf 11409162282) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 118754504278084) (lf 11208302727)) (node (lf 1026919682161262724) (lf 1135030264486920288) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 138551887888456) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 7969822179145682452492) (lf 16577781959) (lf 16577781959))) (node (node (lf 918813498284261508) (lf 3473789) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945179827) (lf 85764591550488) (lf 133602945179827) (lf 133602945179827)) (node (lf 101553310987325458780586000) (lf 9150548940839411433544) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16846315731) (lf 81371108868116) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 900827138327379996) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 918820090991149084) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287234073) (lf 1826896) (lf 53332287234073) (lf 53332287234073)) (node (lf 140754468700348) (lf 6789167522324991524902) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 121506840682637) (lf 1135014320159031342) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 1080963973643681832) (lf 614467) (lf 614467)) (node (lf 123709890863261) (lf 7748461248061741924360) (lf 123709890863261) (lf 123709890863261)) (node (lf 3473689) (lf 111062620389426) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79790579942186610048679940) (lf 3408215) (lf 7969939306820854759498) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 8264843985735028801552) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 136353804124246) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 8117477196528920117260) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 9664225296) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286629) (lf 11677319192) (lf 33538930286629) (lf 33538930286629)) (node (lf 5570600981) (lf 8855446079352376918102) (lf 5570600981) (lf 5570600981)) (node (lf 16577781975) (lf 747687705345048612) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846089) (lf 107214866432040) (lf 48932092846089) (lf 48932092846089)) (node (lf 32439015923739) (lf 138548935098396) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 630578719991365640) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056415) (lf 8117414160427787976742) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 963877534855512118) (lf 221199) (lf 221199)) (node (lf 127007486189767) (lf 1008919572671741992) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827031) (lf 9127362568) (lf 1827031) (lf 1827031)) (node (lf 3260709) (lf 12348588088) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90119) (lf 3375401) (lf 7969903268128231079992) (lf 90119)) (node (lf 1319067) (lf 900827140340645946) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 1117015860944044072) (lf 118211393151111) (lf 118211393151111)) (node (lf 106390194929471084095537184) (lf 7969903241739952013320) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 110510650499207) (lf 3391835) (lf 120959835799626) (lf 110510650499207)) (node (lf 1333096278779019272) (lf 900799095143464976) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 121509793849485) (lf 131956428636256) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255266891) (lf 76973062357004) (lf 8255266891) (lf 8255266891))) (node (node (lf 44531361898509) (lf 878304191582781456) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447603) (lf 13690830872) (lf 103916265447603) (lf 103916265447603)) (node (lf 1531274456747098180) (lf 9298276037806919712880) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 1693423836756623448) (lf 93469494558756) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 84628054252200188107210760) (lf 113262784528424) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399648923) (lf 8855247889082935050268) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 6051198663690790535176) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 91266713419814) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597587) (lf 3424567) (lf 111063291478076) (lf 1597587)) (node (lf 6509830161) (lf 1135017070347386952) (lf 6509830161) (lf 6509830161)) (node (lf 48933703852041) (lf 119858847760436) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990885) (lf 9127690248) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3178861) (lf 120960775323736) (lf 11476770955)) (node (lf 61026049810447) (lf 138548129792016) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717199) (lf 8265042163909842763828) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211023) (lf 747678907372978196) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570207763) (lf 1597464) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 900819985864507416) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 1004421475165995044) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 8117414159328276348964) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 13087752250) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 9298167905236374257692) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321755) (lf 7969732104954111623176) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 828755794488393770) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 990902974870536260) (lf 10000375941)) (node (lf 1351717) (lf 1008923977362178134) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 112162668904506) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693605) (lf 6936723446222775697420) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797112474035109892) (lf 3424633) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1974417) (lf 9150485859658302554128) (lf 1974417) (lf 1974417)) (node (lf 53331750395977) (lf 9150503894947532996662) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662171728) (lf 990873288056537108) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3556974613) (lf 136352529055768) (lf 3556974613) (lf 3556974613)) (node (lf 1107986675685277862) (lf 1008919572671741976) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332287348761) (lf 14966898758) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020102025499227553852) (lf 972867685371740196) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 85837127663781805736230924) (lf 16644595832) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 819754091852234792) (lf 516151) (lf 516151)) (node (lf 8389369933) (lf 765686708007419912) (lf 8389369933) (lf 8389369933)) (node (lf 3375377) (lf 828760192534904882) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3440975) (lf 111063962566726) (lf 13355901063)) (node (lf 56628540153895) (lf 810727101253746704) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458688581) (lf 131955086458956) (lf 51132458688581) (lf 51132458688581)) (node (lf 16711999689) (lf 7969840193544191967244) (lf 16711999689) (lf 16711999689))) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 1008892084880637976) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 133605361377491) (lf 8265105227498765598796) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147507) (lf 8117540251321749930004) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 14429642899) (lf 14429642899)) (node (lf 11511308765289616048152) (lf 98966515908636) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043081) (lf 14967046232) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007735) (lf 801731998506172454) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730829) (lf 927848737702264884) (lf 121508719730829) (lf 121508719730829)) (node (lf 5167980613) (lf 1008916274136809512) (lf 5167980613) (lf 5167980613)) (node (lf 1135030266232520860) (lf 846751502105542664) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3473693) (lf 118759201898546) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 990893079265935416) (lf 1138821)) (node (lf 1269911) (lf 981891933633462330) (lf 1269911) (lf 1269911)) (node (lf 8486466154191170060422) (lf 100067235512366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564942040) (lf 972852292208951304) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 900799099506311300) (lf 3539291) (lf 14093533264) (lf 900799099506311300)) (node (lf 10994736874783047434250) (lf 1080943082922639376) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120960038027404) (lf 138554572243056) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846250187) (lf 8117540246923703418892) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389081661512728588) (lf 927848735286345744) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 103915996995733) (lf 15033171992) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587207) (lf 122604942622732) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710259286072) (lf 7969795170742057713700) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1946378251) (lf 131952334995496) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393243) (lf 8265042150715703230492) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733373595) (lf 666607517010395144) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034785) (lf 7969903258232626429990) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 12617121852) (lf 1409359877)) (node (lf 1319057) (lf 1008918479804039244) (lf 1319057) (lf 1319057)) (node (lf 14564270279) (lf 138550545711156) (lf 14564270279) (lf 14564270279)) (node (lf 1990887) (lf 7453151215494289850380) (lf 1990887) (lf 1990887))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 7527082309176361648144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 8043699249423435006004) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194343) (lf 801722102096216084) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 107214866432024) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1116992771199516696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 14966636582) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 90165322743844) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 13691805772) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 12482723880) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 6272640657369000624136) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 846770192997908522) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3211591) (lf 118753162035268) (lf 1105927)) (node (lf 10773348927599102173218) (lf 1008926176385433690) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 120410282221707) (lf 136351925076026) (lf 120410282221707) (lf 120410282221707)) (node (lf 6912794663) (lf 91268860657676) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093899) (lf 3539321) (lf 112710479093899) (lf 112710479093899)) (node (lf 32439150206995) (lf 8265069165716397735952) (lf 32439150206995) (lf 32439150206995)) (node (lf 53331750395921) (lf 8043699260418551283784) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974511) (lf 7748524305053594992660) (lf 1974511) (lf 1974511))) (node (node (lf 99516339626117) (lf 10940022812) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 1117010363385823256) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 14966931530) (lf 6510288969) (lf 6510288969)) (node (lf 139105067049149) (lf 7969939285930133831716) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386186381) (lf 878301994572759086) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105533) (lf 927840484519739432) (lf 2105533) (lf 2105533)) (node (lf 123709890977997) (lf 6789203534629336137736) (lf 123709890977997) (lf 123709890977997)) (node (lf 3522833) (lf 7969840214434912895026) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271623) (lf 3244369) (lf 13288210502) (lf 13745036271623)) (node (lf 127005875364007) (lf 1008885487810838544) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688525) (lf 119860592590926) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712081609) (lf 76971183210508) (lf 16712081609) (lf 16712081609))) (node (node (lf 9731956875) (lf 3539327) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 100059182333976) (lf 1482805) (lf 1482805)) (node (lf 1089990970752647314) (lf 8855446073854818779212) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 9932996628) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 327715) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622837) (lf 112160655638556) (lf 16711622837) (lf 16711622837)) (node (lf 136354476007638) (lf 1826924) (lf 136354476007638) (lf 136354476007638)) (node (lf 115457138689183988937637950) (lf 7453313359374526644262) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939724) (lf 1008905279020490804) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 927853678659469352) (lf 1630279) (lf 1630279)) (node (lf 1826911) (lf 891787497708224520) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 891813885987291192) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 972878681830260792) (lf 1138823)) (node (lf 1826967) (lf 918844288233209928) (lf 1826967) (lf 1826967)) (node (lf 48933166964805) (lf 131953073193006) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564909216) (lf 7969939270536971042824) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1138699) (lf 3440993) (lf 120953527566416) (lf 1138699)) (node (lf 837765199679471754) (lf 109960827043856) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523139655) (lf 7527172397661583638574) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930667) (lf 9396125708) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956873) (lf 1008913528579162128) (lf 9731956873) (lf 9731956873)) (node (lf 103915996881045) (lf 819754091852234776) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 1004393986301149204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018073) (lf 7748461263454904713252) (lf 17249018073) (lf 17249018073))) (node (node (lf 6107127819) (lf 138551552344104) (lf 6107127819) (lf 6107127819)) (node (lf 138001260044443) (lf 8855355975473992138780) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855771) (lf 81372987424776) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050849) (lf 11140726822) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 120958896275516) (lf 2483134469)) (node (lf 303139) (lf 963883583041880142) (lf 303139) (lf 303139)) (node (lf 118760746303624) (lf 113261912113206) (lf 118760746303624) (lf 118760746303624)) (node (lf 1925315) (lf 6789140486433576091660) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 8264952072126085890064) (lf 11745419407) (lf 11745419407)) (node (lf 62127843434573) (lf 8265069185507607035956) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943791) (lf 828743700665794580) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 112163272884248) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 1008916274136809496) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 12348809272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 90167201792036) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 14362894422) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021045) (lf 14362001448) (lf 139100906021045) (lf 139100906021045)) (node (lf 51133398229021) (lf 747672309497905160) (lf 51133398229021) (lf 51133398229021)) (node (lf 3383707) (lf 11409063978) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 972892974139195460) (lf 4765048839)) (node (lf 98967120789636) (lf 1080987068958376032) (lf 98967120789636) (lf 98967120789636)) (node (lf 8634004080183119200394) (lf 123158724870216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1892519) (lf 97865930522636) (lf 1892519) (lf 1892519))) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (node (lf 92487031319406406267060242) (lf 8855446040869469945872) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62127843385361) (lf 8855365006862502707272) (lf 62127843385361) (lf 62127843385361)) (node (lf 13651140118578511626290) (lf 945837291111841812) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 98966046916740) (lf 878300893853155356) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339772715033) (lf 810733698323644444) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973286937) (lf 14966161488) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606779068) (lf 118758262374436) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914654638229) (lf 981891932828155950) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 1135006070465789992) (lf 1597507) (lf 1597507)) (node (lf 121510733389981) (lf 828737102790721544) (lf 121510733389981) (lf 121510733389981)) (node (lf 3375385) (lf 11945934898) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852274697) (lf 3490133) (lf 972888576092667978) (lf 40133852274697)) (node (lf 1035927981061849222) (lf 6641530507245635469328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 138552290541646) (lf 44535388872717) (lf 44535388872717)) (node (lf 136354878750920) (lf 9395798028) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 11745222795) (lf 878287698908119056) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834789) (lf 123151745089560) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973368853) (lf 8855446074954330406990) (lf 5973368853) (lf 5973368853)) (node (lf 16712130743) (lf 747687703466000420) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 107214061027368) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624059232307) (lf 123155772080156) (lf 67624059232307) (lf 67624059232307)) (node (lf 1794139) (lf 6936606350433440595976) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 828753598149492774) (lf 2105567) (lf 2105567))) (node (node (lf 270359) (lf 900827140072210486) (lf 270359) (lf 270359)) (node (lf 98531217785703672605851654) (lf 1135019264605519912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 778319) (lf 972852292208853000) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 972878680487919672) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3227955) (lf 12348915768) (lf 1204363)) (node (lf 2214830097) (lf 1008916278633300040) (lf 2214830097) (lf 2214830097)) (node (lf 48933166964745) (lf 109963242962996) (lf 48933166964745) (lf 48933166964745)) (node (lf 942187) (lf 972852293551194120) (lf 942187) (lf 942187))) (node (node (lf 5033271307) (lf 3539297) (lf 118761349382226) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 119856431841296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 7527109350565335220276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408012) (lf 7969732111551181389844) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10805715081) (lf 107212852920344) (lf 10805715081) (lf 10805715081)) (node (lf 828761849185206420) (lf 981883680853491736) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441748119) (lf 9932627988) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 101166076067876) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 13087703092) (lf 12550643867) (lf 12550643867)) (node (lf 1126003273486385306) (lf 8855364982673246896156) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9224371956933029675162) (lf 6936714436824497684488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105593) (lf 11140956198) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 108858899480644) (lf 4630814725)) (node (lf 1351843) (lf 1080977173353726030) (lf 1351843) (lf 1351843)) (node (lf 50033081278475) (lf 131953610063926) (lf 50033081278475) (lf 50033081278475)) (node (lf 1597603) (lf 738667311950757900) (lf 1597603) (lf 1597603))) (node (node (lf 9887580933094851559428) (lf 3424627) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071952929991475342) (lf 7527172381168909221904) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523123217) (lf 8855446060660679245876) (lf 44535523123217) (lf 44535523123217)) (node (lf 8855513644349823500462) (lf 103364025614356) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 119859854393368) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 981896874993221656) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901719) (lf 778308) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 108862657576996) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 15033983072) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 16643981352) (lf 16980091037) (lf 16980091037)) (node (lf 6510321693) (lf 747672312182259720) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 115460130095146) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 14496235588) (lf 13355786375)) (node (lf 1368103) (lf 1117024662070427760) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 113263388508236) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 8117396131735627300876) (lf 16577781927) (lf 16577781927))) (node (node (lf 918820095555379338) (lf 3506557) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 102816485367955) (lf 10469212184) (lf 102816485367955) (lf 102816485367955)) (node (lf 101553901283135817486237712) (lf 8855446071655795523656) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16846315699) (lf 9932767252) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 918841536836894748) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119913) (lf 927827290380107804) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769369) (lf 14093533247) (lf 66526963769369) (lf 66526963769369)) (node (lf 1056891) (lf 6936741474914936373286) (lf 1056891) (lf 1056891))) (node (node (lf 121508719763613) (lf 878301994975412276) (lf 121508719763613) (lf 121508719763613)) (node (lf 680003) (lf 1116992771199516712) (lf 680003) (lf 680003)) (node (lf 139103322218653) (lf 7969822176946659196936) (lf 139103322218653) (lf 139103322218653)) (node (lf 3490073) (lf 972875381953134642) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 115462277578826) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 8855139796094808195088) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625468997) (lf 123159932829786) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449976939) (lf 909804097791148044) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892968591) (lf 13087408144) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286613) (lf 12080021528) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241853509) (lf 9150593984532266614870) (lf 6241853509) (lf 6241853509)) (node (lf 16577781943) (lf 91270471270436) (lf 16577781943) (lf 16577781943))) (node (node (lf 84626873552489231146975240) (lf 109962102112296) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 7527055294175667142684) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961290) (lf 7969624018563054534664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023663) (lf 846767996659007526) (lf 2023663) (lf 2023663))) (node (node (lf 516123) (lf 981891933365026870) (lf 516123) (lf 516123)) (node (lf 113812943986823) (lf 1080977167783411752) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827023) (lf 891787498379329544) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 891813886658396216) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155659) (lf 3424553) (lf 909828287046959160) (lf 155659)) (node (lf 1319063) (lf 918841538850160698) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 1135030259721961512) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 106390194929471084095471648) (lf 909801898767892488) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 110510650499205) (lf 3440987) (lf 13556875338) (lf 110510650499205)) (node (lf 1400875) (lf 918813493921382416) (lf 1400875) (lf 1400875)) (node (lf 14765629642) (lf 136354475212896) (lf 14765629642) (lf 14765629642)) (node (lf 7181262891) (lf 9395896332) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361882121) (lf 900809545336029200) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 13825064984) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531274456747098132) (lf 9127583752) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 1693423836756623416) (lf 6789203550022498926628) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 84628054252200188107194376) (lf 119857706909736) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001394393267) (lf 7379517370382741323804) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 6936642379230459625480) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 11140628518) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 972880879511273532) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 927853686511222860) (lf 10805813393) (lf 10805813393)) (node (lf 99135164195684672269221896) (lf 123157382692916) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876163) (lf 6051198665889813790732) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3244397) (lf 14496399448) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 6715425569931664982032) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998051014) (lf 8855337974269622157364) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584210991) (lf 91269397528596) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422740499) (lf 107214061027352) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508519) (lf 918834384642424856) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 11006631972) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 103365099356196) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 13423108168) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 11677319208) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555817037) (lf 8117306057544056471560) (lf 53332555817037) (lf 53332555817037)) (node (lf 3187075) (lf 828755795293700138) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 111057922768964) (lf 11074117765)) (node (lf 29139809902597) (lf 1080981571400237142) (lf 29139809902597) (lf 29139809902597)) (node (lf 129206509478091) (lf 113262180548666) (lf 129206509478091) (lf 129206509478091)) (node (lf 6778560549) (lf 747674508521160716) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797112474236461060) (lf 3449251) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16107552912) (lf 7600977371862391160848) (lf 16107552912) (lf 16107552912)) (node (lf 62127843418185) (lf 9298077849736501100602) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577380161132323242064) (lf 81371108769812) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3557007381) (lf 138551552344088) (lf 3557007381) (lf 3557007381)) (node (lf 1107986675685277846) (lf 1080977167783411736) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 66526426882121) (lf 122609103142986) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020102025499227422780) (lf 990882084149657636) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86322065875085) (lf 16912769148) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 837768490630152232) (lf 516143) (lf 516143)) (node (lf 6241755165) (lf 765686708812726280) (lf 6241755165) (lf 6241755165)) (node (lf 3440913) (lf 828760193340211250) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 972886377069412422) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 819734300642705424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710789) (lf 136353133035596) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712081637) (lf 103363488743436) (lf 16712081637) (lf 16712081637))) (node (node (lf 5301739535) (lf 3441023) (lf 5301739535) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 1080949679992307736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970954113218) (lf 9150548943038434689100) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147495) (lf 972858890620960788) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159239) (lf 1080971123422527516) (lf 12282159239) (lf 12282159239)) (node (lf 12416639157) (lf 100066027552796) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930377) (lf 14764728412) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007727) (lf 801732000385220646) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 963877534721294388) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6778626117) (lf 1080973869248479272) (lf 6778626117) (lf 6778626117)) (node (lf 9298167940976811278492) (lf 7969840191345168711688) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3490077) (lf 120958225186866) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 101162318168120) (lf 1204357)) (node (lf 1269903) (lf 1008913531397734458) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 109962840309806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976714764448) (lf 990866690986868744) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 109960357789828) (lf 3318163) (lf 990910671452045392) (lf 109960357789828)) (node (lf 10994736881380117200906) (lf 98965710602256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120960038027404) (lf 138555109113976) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846250155) (lf 972854492574449676) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389081661512728584) (lf 963877532305375248) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 103916265447589) (lf 16107044888) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 9396019212) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693423836756377656) (lf 97867541135396) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 3959660571) (lf 131954482479144) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 9150485866255372320796) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139035) (lf 7748299118475156291592) (lf 138003542139035) (lf 138003542139035)) (node (lf 8657969249) (lf 909818391442309158) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 115461338054716) (lf 2483101701)) (node (lf 15100813457) (lf 1080976073842098252) (lf 15100813457) (lf 15100813457)) (node (lf 119310502125705) (lf 102266795671606) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892547) (lf 666609716033650700) (lf 1892547) (lf 1892547))) (node (node (lf 13624369291) (lf 3375473) (lf 13624369291) (lf 13624369291)) (node (lf 11745452199) (lf 7600869285471334072336) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 8265060178308352278580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 801722102901522452) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 109962102112280) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 918844280247222296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 14966669354) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 945846087204765732) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944730714125) (lf 13825761358) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 13422362664) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 6567788562548890320904) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 103365502009386) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 120952453726276) (lf 1543577607)) (node (lf 10773348921001831055364) (lf 1080983770423492698) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129206375243915) (lf 112163608428616) (lf 129206375243915) (lf 129206375243915)) (node (lf 1958119) (lf 765688907835981836) (lf 1958119) (lf 1958119))) (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878454323) (lf 8855364976076177129488) (lf 63225878454323) (lf 63225878454323)) (node (lf 62127843418129) (lf 8265060189303468556360) (lf 62127843418129) (lf 62127843418129)) (node (lf 2105585) (lf 108861583835156) (lf 2105585) (lf 2105585))) (node (node (lf 810733704834072708) (lf 10469531676) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772813353) (lf 1080987063388209176) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967257) (lf 122609640030288) (lf 8120967257) (lf 8120967257)) (node (lf 141304224522429) (lf 8117513238520078680100) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572230797) (lf 918841538044854318) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515681) (lf 981883680853491752) (lf 1515681) (lf 1515681)) (node (lf 139103322218715) (lf 801715505831755784) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178773) (lf 103366038880306) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13745036271621) (lf 3375445) (lf 115462009143366) (lf 13745036271621)) (node (lf 819750800901554310) (lf 1080943082922508304) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 123159127523406) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117024664420122824) (lf 972854491232108556) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 9731956871) (lf 1335363) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286643) (lf 109955994943512) (lf 33538930286643) (lf 33538930286643)) (node (lf 8929206034056095482002) (lf 9150593979034708475980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 6789149506826970382372) (lf 16712130803) (lf 16712130803))) (node (node (lf 48929945346069) (lf 1335336) (lf 48929945346069) (lf 48929945346069)) (node (lf 136351858475188) (lf 113260167282716) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006221000) (lf 5460866824533992112136) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105595) (lf 828753596270444582) (lf 2105595) (lf 2105595))) (node (node (lf 8117414155484147122316) (lf 1008913530995081268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 1008918473160097832) (lf 47834058006599) (lf 47834058006599)) (node (lf 794719) (lf 909801896486141960) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 909828284765208632) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 118759604551736) (lf 1204359)) (node (lf 999887088542466190) (lf 927851487487967304) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 40136939708425) (lf 138550143057966) (lf 40136939708425) (lf 40136939708425)) (node (lf 876645) (lf 8117513223126915891208) (lf 876645) (lf 876645))) (node (node (lf 1006739467) (lf 3473761) (lf 14764703824) (lf 1006739467)) (node (lf 1053944579064422562) (lf 112159850332176) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028331806795) (lf 7379517383576880857140) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930661) (lf 738671707312914452) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 88520417976457) (lf 1080971122617221136) (lf 88520417976457) (lf 88520417976457)) (node (lf 6936804533563976614036) (lf 900818886352863256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 1004396185324437524) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249018041) (lf 7969822192339821985828) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107389979) (lf 11678277678) (lf 6107389979) (lf 6107389979)) (node (lf 846779546229620890) (lf 9150503880653881835548) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 138003407790235) (lf 6125057697579801018376) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105597) (lf 115459861659686) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 12617351228) (lf 4630618117)) (node (lf 319523) (lf 981897981551394894) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 117659958689846) (lf 1663051) (lf 1663051)) (node (lf 1925283) (lf 738667309266403340) (lf 1925283) (lf 1925283))) (node (node (lf 15944059559947) (lf 3482023) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040452263) (lf 8855247882485865283600) (lf 16040452263) (lf 16040452263)) (node (lf 44535523155985) (lf 8855364995867386429492) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 101165002326036) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 113262784528408) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 1080973869248479256) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 14966784056) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 11006410788) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 14631067738) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 14630469672) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718605853) (lf 747672310303211528) (lf 68725718605853) (lf 68725718605853)) (node (lf 3211529) (lf 972870983906623530) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3539273) (lf 14093533252) (lf 9597689991)) (node (lf 125356406513826) (lf 1117015863829921888) (lf 125356406513826) (lf 125356406513826)) (node (lf 8634058123378647646346) (lf 131954818023496) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911047) (lf 828739301813977100) (lf 16040911047) (lf 16040911047))) (node (node (lf 702640716170477700) (lf 3416479) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619602099) (lf 9150593946049359642640) (lf 102816619602099) (lf 102816619602099)) (node (lf 62128917192721) (lf 8043744296414825070664) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 972858889278717972) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733704834072708) (lf 878301993364799516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136297) (lf 819740897712603164) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901657) (lf 655423) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606779068) (lf 120957285662756) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506840682645) (lf 1008913530592428078) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 900819985864507432) (lf 565315) (lf 565315)) (node (lf 139103053766813) (lf 7305739390291907379208) (lf 139103053766813) (lf 139103053766813)) (node (lf 3408153) (lf 891810588123512882) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 111057922818122) (lf 40134926016521)) (node (lf 8486322024707295297670) (lf 7379400270195359711248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625501773) (lf 123159664394326) (lf 59929625501773) (lf 59929625501773)) (node (lf 136355549855944) (lf 909804095912099852) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 13892706443) (lf 89619861667856) (lf 13892706443) (lf 13892706443)) (node (lf 33538661834773) (lf 131948911853592) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241804357) (lf 9150593980134220103758) (lf 6241804357) (lf 6241804357)) (node (lf 16577880279) (lf 7969741127546529169444) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945329673) (lf 107214463729704) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064422427) (lf 131951865233436) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398278219) (lf 630578719186059272) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 101166210285606) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 918841538581725238) (lf 270351) (lf 270351)) (node (lf 98531217821732469624815622) (lf 963883575726948392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843423) (lf 990866690986770440) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 990893079265837112) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3326259) (lf 103359462277180) (lf 1335435)) (node (lf 6509830173) (lf 1008916280780783688) (lf 6509830173) (lf 6509830173)) (node (lf 48933703852101) (lf 112162266251316) (lf 48933703852101) (lf 48933703852101)) (node (lf 106994141370981130044981282) (lf 118756383326216) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033517067) (lf 3162467) (lf 120960372670546) (lf 5033517067)) (node (lf 1433647) (lf 123154966773776) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 8264979113515059462196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788191944845590604) (lf 8117306064141126238228) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 720655664502898824) (lf 10939072536) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 846776247694688404) (lf 1008905279020367896) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804250415303) (lf 9932890132) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615731) (lf 7453331372673524531236) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698127515) (lf 12215148598) (lf 14698127515) (lf 14698127515)) (node (lf 1126002723126591642) (lf 8265123215508996046876) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029609626) (lf 738665110243147784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 6936777505910978658346) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 13288128580) (lf 9463472261)) (node (lf 1368227) (lf 1117005970372755534) (lf 1368227) (lf 1368227)) (node (lf 99739700883462732043010058) (lf 136351656640566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8929278100447367282850) (lf 90169349013516) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433745) (lf 7600959357463881646096) (lf 1433745) (lf 1433745)) (node (lf 62128917192783) (lf 9298167918430513791028) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 81369229721620) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465171) (lf 123156241842200) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968418967) (lf 1008918473160097816) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401625) (lf 1826884) (lf 5973401625) (lf 5973401625)) (node (lf 70926889492541) (lf 7969903257133114802212) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 85837127663781805736280084) (lf 16107462768) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905971869) (lf 16912449576) (lf 139100905971869) (lf 139100905971869)) (node (lf 68725987057741) (lf 91268592222216) (lf 68725987057741) (lf 68725987057741)) (node (lf 3244301) (lf 118758665027626) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 120953527566404) (lf 11208351879)) (node (lf 30239724216359) (lf 1135039060579942512) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132727140427) (lf 117661435084876) (lf 51132727140427) (lf 51132727140427)) (node (lf 15503777959) (lf 828739304498331660) (lf 15503777959) (lf 15503777959))) (node (node (lf 918820095354028164) (lf 3539325) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 133603213615283) (lf 810733698323546136) (lf 133603213615283) (lf 133603213615283)) (node (lf 101553901350691461164236816) (lf 9150593976835685220424) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16309182643) (lf 7969939277134040809492) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838675991) (lf 927848736091652124) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119897) (lf 1008892084880736284) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426767385) (lf 14093639762) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056887) (lf 765703201487142950) (lf 1056887) (lf 1056887))) (node (node (lf 103914386137229) (lf 878304193998700596) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630403) (lf 900822184887795752) (lf 1630403) (lf 1630403)) (node (lf 139103053652125) (lf 8117396129536604045320) (lf 139103053652125) (lf 139103053652125)) (node (lf 3522841) (lf 97863783284786) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 972888577434910794) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 9664004112) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458639373) (lf 131956025983066) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255283307) (lf 111060070252556) (lf 8255283307) (lf 8255283307))) (node (node (lf 7600842263877932630150) (lf 878297594512916496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 12214255640) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241853461) (lf 9298167939321234718810) (lf 6241853461) (lf 6241853461)) (node (lf 16577650871) (lf 6789167521225479897124) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054144109948558278664) (lf 112161125400616) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665754) (lf 7379508363183486566428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104575551798932480008470554) (lf 8117197971152999383048) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023647) (lf 103365233573926) (lf 2023647) (lf 2023647))) (node (node (lf 188431) (lf 1008913531129298998) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 1135020364117164072) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843297) (lf 7969885227341442498568) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 7969885253729721565240) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p38601 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e348d48705240f2254462c8c7118948162f7821f0b7a18126bacd75240a06e40dd8d6ea40b364c0da8d7e9b0f19543384d759b0e35d40db8de8a40701040445201855e0a5a8ffc81b108147f6764905d09ea415a8fdceeb20c213ec84f51f98ee21ddc3a844eb8dbe13aa8fbcea71f2e13ec7c3502f9d7a40bc27d902089d704ec2754ac5967201cc56251f587c21a4431f51f38c5e006c13a51f1826213b28f7c013003602228f6c04102a247ae00b8088a3d317ec2fb856c85230bac0138291034a0e728f3c05b04e9479632e86590f050b4611d82d0990313d427d8df498f731ec2718c809e9f0f8c09884ea9d3f1cbc1cd4e9b9e9e3a6c27b8e9e9e9f140c27d8f4ea28b1e4c8a251e38f2e0f4a8f0c3e309d51ee644787b8a1831dfc86051df8082023a8eec34902ce023a8edc3df085a194c20551d9a07e412424a9052a3af08fc32a8270a3ab039415651d3844e0edc2ef91cea3a31cbc1ce51cf833a07b28e6c69101620a6a8e5c7850e8d47268dd91c4a38f1ae435a863ea38b08e404d828e8c2b1e7c30a51c38abe336266fc54b0a8a152466f4e29a38605ec0bb8e28a387396c0ba8e30a38347048e18e7108ce3a4a8e1d1c12386119473951c388d6470673e8e7b08fa39aa8dfc47908ea118c82251bd8d0608e404d9195051e46ee42687bca3731e1c3a3446d88da11a482f51b78472027c1474847911e211a8dac6cf0d9a1e0a12ac04704a91f4e41e87d2a36711f423f8d80a36318ac316873aa35f188c312873a9d0b197c74251ad828e06fa8d5c213057946a62a78604895717dc07984aaa34f1e8c11883d2a34b1e8c30951a38f2e1d5a8d0c4d70f1e467e353919d912e22dc45a86c8a337235446b88b0a33317bc3c784d70c0d465e1eb84730c860faa8cac09b224d464e32286830472026c890828d109a1fd28c8d1630f221e0a8c3c7a3230d463e38987170f05463615e80ab01fa11528c5c09f0519206e467881aa313318c34c8c88a30f17dc1188614a30b03cc08f4ef3a30a09fc13e8ef2a30b3dac13d8f10a3073cdc3229062a30342648bfc64320a545f609d84ee865b0f14196407d80620fac03e87b78f6e210a8bdc03107d545e61ef806101fa103a139c23f00ce0adc1395177a09a11f48475175a09a12047405173814e114a8b8c19f0336114a8b7c5fb21a6009c0cc8216a2db135c25f8ac69027238c409516b8bde181c0de916991261f8646b87e0a2cf157487d51658f1e17bc352849f0d9243868708860a2c71cac394863e81c31a2435e40dd81ba00340705161847e09ca865c0a708a93a1611f90ca9cef39dc8289159208139de73b846908ce3a1273bd077090239da8afc27b1e91380e6f88e1108ce380a8aec1fb0219456e39685d70ead456623784671cd9455e35386c8a2ab1a9c12f82aca1cf17f407e90e6a2a7029c22b51519be238442408d7aa29f453c828847f1d09453e23e84831cd9425674190950902413a44cc89b11314536324914b808e09628a4c727032e0dfa8a3c737228b1aac3c151438bf21ce43c141f18dbe04ec17341ef83de08140f851238c3e448c34f51418c9a01541fb513f84f644f6127913b80fe44e63fb87b791a21eda89bc119011144d63409004a2670a7c898c101058d44be3978782a25b1e4c3a8512b914e1fe2894c87911c61f52893c02b08f6041c06051258f4e2102891c8a5119e227a890c235006a094a88fc6810d35447601f811901b5446e341869aa233035c0e381d3042d445e1f5869f222b2114453c8bf114d444e35f82c6a223046406b411783b2045c06b510d8c52188c14c480da21a2032887c6ff02d60d1a42cc859221b233c420510b802a003404651098dfe05ac2985107843e080c30287eb11c62242882c15f0dd2440e0c291018e1a43fe3ee889b119543f62198090a1f70f140ae86eb065e43e6386882311c6230287bc72d0b390566324825682a7056400781528127029406b40918126002c04850f58bee1852878c7110e2a1e0a350c3e121e11a7632a833700c609d230bc6a10c2e1a72879d0e9029d43c634880b108a943be75e830f1d6d43b605282af053143ae0a7801d21d2046c06b50e9825a04ac10b50e78d7612aa3adc5fd0d7612ba3acc7590ede1d6a872c5fd0955438e401884f911e213a86ed0dd1019438647188ae9097233c42c47a78f4e212a426c8cf10191ea642d87a91099437e11e831304a9437646788a490bf1e1c36447af8f5e217a12cc23d04b120064678800a1b708f43248258903b2074407c8bf101d096e11e825aa1b308f4324825aa1af044486ac8970f9322dc3e450d382ca05a401350d182ce058c01350cf8e5a067c2ce50cd81ca043a865c06704e91ed62fc844509551ece35384cb0f1e17c407282250c0e224444b87b50f66220c3e488b50b06043423786c6a1930c2409782e6a18f15442a78539169933be103820d03d9339e5a08cef0a8a339a862c19b033e115a861c7750ee60f7c1f084aea183072c0eb8216a173082410781eca16f13dc809424f846a093a177c2ef21723c9c1788fce85df42dc17782fb1e1d42fe51590bd89c628a285dc76f033a0e6a85ccfeb216f3c7417a8fc8a16b333c26b8abca167134425d8ce0a16333742668ac2a15f131426484b1159942b626384cb096a334a855c04502ad3b8627984fd1dc1) (ReplayFast.packedGroup 6 0x1fb63f087eca51f1d2446fc7e911bd4a360cb8582a51707ec08452898caa4a1e02d9160a50b19548b0528382be0612940c19f0b3d49fe32f840ca4fb083c08f527b832216dc93cc7230b0549de222859ea4eb4484895869ea4e7111487352718456176c309526f83521ce42cf526d87f212a2935c143037d1b2e0bf87df11191b1636587610d8949a610f83f0a4cf174430952658d460aaa928c5dd24a1498e8b481c0a4c3039c24e525f8f92043a92ed2530d91496e0e0916907e1496635283ef093d495e3d28840a4ab08bc3095253a4861822928c22b0c25493e8ea808ea49b0fbc214524ba3aa0232924c1910e46491e2718580a48b1a943645243913222e2920c7cd021d48fe35482aca47b19548f348bb901622ea91dc10f0f9a1b223f2c1c102221f243f252398e46160291bc8ad112548d68cc9233a1aa043a0f4c0d303d148c611590f4a447012486c52138922122c22285e4a413227c44852018f6222428eac05700b2085a8d4c7ad0fe1435e26b90d72331469610188a2a31b043436387cd8f9a22ea8c5c6af095945ee01f80d722d70054044516787f214ca8b2c0e7021d456602190d8a29f1e248a2c5c30c0944fe45a86c6a23304ec36f82e8a22f002c00b81568523090c14850eb808a43aa883c045223144162f79106a1f70f5c88b47b38b4e1eca876c23f2445425637492129e67153c90448ed843e45aa03ec3d700f923ae1f0918c91d300bc89f48e78a964412472c78d2351238e1ac90fa91af0d648b348d5a29e4252468c4bf22c9233e2f88f3288db11bc23648c78e56451245fc23f240122de1e391d4913717dc8d2488f87ae45ea445c687231520fe2309158822f00fc08b4607848243b2125c23504950aae1e382aa851708e4145428f84720a3a146c23905190fc62f7860687b30f641f843f787b20fda197c3c5065d09a611b826884cf08dc13342ad878e0ab2153c3c7054d11061ed844085530f1c1544251846a0942126c2350499094e11a825285ab08ec16a42d384760b4a1f5c3d707d50fce1ec83f287eb0f641fa457f8be215fa2c1c5f10b0512762fa849c8afb17c42be47ef907e1fba415c83f1055202e41f880a8fbf20fc3ef47cd907e1f32101c89b040521d644d88748fcf226c3f34869913621a241ec89b11151f2e44d87ca8fbb226c3ee4009907a00223ffc83d0ffd1f0e41e87c28f7720f43dd481f907a207a3d6c88f0f591f0644787c0916b22dc45a4867916e219a40bc8b7102d202645b88088dab231c36a4873918e21ca410c8c7104121f6463887c90ab231c42a48ad91ae2352442c8d7110921c646b88709067235c419489f91c6227a3d8c8e30f61220e471888290f3238c43c486191c62182418c8e31061208e4718822907722b441d486d917e21b242ec8bf10b91efe45f87be90d72344435482f91a220ba30fc8cf0c3d1e9646787a48edb23a43b648e191da1db245ec8e50ed9228e475876c9143239c3b6489f91c21db236ac8bd0da9187e44f861e8fe7228c30f47f19142187a101c7f104051fbe3f982028fd71fbc10147b18fd6080a004c7b100111eb63d680088f571eac00447a58f4a0022917c21f0bde181c44988d711aa48b63928746a43f124422b437f87860dfa1c0c3c3070116062f885808a2317cc28845158be61452289c5f30a25145e2f98516893f17d424f50b3898e42ca21fc3db087d110e1ed84428c0b17bc30246018bde1802301c5ef0c053b862808ee0a43b090490f50f78bf243da30ac5f70c29479e11f91e6a3eb09048fa51d381a6474a8f8c3e323e1095611e8254a33308948cc51b78d0e46da8b8c3e122e145ce1f09172a2fb1b7c8be515387c2454a890c645224145261e1914882b308f40ac50cb87c2432a8a0c3d92281433e2eb90cea1bf012486f4257847a095a257c5fd095d0a5612082948533090414c429784820a5a2ccc5f90b3111661f0845888a70f84229445187c21142864c243219112a62fe84a8894f17f425344ad8bfa12b2273c3e309cd09d611f827484e308fc1384277847e09da14dc24105350b8e12182e285cf090c17344ef87c613ba274c3e309d109be11f826e881b0f7c20645358bf614d2299c5fb0a6514c62fd853085d7090c17542e584860b92174c24305d10a76120829c881f0f7c207440b87be102a203c3df080d10261ef840888ab0f8422a445787c2115a276c3e309d914b62fd852c8a5f17ec29746118bee18422d0c5f90b4116762fc859c8b3717e42cd459f8bf2167a862c3e12189183e2fb860e8c1b17dc30646138bee184a8f9c3df2439473612091cc8c7b18f48f951098bf644220f8c24303e11a7611f869ca45701048f5814ea453078c0a952278302489644a87d9918e1f62911c65504e909ce32f82728fdb1fb410152219d4e3e642808f86900f231c403487f913621fa412c8c71049487e15880a9053120164098804a43b019c32f840e81f303e407a8026a43745a490252198026189c12c52178c5e006c8b0516d899645b2275c3e309d548560c781bea4271e342f98f3309c6220c44288e311ae224443d91a903ea1452908c78d0a9e16f4902920f843e22740df87e9907e1fa2799c1970e4e138c2c04f2f8e5e0e6274dce9b1e5e3a5c27c8f328c1317bc304520d8caa19d2905c5570a9e14f45a446ad8d5a1aac31f52098bde)) (q (ReplayFast.packedGroup 6 0x426205ec06d01794ff623d8107018d4fee04e846f01814fe62f0819f0bd54fde2f085eb27eb067c2d053ef813a1a049f753f3866209d29f8c72f0ea54fbe2378440a7db12041f553eb8eee1dc43a953618dfe4d829f4c03d04a54f9e01a802f1aed4f8609482f505a64f841294157808a055c9f2c01d01bd4f8e2c291f0a7c3206c3fa5347a68e228a9ddc4670d021a7a40fc48527751fce169881f0fe54f7e022813102a14f76219856ea7b7003c00e80daa7b3005406d53d78c4a18b433a518d8d324632126c24d27ab44ac34d48818fde22049b253a986e64ea23d4c7a908814f4e12892a507d54f460ef80dea79f002c12c53cd904a1faa9e5c12f05d54f260af935d21fe06029e3c58509cd4f163de80bca787002c00b8154a783014c0ba8080a77f026c060535990fe228a673cce719ca4d6459d52c18d0e1102673c50b19ce150c2a58b3e90534b044145139a272093a9a3c5f501d6080a669d347215e334c25b8ac0a77b1fd43fe87f910961f0445384410182130c34d417b82f602029ddc58522a54ee628c93b780ba10329dac09d224d4ece04e80c4a76320a43ee8180a75f04ec36f82eaa75b092c9d5d39f01814ea60008003051e207416953a7852e0a54311800d04b14e9602490daa747026c06253a186e6471634191c4a73f1efc3fc539d83c242aa9cdc0a505294e6602983f6a72f14647a753958a3210b49c9c65308194e460988154a6cb152c9b2538f87861c9444f4ac395864e3c66984c315814e3e26b84bf157d2b0e5618cd5098233729c6d2a5049d1b6636e86d8a7171c943a453898f3e49529c3c6a709aa1b22963c0eb258d4e160fd810ea70702ac050848aa667089407393330c114e06069822703d94dfe8808180a6fb06a439c859ca6531e24994537b81da03bc01353798f364dba977c79525dd4dde0c793758e4a0dfa9b9c23111354dc637e834aa6df08ac308536d845e43d29b5c22509a618229b4c6ed02c20cba9b3c5c303814d960af86e90a2920d64128834a4c7172c9314833906622f29adc2c9063d4a3e25f8b06a46f48dc3a55263874e4a3a415c82b1139470e10f81910b56498c3024cdf86b24d6a5a4c35902ba1bac197454799be2d4459a85471691337e66f91c319f9336e6438c550abe2c3259cc54f0a9a2ce25a6cb4d19b538c60dc81bb1c614d8e9b18c830b562dea9b1c5a90b862dca5a6c55b16994d860b58534a553088c954535f8446061266dd35f19b61574599535f8a86151459c4b4d8ab215045a6535d8dd21c2261bc15d02be30da9adc15d25f9420e0cc81e6a08b470423690450902420a9acc55d19cd4d5e09c8135042d4d562df85c10b4e2e829a9cb130d322c3a9a8c04102a14bf63c682230aba4aa296dc19d0766079a8dcc7230b5e46e243bc50710de21dc44187df0b0207e40bf4d01833a085a67cc19d073933de0cf844b0b3d2b6603a92da95af0a6435992fc95a32b446808ad9098233e2568cad109ae130c67b4ad195ae12fc568534f8d7603f4256534ba696322a990c16126414d360b68216a697321c26b8aa2a3a30edc8e853498e4e4a329a3c4b3099a131455f5345833a3a7a33cc20f243a0e7233bc6770c4219e29a1c0bb043a133495c90d5a1aa04320b7c2250bde043c3e287c90f62225c0b78608a68300fc06b52018bde15140af92010c114cfe0288268a67b01d40c2533b8d1e0a6a99cc141043606fa98dd31b037d4cde3bb86f90dfe3d3c2ce533582c60d0a999c49d2663219c44b514985964522995c5bb04464caa997c12f05c54cb60b58532a6571544994d2930c094c9e41588e0a64b0f8c1f0859aa64707fc08753218dda0cb298ec44526394c7e98c8184a5634ac4432531d8ede1dcc2cf820f21c94c6e3f38836a51f063c392928f03814c663ec87eaa62f237c3a35315808a035a917c5c3245d4c4e0399232a62306442c0530f841e167a986c80705094c2e060885d8f8621223d6c28f00a21eb4408418b827e062a3d5c85d0f554c1e0f790b903da4c1c08f530984564aca983c041010a4b72982d0e902a94c0e02091d5004d4c0602092ffa3aa0222792d2370c0937a66f48f7b04f63c9297ec69121c94bee32d840ca4ef1cb493b52f987fa12a2968c21f0aa2050c9689204a5ef01040aa52f583520e6a886d0d904ae003488652f390fa2252978c56109cd4bbe2ec8612a5db050c0de52eb910a224a974c22b0bb64aca973c4e30af94b961108073021d49463ca9250a5c721e44488608a5c3192433a52df819e45ba95ac18f25694b760cc819b004d4ad61d392b4a5b705740c252d9833e07b296bc21706760af2431c88510c54b5603b923aa3a306748e852d38c124b4691281868f67065c39387b2a59f1dc43bb8756a59b1f0c45552cb8dee1e0a964c439258f1aa424e46d98db21e0a962c6a905554b0e8cc8897116a1b12960c8990c114afe01b80c4a57b1cdc1ce52bb8e5a173c3ab52b98b864ade3c483f0a56b1c941c052b38f3e184a820c3e520814ac643e8516a55f01d408752ada4a61b1a955c22500ea156c954c609244a0612953c7950bb24952952c7ff10914a8e03a855b02224a8686a8608a53f1c9c21c8582a53b43441a4529b81d6127a94cc7390b414a5e0a181808317062c0df52958dda058428b5293912622b43a352618d4a4982948c04501b1) (q (ReplayFast.packedGroup 6 0x374a0e1c1c303e607120fac7790ee61d4a0c3c70f11961f740c1c18703ea060aa9dc1f9037d54e62e192b922d20712905c789241554de65b8ab7098232f2546ca8d151254d625f8a8aaa67018c13a551981465462a98c1e5090d3d0624380da9e6b44641a54e3d9e6a38f42348f40a9cb539479a84751c7954be3c694f4a5c7138c971552d8ba61d42798cf312a5a109420f8d9eaa5b3cb42118da29e6336947a284211e611ede033916081071edc04151018dd6440456c552b80a253b256acacf15aa12cc565552983ca035aa93c0650a421032a92c34b06dd2ce62a88b38aa47003400a808eaa43016c02c834aaa3f1e34111855d0c1150be005942eaa3b0d7c5d4551b9d0a10d2a8cc1cd01ad545e233888ea9f70114a7d55158ab64aa2427c803109e4502a89c0a3039a037aa88cdab082e3cf2429c3ef249a145c43c8852aa1b2ecca868baeaa1f00b46cf550d87de2ed2a85c35906c22eaaa84cc2d0d32307aa83d2270c1154161f78516aa0705140c05501825e0b9aa7fcbab177a0d6457454fd83ca037289fd13f119148263939208a9f7077c0a794f9803a035aa7bd35709dd53d62ac8e9f9d3e1822a79cbb915d215145da40c78dd61c32061c0c70002030aa76c03129d953c6218805d281d53be2608c70a9db01fca75c7b7111d53a624290caa9cf23144594e399c723cac2378e369c7312042338e38a9cb11cc23d8e36a9c7029406d415783c2055aa70c22703cd537e02e840aa9bb227c4608708a9b702b414c54d9a82e2102a6bc6250c420cc49f9801705d501ee017807a8fe70f743f9424d8c8a09329f0c6d327c14ef623093bca9ab152c9e452d384464b4a900c22324014a8e11092a2a97b177c3ac50fb8c8643eaa46c55b2979506e2d2948ca7fb1e14a0d536780564ff2999c4c126654cae10f9366a5571e249954ad984422b62917c4d3255542562a19094a4170e94917493b843e24ea5a8d20b16a1528611294a0a9a704649a052e38a864b8aa68c035049d4eee32193baa59303ac964529f832e4a7a92cc4bb24b149262d8924891cb17bc4725155878e455246bc78d11ad533632394cca7cf00f49f35377874e4dda933c22b24cd33de2ea8cf6a573087c95c52778ba649da44dc22d1135222e11c888aa99f010c86d50cf8bf2433aa66c03d07d5532e04d868305190f6e2c28456817b0f6c04e80bd0f494c1e1139306a993112407b84a8a3bf017421791dea65b1bfc99654c78c9e19443c154018caa5002a0dc54f28355316375832ca9670fc4998d331093d2b0ea598ac2a987067c2ce54c18456183aa5fc2ff1b5552f603c835526bd52ee31786270cdd52de39894b6a97301942044dff9bfe108420d903a9bff37fc2098df4a96f067c27285d50b3952cea5994b7097a135467a54b7a9662b3425d8ad4a96b1a2422c54b389a6134425c8acea963175427654af80c2085a857d0af295e2b2425e8ce0a95f134c25c8ac69e1b3c3426984d1098a2b2a786cf0d15aa131c5644f0d89aa13246764eb19e1a3ac417a8e9c9e1b0c0417b8f0ca95b089c0778216a9570da413854a99b8e35ec70891931b45529e76e82f91fc152967ec82f91d9d44e6184830503d501ee13d913900f5522636c82e8a18f17f40798216927716ac3024939927224ec31f4cfd8a8652225a8d0c716a2431c29f8cfc8baf1a4405885df0bae115aa51c6b30c7d4c762e68445263a184c10282090b3e1de487254a181ca135c86a9198a93f039c26186a5093d5276118860ea93702bc2c68456a933029414d54978ee61de43a85495844e034c8c2549384520f4aa48c6a5284d523e2808d3ea91b14e446792eb0c05522e10f81bea9131e349ae54359a9a50d469752e38f1a088c9719364a90f12fc628548590f223028e1c78d2385520e25a8bfaa903213c3fe53c1805a4f02a3fc7530bc951f600e8458a8f7077c98a5417903608ec30f82d30cf6505aa3cc03f02320232a3bc1df02a551d619882e7002e4fcaa39c309285551c6184812f28df01140aa546d814a0a62679c5bb19e55096a369425163d51b62a1855d163551ae02d9469807e44da86bc22521ad1fce09486d30fe5519e0248258a8cb00740068150a8c7130463a48e980a223a2a30c8490f864efaa2fc4952889517602091eb02a9516e0f1831102a55166024831521b1515e375889e90bb21741f554558bee17ec2b55453a6b24d92a28d31902fd4a8626080e7044a4a84087544f8bf617f469691f31a89513609782e8a897490c36353e98c8e4fa2a24c705118a2282a23c48522e5511602a864d07e9510e11194418f1a50fe74f8604a87b057c11185450f1250ee9138604a8730d8447354378c6613baa1ac5f90bfa50ce058869108b150c639e85e4a85f005406b542d8bf617e48be542b825e0552962c0eb258950a610f919d07e1509e3c784d7233a4662419c72710664522a12c54b1971508e2fd85f9284304c4274517d87c645f23a5c7890e95507e3ca85dd26dd507639c81a9073949fe033927ea83717bc2dd88e51d3f481c38443b5876a3a7a897c793225d49f6102927ca8331e6c92a541786e20a6aa0ac05504cd504e38c8674a82319549f953bd813a1a049de540f8ca6102aa06c6330535502e1c191cca8131cb42cc54078df618faa02c62b22c1500e3488456a8030abc8b053ff820e) (ReplayFast.packedGroup 6 0x1c940c7874894af1de40d08a57073d1d26add87489443295c17545478a6e151a3c0c7810d160a7451080a9042d0dfea6281f906fd4706112925aa08b153c2dd932888db4704822846d090611fc823567b955e12e4555525b8176170492d4ad98abe2b62b3bc55f2ced59e688c936084d30154134567780ea060a935c5c924d545163c2855d228959d61af855d2a7559ce34c938aace304b40a8566f87f214d2940c5d12501209e40b88268a8f57642a348df8752237ab36c5ad239559ae25b8cf4acd314d42b7566786023b72b32ca57004d3a7e3c686e90a863a7ab31c13b09d959866f184171ff5597e829906d082e384ab2accd3215e2af2b1cc2d72c720e6aaa4d54921e953d6112878d09a653d2b25c2050c25592670696552015285eb24964b142e131451355c18ef21df4ae04b31acbe2cc459a565f89a212ec5a2565782d615ba52bc78102665582510c0ad2cad28762ae855f1439250e5108a570ab6250ab2ecfe105ea3d2ab2dc0f3095159660778068a27b00bc89e424b805e44ec12556578d160a72833cdff1c1a413420b9066acab05d476b5653a65a151ab28c657080d593e077816700d15936310964c969b0bdc7e44547969a151aaecd5e92bb154e610f9538ac9b188c35e564b897212cc50a5649945a28ec2588a1e8b97172c2db8ce8ac8f190ca7656458146028410b5643826e0e14171564180c2102ab1fc68b053158f60568216ab2f087cacb563b838e037a572cae5028e2c7ab1cc20d068d58de005801501bd58d602280df003a0542b15c3592c5558ce3c2855d0b7e1812b0ed61d0fa956862a885bd2b4158162719604a41317bc904893a91bf1c8c2db819111bd58c62d58191220958be1f1937d14a557b60af86e90aae0d7caf65077896a10e483b562d80b205b2b15c7850436155c0a1937eac53086c94b4b31897e2cc2b13c047012523b62e088ecac4b050c90850f9a1f25312213c4bd044201d4213454d8aa2153458149a79352269c31f543b8f1250ea213c3ef02be155494d88650fb2215443e817f084e13ec28956238c9e19cab10c4d32b91587e27286e0a08312c4820561d83221ec2b0dc62d0c661af28e5c5f5253e1c9caff48df837e237c8e5556582ba55929bfc15d0dd64dfa97ac2070a610b7e16f92f4ac330d1c1a2816722c1536e1cc94db073554ee3c481410b8654eab0bc15f2ac556f62e495bcac2b1e34b09470f8e1e2c442a88c86ac270574913513f8f161a6489f8706ac23063c1d191acac1f159c9b6543b844615440a285bb287558369128604ac17088c9fe43b3833a0ecc16b839aac1308fc1218344ac0f481c385553b8436181444a88930fb21f84a9d8180ac0b155c9b2850710e221eab01c8d30e8d58062f992490e4657fe44288bcabfb193c33854a38d6e528aafdc2df073557e63c28708abef16f40a186032beb48940bf55f38026008406f55f18bb64952af7d5ef18b2155458855ef8aae154c58155ed828a4dfaaf5c04502a157a61f183df0a59579e12183e30dbe18faaf2c923124a18fa4e2c9c3138a18fa4dec9bb137a18faaf1c2db068d489e2a882230286489c90255e180ca0d2aaefc145030d57760a2878b0aae061aaedd59115fa051c56e55d9a1a614ca387c5570a9e2c32385c70f0ebe1c2aaebc3ad175957561dd8752ab9f1e24ae755d381fe085aae8c1470a0d573e2df8600ab9b097c8fb55cb8b7216ec63455c9953212e454a55c7876e1d4aabfc5332afe14b2ae2c0a90531570e8f085a090c74a7c43192c8ab8316841068534a91b0574a4652b184460574ad0416181d6058495855bf8e460644adec7472b77237c0df52b187de1bb495855b18b8a0f940a295b1030156e63c492a8ab6f050c0c355b5983a0d9c61855b389c64232ad8c50910e21f5aad7d5730e1156b60a09596ab5702ec5b555a9897a132462e55a7912a21cc28355a5803a005c07f55a3846218562b08614ab43489c301559f82d60d2aacec785030d566e11892eeab3305041d492b90b86225444987d90fc205fc0fc948aab2f0ea4a9c4f25831e1faa3a5cf250e9556560b08514a46f170c95c83a9246d564e0a18145170956460a1814516c920ce1e28832a41f483c1f8558f89ae12fc54c4a8b84460884545558d8f1a3022a53d4a71e9507160e28daaab170eb4175831cab130174254558787620eec1745327878a1bb49939368ab0b1e242dd8604a5634ac424f558389c61452ac0c227218d55760ae83592aba031aabfc16509d955f60ae92a8aaef157c0af9576876b0b5c1da557b841a0d2aabcc15d298920a63c68828aaef0fbcabac6e90a2d55ce45688c29053088c41455718f1e1822ab7c15d030155b63c78600a94b529479e556b8b9e167a414cb490aba20a2835d06b1c2155a6874816caacf1bac1ac870ca55b1e3c9565565831e558e98c8180aac304dc10b555b81e6556aaafc4bb09a231baaaed0ff0309556e05180a7218e549c25455598352068427655578aba1e34881555582d60d22aa9c4d1153d55464628704aa9f005c045554d8ab64daa9c6c03d271941ae828841720d550563269414aa9743e49b45549840e14caaa3c20721e9551626a84bb1531550e7f88dd9082e3ff2aa0c55f11c54e369c694ccaa7f12fc5dc539f806a4efc9cf824eaa7b12cc5f841f38e3219da0e2cd9505f2)))) (q (q (ReplayFast.packedGroup 6 0x21ac26d81071a1e0114bbd8027012a029c21f8d4aaef704c42798d5eae935dd469397791a0e4e3469597730bde10b493f8d6b2e921afc0f986771a6a158c13f8be4aef35dec6b580412eea349c2fa85ef299a210442187a710d6136c08080890bea17cc026805d07e6350a6b5c4731ad55d262fa85ef2e915dd6bbc9774aef7107c2098d6323be350abbcd779299e341abbcc03708ea17d42f79773020e136c43588432eef465c6b55775a29a343a9c6d77304f6191cbba8101020e343c9c6845b08e203740f08d66aeeb191cbb9827b00a25a6ca7682ed08b611d42388d0f02ae359abb9c4211a795dc636982d0aedf1a04221576d8d4a16f4979c4bf2851145eab892f30a2d5dae3c783f0adf703acb7d565589ae130c65a4cd3acaa334c66784c119915da62e79372aecf097c06382812ecb202c46657638dea1e0a880c55f220150e611080732871500e0589402aeaf019cbab5761877e1d62bafc6670cc218fabaec011003e036abadca8100ea2baabaccb1700e62aaababc65f08155d5603c807714c95d4e37d8532a6770e2c99d57518c56188c33a574f8db20b9298dcb5900e62b8295ac18f26364ad2ba6c6db0dae1e0aba5c6f70f061b6c29a5749a99a21b426c5747843608745344b2f965e2af40398be0ae8b223c26fc4df10db21b44225743a2a61cdc348839cae831c8c2d78742ae7f052c0a680f8a5271e242dd87252526180291fc0eb247d5cf612f88b6ae77050c29f818122521452378c6f10dde18fab9cc79d06da5cbab9bc6a5098648eab9ac6e90a961c32b99c6f32e630fe48b38213095955d60af854b2ae95cbe1dc9492a2af494c8ab533d84424cf2b96c6652e595c8e3c79722ae5b19ac8b1572b8f221d42b94c3f9269d5c9e3c584d72e46225444b88c5116a1c14b92c7690d915c8e11284d70c115c8630b92cd01855c7e00f8456ae3b1bcc299571b8d4e039496a57198cb61e0a337d4c70cdd5c5e8d88782acc359848005715847e0af2b89c4d50986328ab88d1cd057910260308408ae1f1e2c36456fb8d524b1cb7d82acaae755cc3a2570d908e5332b85c3e1090d5c262ed9372ae0f017404657058d1a1142b81c6630cd2458ab80c78b09a2497279ac16b265a44243db8f34adff199c3309162adfb4b1496396fb90d22062b7cc79b21e95bde32984310ce550a63c794289fa707ec24e4125824a048c7e950958b4a42529efc1e127bd55ae396956aabc71be4af1557986b255e216fc73905bd4a6e354929aad1f1914a68560f8f36583aaaac6ff2aa91ede32f87b699ef1cd467b5345876e4d1205ec02b01794b5626a92d49cfb5a3cab84e779cee39ae7358e7c9cb35bdc72c847308f6395a72cce5909023fc2b7bd00f1ff211d472f56f58f1a18127f7c4611fdd5186a3083eaabeb088cafa56f388fe11c472c534da3aa4d32b78c00f002e023ab77c58903555bb629c855116115bae62e8c63097e3192b74ca4709c6293ab6fc68908a139f673e846308ea411a73ece7308ba39f2859cbe717ca132c5f04cf5adbe42cc67a84b919c55b9e056838f026e06aa327c64f0d795b9640487daadc70fe499656e1a3fa14042798ee2adbf42cc67a8cecada7131c6014cf5a16613142588cf4a9bf195c25094dead63016cb5c569d815e164c0d553d38c8e00f49e9553faa7e2eeaa9ed6b11d41520ea9e96d30996520a661d69d19855b761179184adb703ac8aa46598cb209c25a5c53916955b661a482eaa8971e3ca2583f0adaf4d842b656d58c9e521e32486729df7315ca438c549b7b1924afe4da99b7a3c6c77d8da89b7b5b5477d82791b795b566f0827b1ee93bee13f827d1df556860ae915f843e050cad04f939f26457c708553d97fa54f4601553faa7e2eca735c83f08f611cc73556d397de12fc5f656d188f6118473c56cfa32a46eca6556cd82be144ab65c3bb03e9092e028824aad9303c408f4b3796622cdab41d68319a14b0604f92c0ad8f13d427f909e9c3313dc70c56c5897e2dbab61c22d0776478ab60c27f04f63ddab5fc27d1df946a602a91a8a54b4fa495294ccad7b0c844138318ad77380c22e84731c0d5ae632c9160ad6f196415b9160a0273fec27d9012ad6b015411b809f23515ace6ca8dfb09f63862b58c4fb1ea15a6e13d969aac8f11ccb2353e5801e4f92b57c4cb17615ab642c8440ad3309ecb4c56ab97c22f9c25a8be2ad53377478b827b1ee15a9e66c853f1669337666e8ccead4b38347a2827b1f213dbe7b78db7ad4a36dc6d156a584fa09fc77a4f6f9ede3c4c13d8dd8ad471acc8a9965a9b6f09e46db56a189762fb2b4fc4b319a95a76b4e85590ab62be2b4ecaf50abe3012661cbe90a9e2f9264accc32b9a3252b4dc05122755a660288645227700bc89d8250ad2f1284070569589e63862041c88f0062020ab32c2432cc9598e36f9662a75b026c9d6569380723622b48c64323053e2602980511f115a3e3c7919cad1b0d649bf568b98ce15745825689a6ae13a2b43c64511d142b6008801f01bd33768568cdc99b706442d5948a96732ce466d56858c8e4e32b41c4bf19915706ae0856c998306440c78cc0ab8357042f14827825e0542154c32f104e0aa2a73c21b25d91b0ea7386c2ad0322d4361567f888a12a2b3ec0cb01a24342addc2070426047aa62c1431605496e1ef84348e93) (q (ReplayFast.packedGroup 6 0xc047e757e39d7a0bd475957e18a7a1c329e6c15d279a55e2befc4cb28515f760c783a703815f6e3578405095959e6b3c910ea59717ec96557d98db20baa8c6c7872319219e2e3961083ef10e43938197253e5f3c44481f710ce1272bebc2b522c1556e1c282eaa80b08bc05384ab0ee61adcaad936c89b7010426d4111855e5014303410b821607dc08857d5878a05743f757d3841a0e6abe8c5a708725f3e1f892eb0b055f362b39186af9709f438655fb8e6657eabe4c537230d5a062d19372a38313348e056738f0e59ca46dd68111b55f1e14a8297003a5772be2c3f92cb520164028280a587135c961437f874a0dfabcbc79d2f2d5d862ef9760ac7b0a54054963caf830d9caaa57178ab61822aa0c6a7277b1e3c9a6d72309ae4672927c58709cd32563c2954093c319149de4981a0263ada217d18724a201ac11585f70f464dccaf8934d085e524c162972f03a2079408a821702b627842b08676885f0f249a6842f230e1e8caf882bf249e08ac2fb82c5023204541b786770ac2021c0429689192a5eb41f08e7704de26044e795cd13ed325611e8243063d26064bf89812f592f8664a8be0aa83097caa0534d885e461c9b985632c1e5bc438c87a3045617dca4981d1022a4d32217d1870f4657c49b982bf24a201ac11585f7085e524c162972f03a207941d78115042e056c0b5816313c21bd4b0795232bba115cb8b91b1298d5c5e0b195dd2a4e586425486bd29115776315863305d258624f0c53713c22cf6be08e951cea11cc74349e193c22d0459e8b1906ba2bc24f0c9e12a43319c1af8c1e885f0f242175287acc64d824f0cc6518ce2c14aee8c1e885f461c1b589e124a20d9c1a687a32be20afc927822b0bee0b1408c842e93c3021402e856f2f8a4d84b319520885f53840cd819d041a420c03597c7250e1df4be28087085e59042298e771266278463295dd18cd27864f089e32f594a1e1a596b72e2e4a1abe3c19d05d224d631686250ce124ce49a8933004d2d0e2719364967b2cec5a08b43167a1ba427195f9290a1452be2c6f50dfe15babe1c47908ee39cabb8c1292ee15f06ba484752f7f120484c5749a0c611ec82955698efa5ac41a4524fa30e10cc92753ddaad2085a927c22b27ba184c0e580410bee493a9eed749230e1e6c9ee57498f36461c2b097489d2711cc74957bd9faa0be476457bb88ea12047a456d189e63a2a8bad17508f611cc73753bd806a4ef283fd07f2da241d42378e80a0ff4244747846320fd5ee631586230ce15ede24a96acaf6b18bc3138670af6718c43148670ae2b0904b8a57b1a65a1edcaaa556182c65584bd7c6f5068d0b6616c8342af5b4b740f357ab806606d4062568f8c8a4f54b474e9391aa11d42388e9282c31aa40b047a58d061a7a11cc23901361e928d4c23723515ea62658c6eaf4f130c6374d07802a341a5fdc4d717f55e96985888ead5b1174b5694ccaed7132cbb5474b8f121d2abd1ceb309f63f8a1bfc35305961bac392878506fe2304383437f904620c41bf53298b86087c99457a1833e08ac2e881eaaf3f16bc46753118b624c42437c4e30b5e141c467888310dd5e7607287ecaf371bcc296475d8ebe1d7427185150b025e66442887aac970db4b25561dac3a060235cc6b90f05069e2e693728347069c0d1577b8ae615b41fc977a8c1f08bc307577baef612b2bcbc36b29255e561fc9780af2710b42b7579187420d348d3578f87425e361b391a6af171cb43ab578983521ce41cd51678de615948b353178b924c5c935578783960542b98c7730ee25cc20d1c1a3004d5e163ce871aaf07083c25185a0af0314bc29682130efa12b2bbfc227230944061ac9100a5eb5be437992f4ae3f5c7c31f577d894e12a43be977b842614d2bbcc72d0b415dde3579622a61f129c2548779261d4ef69de9120a53306a494c564b87760f4aab5c7950b9e592cab557758e621cd431f57738d5e4392ba4c79f0ced590607984aca80f194c20353b98ca64eda9c6c5630ced35ae20885729acf004401181509ac7011c06b4d5f8f3618326a5c42f2771350e3ca936c90d71bdca03485b90d6216a69ec01702a134d625196409a570c240a94d2783c60c340a94d07801a022266cc0a701b5335e2b09186999b078498a4ccb853e0b1a421c05b280119beb7881508bdb0bb412944d980ba51e221fc01723c10f661ec8d6b1a790f661ec8d3c87e7028405390e487b310fc68f83d90a02358a1ecc43f1a3e00ec683977707b2341c2fa85f310821e9c216843307e50f6621f8d1f0076341c2fa85ef0bda358c1ec864107d6212442187ff10d6136435f86491a4e07cc69a82ff27d117b621f85011a3d0f6621f8d1f07b2140c6b343d9887e347c68384fb1abe17d42f885f30bde34ac42088430f4e21ac26c86bf0bda0f646a1851919b2173466b43d98bea17cc1ec864b0ce517b62f885ed0be617bc6668ccf1996161c30585630cdd34ae21f8d1f1a0e00ecbbb4d07887e347c2088d3d0842107c2098d071ac6350c32993b70a3213ec6af4d0f8086023a21fc43f1a79136e098802687e7341c6a1805307e510fe2fa85f32eea349c32397791a0e5dcc21f8d4300a60fcc3d388411ad6223a21fcd6b087e5d246b1443faeea349cbbc8d07271a34ac03383df047e5dcc2fa85f10bde533442088431096) (ReplayFast.packedGroup 6 0x177c516496992d2176c51858978a7e2512c4ac5390a7e2502c49c551127162461ef91ef0869602e2ab9547804a006c0108013123a176c499541f8a6e38b6af4877107be0f8c528d5470a5d28fe3538a3c92330f7c29b83e30a5e084c1f095e90efa12bc10687770b421dc4c2a80250026155c2a88a51147e2964a0f85d926da05444b48a311232050c05d84391c595f4e37a871aaba70b14ae951b78a5e1dc4aa3509b84221e0a76fc3e31dbe426c847c4f90a064152737d80b1cdd3b7e1f18ec39d863b7c27b8ee4a0871bd41a2503b900209a240ec12906e60b4c40e91b690b3104c24a980510b24fba232d21908c93cfe0ce839688cb119420889a90036004c0474f3b87c241fa76bc3011dd139e694c85e89333461c2f2446588ca009400981553109119681d82ed0c72189c31a862f07be0f842328f3f1e763d1424a89b1309261d4c2f84a70952266447e89c10ee60824aa090f51379119601080130c72189c31a862f07c20f8c9f487fd108e533422d84651cf2036caf99875230e26c44de84b3211e42240f084fb1dad40ee1f0904307be40ec826849513626124c3a985f058d545e34084670d3526a61ef90671351496e16b834506861ddcbe949a9a4b626a283dc6432a2d11961f083e308ca13dc83d588f8d4e1a94c46c9cf3092289ac45c6430d36445444754eba9d60202c44c7770ede1c6ac43c7910e3509a63268268b10b0f8c82e98839dd213ec84e588194064d84525587f878a0f1c4e6587d804218d4c3dc29923a161e62d38862b0ef174ca04587587be0f84b2d577987c20f8cbbc56e18a6e5b82c39c225021961c607290d5844a43541f8586f8bb65c2ac36c5c3043e1e2429c924925d61812c35d5f31ced617e1ef83e130815cde4ac896b06fe255a98bc21b262e27c24e4c5cf28110c9e15f8326891f0f8406985df091d0c9e19389c90582254401080132e6e176c7a0c0db1e815cde47e85a3309261aa8cec78b01ce5cda8c6c33904e927268ce88fd035a008400980d707c2272405d8a1a939361244d880e7139208741f082c11382130c352918d1437122c4d6493d927a4a644964a0587c20f8c502929914354c4e1f0848b0bcd467619382c1233a23f42d198490c72189c31a862f137a0874c2f86390c4e18d431789b1138257944b980e726264662c35d2ed138252444d852ed8c72189c31a862f13791fb610e8a3b141e25042fa80e70786063cc3487ed25d961a61ef83e302ba057cc33c9ff26c22912c32ca292faa61869b089f6a33b06b401080130bb203642ec8f4187c239dc4d64e9b87c239da481c90326c2243a6c7c20507a523cea8f88f294bb467430048338c4e18bc3394327864e363a31ec63d14b21e3c52e463d8f161e3452a4327b08a612431c80250c6a0f8c90c82c130c2618c7a083a1075e0ee41e6873b05d25ed4c1d863d30ca3a6c4c091f704f226144c78977132a26244bc897b0bea1a943c3832710656196012801302a9618e11483bd23c561861e48f4185823d04b9c97b49e83009400981550042004c1f08f4103dd363e010801301ae363a4f2c9dd13ca24a407397d4b0bf130426b8a3cb0bb255c9b08960b0b70db48d3540987c20f8ca045859899a12dc51d4d8f87c2123c23689ac92b7363c4ad5857a6120362c2ac6f32bd1614e16b8318b0a3035c245584fa5d2008400983e101ae1222adec1472b7961362e89844ae031564b80584b8baa6112c24c6bb07be0f8407e84aeb08f083410381eaa1370f8c70bd09b20b213ec7724d8f923a104400d801311ea022c03a8d8f1be637dc27d8d929be713e427b8d889b1f0f8c6c78e170a0637cac22c19f2649610e2e285ad14a5610635784a6b07f1cbc3aa51398f2e08a489c475b81fa1d6ac1ec39d072e1dbc89cd1392e5d60ee1b586f5068e0d1410a81672d6e1e0ac1cc6f5068a1954b0c56038e4649243c288832c0560de36d84e6b06b132c34c944a9c7b38e471e5833a0223d2c17d902cb0633fec17f8ec8b05f003c00681d1035560b6bf18ea105ee3c3ac15c7830b225fa2436c86d09b960a682998279dba13ec8465825815e1162c11c4b91979608611796f8b03f15740ae835926bd2fd62dd8bf4b03b5914ae95675875259d2ac9c4cf096a2a223a5c5510b761d2a573d59315ce051c590581b8b0a1792a60c1e1298153be55094ef19095a2eb458c62b0332ff42608c02a007119c80150f78ba643da918c79b246133ee2a88cfab0070594c015817997a133455b5815a0663af42809020b02703d4057821697e72fbc578855d17e560460b28530b01f1bcc37f836ea7e31e5c9f8580d9dda1404853580bada23a42c04c299052a1a3c1cd58078cb61bcc207580588ea00dc1f5530b806e4c2ac01c6f30a61600607980ed08a939e673c845d08d23a0273cd07508ea39e2bffc4c1168d5ff6b078088aff7177c24857f988624d3a214c4d12ae2225442a8428afef1e6c2b1936ca2af1e3c268855b22ad10a6268842891b7236c3a157f5afea5fdc53f807914c55fde03b807515d15fd65d78a9500e62c0aacfc6ff2b3d5fcebde8f36afe31614b31514987f2590241ac2cb229220d4990417b80a209f40bd4fd1890211ec7e855abab562a52bf7c68d0b16115abf6c6670de15fae058869105315fa6ba684ecafcf162cb8257e58b0a13b2bf1d7e305f2))) (q (ReplayFast.packedGroup 6 0x624c3b89c906e2627c29d83df07c26214ae0856d095e4d843f685ef0f1a087c9028893113a1f8443389e512011fb648a80bb0fd9272e4e589dd04be25da48bd5ff119d240e3c5910091ff05741ac931915b107de0fb863d135a07dc47ec63d24a24de2479c3df07c21a8c35284a712bd22f63c583df07c6623c45186e90dd6218ec308a288f671a948e5463d87c21764c4b848883ef26e40fb82c50f66627c0fb863d032e1c9c3c689ad11fa133411297d130be26c23d9c63d03ee28b42d6832713ae617c51d886330aa286231ec1f707c2121c2ef848b0042004c16280d683ef627c1ef83e107c618f40fb87b314aa293c84a8a47117a0c9c4ec86a92efa28f245ec3df07c64254523936114021bac39385ef0b4a0f0c29d9209113e259c44888e5044a123c48b47b383ee26e431e83c3313e0f7c1f185f10e4e1ecca6a941f114620f445e89ff26c2291427188f2917b17c431e941f313e535444f87d50a7622f44a0835902ba58a2479d311117b116c518970a907f138caca47b38c7a1ecc41f9875117a1a94c5148bd8c7a1ecc41f88bd097e169429d8a5c917b61d41e1989f0a7642544fc86eb2412123c4af483f8e4e17c41e1989f07be0f841f19095121e240c375883f113e224447984bf2efa243241fc6a50d4e2434c2488fe8f67065c39383c3044a135ca0d989f0a765c8c44885f10b4a1ecc41f86eb113e1a943538a353092274a41fc8bd284d1ece29d9723113a224411283df07c61ecc45e889f0dc614d40ad87ef01ca039c41f48bd8d4a1a9c41fc9f930923b023d9c53b2e462244375889f0d4a1a9c19383df07c20f8cbbe89d083ef18f41e1989f07be0f8cab681f7145a28bcc478a2b121242542f785a50e4e4664a2b8a288edb1bac4fb41f7b13e0f7c1f083e303ee62943b68a55149e4254bbe8a468edb07dcc5298490c7a0f0cc4f883f0be21c9c3d994d513ae507c48a876d117a16b407284cf0f9222d444286c7251a11bc086822112811ece39385f1309218f41e1989f0a760f7c1f085a70996180444c87b33142228a3d9c6e90dd63b043d98902907f14ec52689d52a8224420fbc63d0a760c9cb3686a5096a07dc52689d5122216e411293332942512c05a883eacdb295452789d9096661e2ab6d875314a55b4193966d314f1a9435489d8acdb18f40fb89b892330f7c1f186e90dd62462ab6c5f50c7a0f0cc4f853b07be0f8c5168a2f311e28ac84a85a5097e1c9c514956d28af4d84448945713ed07deb3685a7096607dab36c3c3313e5354b3658a58c7a0f0cc4f853b147628f451b8a270bde425426585a50e4e27e430086eb1132228cc51c6a7064e2742c4fc6390c4e18d431789c4b07b08a40ce983cb09f07842454ed5a712613a768c4131db93b361ef83e107c63b4476a84951d9962760a88edcb12f00840099251254e035aa7ac35729e9541e1119506a8531a9ca14589587be0f84c4b5225a44a5bd2c49c0e701ca257cc248952b103086c11088f49d8b0f7c1f186e91d89602e1d78f3ea71f0f841f1889f271e1c8cc05499187923af24a2c94513220d7c490586b8c72189c31a862f07be0f8c37486eb12724d844954945b0ce25141ae8928b0cf0d6c1b08c2aac67088cb195387a4824e1ac2ad85f30b1561e3d0972ea9ab0f7c1f186e90dd6619a7e9c869107a12d421c8fd324f1290e2f985f114854c4e07380e5262524f61f083e312794dfe22d937987c261aa9a3c3ad06ce0b5c18d521586c22622888c3a7242927e61ef83e313f24d8451a490387be0f8c4814ee187be0f8c0af815d310133f63c6853b07be0f8c3848cfd1d8b1bacc404ec187be0f8c4e6936113a5357e1ef83e30dd21bacc2e4a598ede0f4a524c6a9268d287e29d83df07c653549bf891994864d844fe453b8a7614dc48c9855313d14ee29b83df07c6246429782070a7657a43b8861130aa25042ab8a5894330b1448a4969ab0e478a48cc53b0a6e18e431386350c5e624c48c8939148a25a49bc8a4892d324644b086350c5e189c31c89390a76009400983e302a2050c498cee11d8a13c476049198a7614dc4b48d5f312914ee29d8919312a286229dc9190a76286248cc91907c624c40f096e0926314dc1ef83e30a5e081caf487711232008400990f51262444421a4931b13a14dcc2a8a1f126129262ab8a48903b1b4c40e589f8aa2627ac49c5ff0c72189c31a862f312a624ac50c6a3094d625e07984aeb1230f1c511588d87de4a6ac05ca4d2532283aa0fc6a50d4e4c4e51d984913ad246648c98950a762462716c0e701ca623229dce2d0a7e14ec4984e2d8a7a625c29b989092d314f4c4b49198a6e2864c2a8e2d12324c4cc058968a6274c4c2ab854f12814c4e52c8551128924661ef85372bd20f841f1852f041a1ddc2d081ad1232507c9894a23864e275a50fca1f0aba288a48cc0250036008400998a10bb2246449958a18a6e6154c504e2d9432116c716853707be0f8c297820d07c257a43bb85a130aa628a716c5371c5a286248cc53707be0f8c297820d07c257a43bb85a1123217a2c51c5e1314324644a0989f8a9e2512c4ec53730aa62742ad855f14b1627629b9855128215644a24a19b13a291429b86390c4e18d431789390aae15545248a193123583cc48589d8c72189c31a862f3125626e33682c6b13311a48124a3192ca) (q (ReplayFast.packedGroup 6 0xd9c4f3876313d11db63c287250a762304469935d2f221d1a3b1c5c50e4a0f841f184e32f3e415c83e888308ce234c3a14489b13e16843c2853b07be0f8c2448763309a1db4515886f26c228a4374979f2aa2221a437c76d0b4212243b1984d0c7218d41b881f70e760dd4c4f89f710de242446c93892f69236629d984d145627dc37588e1145221bc484837f13c60dc4012863905d617c43c2872507860f84aa383592bf2230444f86a3311e12ac48b8a2e90df613451581970b5e17c43c2853b07c638b443791fb2a8e1bac11083592faa2334afc486f8a76009400d8021002604f449982212d191db6244986f0ec712241ba895d004a004c0a88375064e254c00d862f07c61d8c4ab827723ee097c4a4476386ea24743b1989f07c60d9c4c0836112911d8e2d0989f06ea07dc1b8853b07be0f8c4aa973726c2258448e814510de4dcc2e68962891312241ba895089134bb43b189ad308a168431c8371004a008431a83e107c616ec8fd88d9064e0bac14e8fe71f820dcc81a81df09111d8e2d0989f07be0f8c3b18a2d136a4d843b68944936b14ec4d0c56d08c92516012801b0042004c1ef83e326c227dc499890d86b2582a3b1c5d50ec60dc4012863911b20bac31a81f70e76627c2d092ed121a1bac4d0490d864e17544a2890d13aa1aa43538a3730be293a4a2c5ef0f0a1c941e1853b2891243619383df07c20f8c486977d314e28fc4e8490d8d46065c2d1872530be245c48683a5133924363c2853b208a1d1c11288dd113220f43009279092e0b1448649178bf614ec00d8021064e0ee43d082c50f0647bc90c80ff13520c7c29190c08ec723642d0989f0a761d8c52294d5149a27fc470c83f2f325e7a46cc3df07c64d84521989f0b421e1439283c307c2236452294d5149a5e7c271883d20fa41bc451849b283e28ecc2f8a5491b30f7c1f193610ec726d4c4f9095137116861ba81f7313e0f7c1f1896b0ec64d8452585a1146661bc52d90953096294a2d0c1f707be0f8c3b1936114960dd44b5989f0f66168452988cf09c6221c43e9365128d16860fb837512d61ecc1ef83e30ec64d8452585f30b42627c76283c30a76613446c8a5b14821e344a247b38b466114c21476386ea07dc4b5876314b6613448b8a33308607dc1ba896b0ec6296cc268a53313e0f0c2d08a0311c2290448b8a33087208ac762853b07c24a7c443887d107e292c3d98a5f0c2a410451247b387861e2c3d9491783ee0dd44b5876330de296a470c5f11d8a14ec1ef83e107c66124c2f89db14be23843c588a310fe20fcbbe8a4a8ec707dc1ba896b0b42627c76283c307be0f842f7878d13a6294c2d287631122227c3518917094e29024e9d89f0f1a17bc0fb837512d6168476283c30a76611446c85a30baa2904519894589661804448889f122f1aa44ec48d983ee0dd44b583e107c64fd43bc83df094d1d8e4728223128d16861f083e30e3a1c9c9fa8a5286eb18e40fb8371313e14ec012801b004218d431783e3031e23644a2876314b61e3410f86051122224c3f08917064e0a744ed85a105d6280c13b8375037e04f48fb825f13290dd61bc83751f41168646c81f7064e276cc4f876314b6087c29d878d128a181444889170e3a0f841f1872714a61684107820511261f84b0889f110260d9c4e983a106f20f4c86192c51481274e46c81f7313e1d8c52d818f2c4a251a48bc78d0bde3b141e1889f13b2238635486a70fdb2904c2f8a5e8ec7627c1e181f70fda23644a2818f035a0dc429d802500420f7c1f185f7122e23843b1878b14be0c9cc2f8ed513b608c452085cd01d606ac52989d314964d84501894706b23b8410d81432ac5274e29d801b00421d740ad95d2922f0f841f1871d0e4e294c2e6859891c3627c1e181f70fda23644a28ec507be0f841f188e114826124c2f931d13b6297cbbe8a4314a61a9c48b8a4a91c3627c0fb87ed11b2251476289d314be3b542e68a5311c2276619389da91c317d40c783c307be0f8c35480eb11c2228c41e88cf14964d84501894704365f524e9c5f5313e0f0c0fb87ed11b22514762853b07be0f8c35288e111461f7c41e970b0b9a294c4678a4b26c2280c4a383591dc258a24a2c3e107c6168c2d885bd14a6251452d48d98b9223624a2d3250b3208143b78612925317d452448d9874e627c3c28725035a009400983e30e8e234c41893770592054481788d90792274a46cc3a7313e07dc3c287250e8e23743f388d9118a063c29d892926722514c35870892534c5c49449d3a4320c72480c5c70b9228ca3f6c9ad035a4dfa0fbc1f7139261dca0485a30fda2404162987507c6433caf983e1057e39dc5168a27139e28bc35492f2920307dca0485a32ef2083c1f190cf30ee2724c4f896512ba274c480894893a70f7c1f084b30952257a480c78d0a76180444a88c50f1a357c29d891d06c21c223f6c1f72812168cbbc818907c6433cc3b89c90786627c29d87ed12ca257447a878d044a1814266889d312624742f783df07c64804bea985c8fdb00840fb987700265de4107818913920f0cc4f853b004a006c3f68a2d12121e3410f92051c5a227448089330bde0f7c1f1920130c924061ef83e1098212a45134867b0b22454259890c8fdb1fb40fb872d0f2e57523f6c02507c607dc867801302a250242d19779041e) (ReplayFast.packedGroup 6 0xf842e689050e4624042c0888311a65d048cb848b10821e9c4259445258247dc3038fbc920b258c0a1893c92031e141ec83df07c20644391895f123a357c4b084a726ca1a8c9ac486787be0f8c83783e7092a125c0fb989f07c2284c4b5929914a606444b583d907be0f843b18a4114966124b2d84a913b6246c07183c7043a251c77088808edb125c2bb802500260f8c43384f70ed9219e012801307c6427c28181511dc5125e2bb83e707be0f841f1849710ce08ac3098773094e22f424a906f09ee41c245ec0d92e16289a433c0d9092e0f8443384871459219e06c8497120261141f3989f07be0f841f185bb20e2427c24a886730be596cbbe96e909ae5c2c4844867921e138c51b4497835a1ecc24b85db07ce627c29d83df07c20f8c433909d20de12542b6850b2efa243a433c1ad0f66125c2ed857707ce627c27d8867121a138c482486787be0f8424a984f1d9d125e1f383d901b2627c29d83df07c20f8c51985e114561e14391886709c628a49b0977d13ee289caa383c50dd60d6424b94dc90cf0f6406c989f07be0f841f1906f1aba1254513985f2efa28bc5149547117a21fc9b247b381b207dc1f083e30f6515de06c81f707c20f8c43385770f6615dc43380d907be0f841f191d920ae24342718911144e5df4514491187c6415c433857707c20f7c8ec890d09c6627c2ed8905920a617c4874905b13e2414487ca4113f228ec2448936920b0f7c1f083e330ea5df448789051489243606c83df07c20f8c5158a370bb661d4c2f977d149a2444482c4d72dd115de43383e701b20f8cc22906120ae15dcb858a2a92035c2c519486787ce219c480890507c6418482b857712c61724b17490583ee284c50685af20c124060fb83df07c20f8c94c930f23b22822433c0d903ee0f841f1886711fb39e4503486787c6415c0fb83df07c20f8c8ec88670bca4a645048a0f11e761d4c2f886f920a135c508486787c20f7c8ec81f7313e009400985cd0ec621bc271896302a2219c49e486f8c72009431386350c5e004c4b081511272219e0a18ec88ec70f7c1f083e30a165df44fc8a4112be58ac49b43e787c2412406c81f707c20f8c1f3907d09ee23cc3b187b38baa4a64503476387c60f8483e84f711e60f7c83284130a7642041f380d90ec6176c5158a1509c61584514476387c20f9c1f1907d09ee23cc27d8ed303c2122c2f044898dd624321f3c02500260f841f1848920f903660fb802500260f7c1f083e32f6a0f9cc2f886701b24a64c268a0923b211743b1848989f6054476940d9af6a0f9c3d9848910ce036422d83e107c617a4437890108ea41f447e8e7e92030f84824486f87ce1174230906281b3116c010801307c246fc47993892612117406c8e7090cf1ecc24497b507ce617c22d81f707c20f8c48092990bc223cc22e90608f675ed41f3985f08b607dc1f083e310de1ecc48092990bc6474443380210c6a0b0c14c4901941e12cc50447b387ce21bc1f087b31cd521be48083e72f6a116c010801307c246fc43792512712036473d845d1ce121be1f383e1237e2404bda879330be116c0fb886f0966282448b845d1ce257cc48cc3b7307d245e48088f290df5ed4c2f9409120221bc47949018b4616e42d696812812293247ec4fb03c23b4a479c3e1210918063c6860087cf0f9c2d0c3e120f10f9e012801307c60f9c2d0984d11b3414c84684fb313916861f397b508b623642d08021002623cc9c4985691e70f8c2f481e1305116862d08e8691b323f41f347b38bba116caf943e78f66168c1f3940909111ece3d981f707c60f8494c89a48f675ed40fb985f0f6624dc21c893c8f67627cbda985f10de1ecc46c843925c627e246cc53b07be0f8c4fe9361134121be526843914751ecec4f853b0f1a180444a88c52acd1d8e1f083e320fa117484645a188d2414a244c45b120217143d9896a87d30f7c1f18a0b26c227ca1f3c5b90b5a29321bac32730f907de24485a10c720dc4012801b004218d41ea862f07be0f841f185c506ea0bac193829d04ee0f9c244837507d20c9c1b880250c720bac22d81f70bd61d8c31383e1077239dc8a581e1063d1d8e1f4848908b607dc2f5837511b216821f4d89f0b4212241ba937f309a0dc4012863905d6171400d80210c6a0f5431783df07c20f8c4378763064e0a7413b88d907cf421484f906120e23f9c7e08f9b0da604a41f383e90c9a1a1cb5a48d987c239dc00d862f04ee00941f181e5273a40bc8fb83a5139521be2e287850e4a0f7c1f083e30dd21bac48c89fb032e21bc8ec977d13f11d8e1b880250c720bac2e287850e4a14ec31383e10f465cbc1dc834d2bf2232c4618875115a1d0c73b914b063e04f40f0850908ce42121bac4890b421714012801307c61d8c1ba98450edb05448fd437591b21d8c1ef83e326c212242d085c5313e1e1439283750786245cc2689610be61db444f86a307be0f8425388f312be259c3548953058623d448e94391291245e1ef83e326c2122422d81f70bd615b429d8f3b03c2621246cc76307be0f8c9b0989f06ea14ec6af984d134121be1f0886f24f2220c469907908e61d0a437c46708ba42623b1c4890b4217141f08763210a418423390a88ec70f7c1f193610b42627c244845b0f0a07dc29d85e90bc23a6c0f281e1310a40bc30583a52926))))) (q (q (q (ReplayFast.packedGroup 6 0xd841af8979242e10f21dac375065a0f5406c81f7313e14ec5168a0f312261a4c3b8a4d07ce245411093130f2e0ec4247843b069a0d641af83d313fe27bc10283b4891f0c9c0fb832d141e0f54010863530f6259221dc5f109350f9e19683d501b228b4c3b8a4d03ee283c8e9896503220dd40a1821b30ea28ec2f89869312214ec19389d70f2e0ec411680eb07a60d34ab14375865a2504c4f837507ce0f54247891d043e0cb4c3b849730d63cca1bac1f7125a0f541ba83d507ce61dc196843b092f125c2d285bd12c5125e4b285b1149910ee196989f0876250429d878d11ca481411288f48877125c21d81f709c624f224bc639004a189c31a862f00260f7c1f18496887718e401286270c6a18bc00983df07c610ec24bc93902a24d84495801b0c5e0f8c193827512425734493443b83ee24f444a853b10fa627c374851503f22244441857f0b021a1424b85110a1610ec208832d0ada14ec010801307c648648448f4d092a035cb56809d1d11141601894ea892f14ec285832d07c615b482a443b8c4e18bc33a43e781b2009400d8021002624ca196c3d501b2009400d802100260cb431e8932865b0f7c1f183e707aa1e54196843b0ac22942196c3df07c60f9c9b083d501b207dcc4f853b254e281c30389f70e5e125c2f883c50dd605741ac895d0436050c2d881910302558c3ea87d710461f8419681bf05920e841cd820d0a6a1df4c4a8a2701d60c9c4e7443b87be0f8c1f3936107aa0364c4f853b087617642ee860713ee2424c40895d0be20f140ae83591c5a126e0a1961c88770f5406c843b0c7a285221dc01b0026022c21d83d501b207dc01294bb1daa281c484849700ea054424d8df30286364a21dc3d50c7a10ea24dc025002605444ad44978e5e1e541db85dd0ea910ee1f383d501b20f7c1f083e324a25df424b43e787aa036431e925107ce10ec24bca2701b22574012801b0042004c499815102863b3221dc3d50c7a181c06c925112ba06441f38a291392290cc4f80250036008400983df07c26124b2d84a9139e242407183c7043a24cc0af888087cf036485e860687ab10ec1ea896b07ce0094009894702a2050c76e43d587aa10ec52d80d930de28ca21dc1f70c02125c2e485050876181c30084970b9261bc4b14497887618041f3853b092d10ee21d989f0f0a15dc2fa83e701b20f7c1f187232e8216842bd8d5711a6126c44f86e90dd6218c1f385af212e0f9c300802500260f8c2ed88d88c0310ecc4f878507aa15dc2fa83e703ee0f7c1f083e3141e6244a6a9299149a5d0483688d3271e126c83c443b87c210ec2d185af090e181a282c3e107c64a64c26895888770f9c29d843b0a0a1d8c3918497892e18042b090928c03181c1f381f7140a15ec012801307c618023b1c3e7313e14146ab85a10aee15ec24d87850bea0364012801307be0f8c3a388d3113e1b8c375849726c257a44fb856113ea180684b9053211a176c27d81511da115ee1ef906c8a0b627c3c283d50aee17d40fb83e107c6283cc4894d525322934391874711a64e3c3548a228877627c3c283d50aee17d41f3853b07be0f8421d8505312253544ff894106b257e4460907920da126c9c7450588760e8400d862f064e09dc8d383e70b421a040fb802500260f7c1f1905320da42348bf8f9509f608dc3268edd02aa0c2417687f31fc110ee21d83df07c64d8424b443b87be0f8c9b083d507ce07dc1f08a0f148a4a64ad98a4c87ab0f542ff843a887b25ec4bb83ad24b510ee1ef83e326c226d21eac53b313e0f9c3b185bb0c02225446281f707aa27cc37595f906ae25ea1eac53b313e0f9c3b185bb0c02225446288990f1a15dc2fa83e107c64a641ea83c50dd657e41ab83270876228c391898888771aa44ba43d587c60f8494c89fd064e627c3c687630a760f9c2dd8601112622b4ba087231122218444a8873113222742bb85f500360f5431783df07c661fc13b89cd0d5203ac963929b114610f421d86e30dd21b9437389fb0a6a24ac0ad82230fde15ec0c985050a0e3e5c321803b23511d8ec4f853b07ce0f8c1f081f714264a6452985a50c0222544628cfd07be1d8c50193612b66292a3b1c3571329181e06c81f707c20f8c5039299145515de2bb83e703ee14ec1f083e30c0e414c846909309ee13ec84b8edd0ec6282494c984f0bc91d8e1ef83e107c65df42b6460787ce03640fb83e107c6281c5198a2d253216ec2f090968aef0364c4f83df07c20f8c24b977d0ec6289c2ed88bc892f0f9c06c802500260f8c829908d09f613dc76e909702a21ecc2ed90be87cf627c1f38577092e1db42d188fd0c0e13ec43785cd10ce12543b188f30f161e143f648f383ee627c1ef83e111e628dc49e965b3102485450f48f3804a004c0a886390c4e07dcc4f86350c5e0f7c1f084e31496282c51a89611272596cb15988113f656fc9a383a913cd219e27d802500260f7c433486f8aee181c27d876d092e0f9c0fb802500260f7c1f083e30bca4a6450788f314121254433c1511d9d181e3b6849707ce07dc1ef83e107c641bc24a86070bca4a645078a0930be596c4374607b13e219c2bb83df07c641bc1f38495092e1db447e87630c0d23f606c81f707c20f8c47e460787c6009400981511dc600ecc4f878507be41bc20984951aba168c06c81f70c6a) (q (ReplayFast.packedGroup 6 0xb0c14f82c711fa26ec16183c70486006411e823f04820044433890912de271c47c88f70f1203941128089121624344cf825f02ba365c6d78dad05ea0dcc4cd89a311020364c0589c3136e25342ae9630921b18ec12186290c6e08fc318959f136624344e2890f86d6410a486c15f06c21ba4aab490b8586090c11f8db304be19b44cf89c32b3e50e44d9490991f225bc483c07311ed241611e823f04823d7413d8f0091ef18ec31486370c625792433c90510ce23dc4be8073125d23de482886700ee01d448f486791ee219c483490591fa26ec4e38789058618ec31486370c6223e44d380e5044a134c08787c9112e5c5caf248fd91fa271a480c719230d23f68d382c3053e0b1c47c896f046218a431891870e32270c33a87850c2a26cca1c892291eb0dac33848f3853e444a46cc27d1ded2206b9c8880917b567c2b64881848608f41b68d67062d125e4cd89a307462532195c99b138e0e944d142c3858625ba194c37d06520cac8d242c3932e0b044cb8881137e0b0c45e849711b25ecc1b6836b00320044044824311f2268c4cd899f12460b2c0398dce91b3006411e823f0022236245ec881137e0b0c1e488f285870b0c4cb87b311ea22f448948f58586265c3d984d7098628e2479c2c3132e1ecc11e823f1ede01ac47c89af137623c607386a511c31e3c112923a91b302247b748bd897e242a440c2bf132d21beacf856e90cf01dc03c88f085871e8c1614497848609041cb8399041e1de4b8a42c3892e265c43382c30f665ecc31d8023003218c400885672ffa183421a85cd081e13b497a48678586218e31486310ce520fe2e6845885871ecc00f8637047e090400882c30d621e7c97482bd01ae082430988338b9a11642454497932e125c4d5482f847a08fc3fbce431c6a09ec6b947f38f36184a24bc4970f6618dcbae801f0fd3115473b44978c6e1ecc00f8455058603c4b8a87730ef239dc8568119250249449b684970fd226fc3f6c699138d1fa611e8629047e18c46d487190ce1125e31b801f08aa26344c18987092e41da3d9c0fd0d765c523b6d799119d1d8e1e286ed0f0e5802342c6ed11c118f603981828c73618c6b3417d844201cc0be4635811201cc6ce462f858a5eca313cf7f1e4e09ec6f540d983520362303c6b50579180611185510c1116861b3972e8aff004cb7f91b48af71ddc3b883ad1b1e0e6a1f7c3ef10c221e424f87692a0915de1d7941c8a7705743ec8825030255e409e935a8a2b191c210969a89e30e6c1cb868f28d912beb9a94852ae9126e0f080a72521125e4bf898d0d32264a232c4d709962a5a1f4d1fd2dc2620a1f3d06707d20f9c20f84151bf910f600987330e6e5d7a20ece551fc246f47d043e987ce37b420c8df087cf1074212842320710f8e27e84f120ad0f862d885c90b7a33fa1eace63205206dc75c40d98486090439c839e804b15cc996401ba4fa079a009c0d90036009400983e307aa0db4b9c815113010f564ce80130a76119406c802505da05541f1801b07a90f7e3c7950687ab1c644c043bf88265292193c25f1b6107de376883e811716f4b08402181c612ba00dc92501b2008400d960f0c4e18bc33982c5003500860fb834d01b218e4012862f01160ba401086f5064e5862045c3bf01161afc419408b877e14ec04589a907be0f8c1ea93610ad50f5600d82c514020d544c743bf83ee009431c83bf05d603641a680130f3a4864b97815106390efe1ea83270036022c1df80d930ea0d34313921706ea56ec8a580d307c236dc4e086390c4e18d431789b1097e26f21f0c98f13162614bb6894887ab14ec04589a901b21c5400d834d064e485cb9783752be656ea1dfc66d01b1022e00d811907c239dc50d401b80360364193989a804300844bb835112f100861ad835513b9006e4b980d9064e1e741639219242e006c009808b069a36dcc2f83bf07aa004c0108f4087ab008400983e1090e54a424543bf8042004c1f091a72926614450b43b586c60ece41787f683ef0d3406c879d04ee07da1bac6f506910cb63c4860484ef0ebca4941f7869a07dc1f183e125320094009815104ee0eb48d384970bca47ea13bc34d03ee0c9c1f183e125320f7c13b9361065a0514012801302a2189c01086350532096c1ef83e107c63b247698ecf1d5654f476e8687013e3b44bdb432d93e225544f489e704360644924986d111a27bc3f491a7074249aa13bc639004a004c0a88327003618bc1f182e704ee47dc1968351064a2554bd181431d590cb631c802505ce189c009815112ae27740a18eb305e2096c75041f781b21e7419380210c6a1cbc1d883d3040a0a641ce40d987ce0f8c1f081f7253210f41ba83b50446627c3c6832d0a7603646af8497287d03660fb83d5268a0b241ba83b5313e14ec1df80d9065a14ec31c802500260f7c1f1815505ce5b5cc4240d983ee06741ea93450e5e03641d989f70bbe44e21dfc78d0dd6057487c41f7887a0dd41da8223313e0cb41ea80d903ee14ec1ef83e3140e25641f498770bbe28342d288e5112a1f6424d8181027a051476f89df0ada0efcc2392cf0a69126e1ea848f869a618a1f4c37503ee05740af83e8887b0f9cc4f83b50f1a0dd4196853b07be0f8c9028895118a489c968815b00d626a42b685350dc61c321f3c32706ea07dcc4f834d06b2) (ReplayFast.packedGroup 6 0x98c03d8019002223dc41789c306c25ecc16288f901120f24167c0731b61098e13182cf00f60eec4e342cf920a23dc47782cf06c219b44e1490591de0b1413182c304be01ec121823f0772267c47c894d2b3e20bc10e89b31246270c039878511cd23be13182c304be267c41797b2859f098c31486310cea0b3c417c243047e0da482142cf920a0b0a166c77126d90a262dd874684c7247c161825f04c6090c00c823d0c5208fc3188241002223bc4cf899b2b3e26cc48e90431236248c4e198671346152c317808911f220bcb5480730cea10b46e08dcd1b36375c144809b059e0b349f382492351247e161825f133e247c48e807b133608fc1218019047a004482189230c5e022447c94fb00e6071248fc07b047e090c161825f133e007c008891d208618bc1dc80d692370b0c14f8243047e18c4120891a923b0f2403d491b868658641068777073d02de05b848a892f154424b43798aae0de2045c21f011521663218858922f1baca7a4913874260b2488c79d307524361119716920f088c8ab48f5a15e334a44ec5652e65220636d924e8f9703ecbed4761826e556a3a4c79d2c950b660b182d88c730f646ac463587b2354207cc013053e0b0c07c45f18aaa56c229dc3a70e9113d610f920e892f086cafb437d843e56621bcc35f2bbd0dde67a8cdc865700d49d64329ad46590218bc21b24d50ab6208962085530ea4a9d42a7843656b2152c789246d0a8e2f993268543134c95142338436451206cc35915b102de24885d508b102367af827b1b8d01ee00980d9016e023416288f924a226ec15089ab099a1e4c03d863b0c5218dc318915b2e3e245c06c808d016e49444dd82c511f2089403d823d047e3c7c1198f78816f02dc152807b0586090c11f896f04be3d8c1658911133502de046899f2f2e5eca03dc07b054226aa03dc08d01b201ec92889bb016e132c48642a1811a52f406c407b816e023406c807b01a65fea03dc9ab0546090c12080d91e5e268c05b8101011a0b0c1e3823d003e08fc92889bb0bde1e3c153837706e63d947ef8f0b054219147e88e53223a373c028807b11d2088c900971713662274acf97d5133d0a9e4d582411f720a9c72784811f610a9e120823d1e0608fc7af801f223a371c13d896e8547243405b410981e6439205bc8f912de023406c81090f26456cc3182a5054e0a8c4e189b70be2065c16180e5078e00640088089016e248a151c2c301ca0d341e38243047e270c4db899f0be2065cacf89b30546248a153c08d054a006400888812f2e02244cf82c3048608fc12f899b12460b2c0398dae854b090c12080d91e5e268a05bc221279a0dcc05b42a38a96057c1108073263d09862ae951f037f0d6429d8894811b023406c81bf254e42b400980d9254e26ac31d86290c6e18c4093971f1ced06fe0098011003e035c04680d90c7618a431b86312b36049cb8f8e771355049e3ca92ba816f0b0c11f824104be01cc6d6408d811a26ec05b85ef129a087c121824101b23cbc4d1818f05860f1c11e849706e60de4440892313861e342ae8127069a0d9c4cf86eb0a764f3415288a0824f0364121823d0c720c5a05bc9bb0bde253410f82430482036479789a3031e023416183c7047a08fc0938ef11e120a8c15081bf137e1e3c19480b7133d06fe11e801900220b1447c896f0c6a248a093c9bb129a087c121824101b23cbc4d1808d058608fc09382611ec60df4162822d137e478c353878f069a16f40df8819055a07fc31d86290c6e18c491395e4837f20f43f388990f1e087c121824101b23cbc4d1818f047e5dac7bd81bf0c0a26ac2e989b709ea4c42130c2c304c2090c11f959f13660b144df878f121e25bc49189c304f209ec47341279376253410f82430482036479789a3011a0b0c144812704670b0c11982618656267a119c243047e567c4d9890f12de248c4e1827904f61e3447341278022007c06b88f9129a090c06c873d004608fc7b18e4501763df4322927505da0be4489410999960b0a05bc90f2f6502361618243047e0aa416289bb12de23e4072808d10320aac153876104be267cacf890f1366248ca1c89c2811b03644b782c511f2241c16180e50bde253410f824304823cbc4d1818f11de0f1c31d86290c6e08cc11f863111321f2c101810f0212133426980b9016e269c33689c311ea3d747cf808d04c2049c92b48f58f1a253410f81bb0c0a157449142a992de090c12080d91e5e0b0c14f823f058e26fc11686a723c60aa424b8f5d11ea241612f899e85530d34161888106ce248c4e182a9133d0236120823d1e02006400889051b86023420894cd1f590aa612f815d0dd60aa248bd02b08ce407a48ac42d2c8120fe41f845492171b4c9d493e08657097c4b740d98586090c011823f0482004406c82c5121625bc4e3825f0656602c4a6891111ee266c1d481411227053c751432b81b20b0c485896f04be0b14121823f13462444195899b05963d8a488c8812f65242e488890b133d24464cf82c312221a9c1e38243047e567c4b789c71246268c4d987870e4a17cc48789c30dd2228446283612e69243e121823f121d23d611e8629047e18c41208f5d1e0209e447a8fa292230364486c2c5137d242e121823f04820e641cb87772af524263b888fd840e0f4a46bc25f11ad219e11492d881b3))) (q (ReplayFast.packedGroup 6 0xb444e343f59a7e00ec4e8877b1ada465c42288a710921f0c420884d0c86278421b85f9286a344404d911b29961afc89980c085a3048c3bd85fd041653c46a2849513a208543d3881b1096517c1fa8d2d13c60b421fac61d0c360fd24f1c323247927863bd8d3f08e635b21fac441000a0fd24edd4cf04151dee3bd8d5313b61deca2a8d5293bf154465c49dd807e04648b580da93b710cc10549d9a24200d49d549d78c5a1894339420b9a12082c4e8c41128aa275a105c9d913ae2744105827f0bee17ec2fe91e90ad619b4a418d5a93b32744105827f042a116c9e98d3e8417082c694407d820e11d403e45f987c235a42fc85fd288d274669b89d113af1dec6b249cb9a46508c689477ba91e34fc69084f3284635823bad6a70a721544599425b802a3332108c30b02b1082e10592230422272c2fd85f90416192412d800f09d21dec6b0420b84221dd410583d304221dd42fb83e11ad217e41dd972f0bc9275600790da8ef708542fd85f9163a138c58d4211a29a056418790df041608440f383e11ad21dec3ba85f70bf251fa4e9c36d02b111fe2409684842b11fc10a8d6509e634fa10ac21513a31c648f449cf80b6504223fc45f1ac21384a11847e938f50b46984215842a34da3bfc01d0535085610a845f85da056210ac2ed08be1dfc09792f7042a34a413f8d08842b34a422f877f025e085417682fb289e34e41f08d6903c617dc2fc92f70bc6342422d8d3f082e5a123bfc9c71a61085610a845f9a520bfc6904215869a1dfc10a825d069208dc17683e11ad217dc2fc9423138e273c22f8d2905f635846988d451a7e34e41ee812f265e193432381e305ce0e0c2f285e31ada1b44697873d08b61a0c89149cf869a1dfc3ba8d650e3617dc2fd8b50939734dc4e58d20939b206cbb849cb82ea34224e4d14d1a25271e1788d28938b194c20749c3a0761fd24e0c6550ce5242e1b9890a937f50dc22c49bd86620dba286c50d228126ee08397a4936f309461385a9185911fe2fc85fb08fe45f46b0445f8bf617f4216940687c30f842d1877b0eea1d421f0c45f0bee17e41f089b70b4a16bc5d249b78bf217dc1f08ba10b762e7a3abc00d003a055222fc45f077a26dc2d787570bee32224dcc7190ad926de4dc875788be17e42dd85a5077a320a22fc5f90eae117c4d9c5bb0b4a320a22fc45f0bee17ec2fc8c7709c631f222fc45f0b46082c10881eb2846353a22fc7570b46084422f9381136626dc4dcc5f70bf231f24dbc5f70b5e32224d9c5a50bf217f44d984c119e526ce2dd8ad28eaf168c3bd87750ead117e2fb845f18c617e422f85a518c126c64d889b319d126d629c8551167526ce2d78cf0936316ec2d28cea935f057ca8349ad93562e642d48b90935716ac2e18cea88ff348469882f91a5111ae00593d888bf11fc22f847708d6351a22fcd4908be355223fc5f90bfa45cc23f8d3b0906342a23fc47d08fe34324d4c54f2409269e2e48746934b173c92a49a38efa1dcc38d49a18f1248ba47ed29f0966220c44895ce8af70d9c2bd9639068e1dbc47e499f8f3a23f4bd7499d86da5b0a4cdc03f25fd265e4cb854f0aa22be24cbcaf50aae30124cac7a12e99264e3db932c931f0bac17383052839256e4ad81650a5d263624294fc93171cb4a9649898de61c6a4c3c78f0d9126167e38f1305f23ad21dfc3bf2fe525fe131897e909f05740af884e9307098c4b741e98baa067c0f4497dadda2c3429f8c7692f70194a5749798cd6199431749778f1e49a20f4c22703d125d6035918492e71e5c4b5c3bd22b5259e07d802692cb08948224963819e53824b0c0d329c1257e26b822524692576261953492b714b499686f705cd256670e905b084242424abc72d0ea52556051963a92a74df4a74929892a3032c08f49498b7e60d24a3c22100ea4904b87484f909e09a24a2c6572e3121c687194148a0f1c2c283887111851db63b681f68027004cbf644db8026136a4a0c0132ee921ae009886a8347004c0d1493d80265eb249cc01325bd24de00992dc9267004cb96492d80265bfa378c0130de124ae009973e924f004c94e492580265c0a491c0132ebd24860099664923f004cb3e491d8026528a48dc013260d23e6009937a91ef004c8e348ef80264c0a356c0130d590a460098290905f004c8c84819802645ba3f6c01322c518fe00990d08c63004c86940278026009a317c0130c7d18a62d986a50d321e1c3918fd311ba1d0a1bdc5512a050b3ea128c2a8047008c0088154854711bc2408f8084c7098c03d8019047e004431782a311f20f24491808906aa0b3a151c62f0c7618a431b863105460d54af242c3888a0422151c263105e23bc4d1862f058601ec11f83bb07920ee416289c7129a26fcbd987250d4e1e1c15189b306f626dc2db8f732fee17921bdc2c52f6620bc03d83bb138e26fc3c3862f04c623bc4d1872505861a9c15189b30de608fc1e48f750fda26ac1208f5b04863d841bd83b9129a0f3417686290c62226c4dd88f71032455491f80e3135e111438d84a9120b10b4339489b8b9a226a47bc7e7113208f411f8eef00f60e8495c932b097e27844d784451ed923be1d6807a905f18bc4cd834f04c601ec11f83c91eed18be1318243003208fc008899f105e266c48e904312460d6c31788f901120b3a417c23f133e) (q (ReplayFast.packedGroup 6 0x3240678f2e9e8f0fcc2074f41863e3cee27583e89e670e4c09b82ea9e5f18fc0138217026e0d2a78fc31f25b60baa6e3d27d230a371a784c5f702a133ce4638cf285ab247cadd412982520b52713c03b1c4d3c0697485729cbb5bcc80684751cb93bde2f2849089bf601423a84de804b00942b84ef18bee57aa770c12f061a055276fc4590b1a124276ac0af03461162768c4210c8e09eca954ecda3fe5dc2762c55d28851ea67c184671f151a1e343809f092a1ea4a2f4ec18c5e351c36c961890b71a3c1f044dd892a4fbc42d84dc9c23384413f8f489d6b18849e74ead8bc6255c2f54ea386160c3c1a34e9b80164a12745c6510e013a263c987529cf71b6418f4ba197423b726aed46528f52d260ae93b1169135466ae8d509cf35acc21096b3083640fa731cd470695394e1ac835f1931393e349862e9c8b02b414d4e2d8e6e1ccc4bc4d098caa28cc6844e298f161c32681c78d0f0a340a6fec6472d223d626f9c4ff1dd52556022895485a30b441f04d219a4237826f6c6532ea5357e1f089598bf6357a212c959084a37e420f8e10884b108c21290509a5b34b44fd4dd7871a163cc174939819224e26e1c68f1b85373e2458491089617926e6c03f2a32266a69cc0151a71371e4bd840e91bf050446f4dc387160a5a6d9c9e923c136c622490e4949b293425182169b5f25ec2064dad946609ba507c777070e0d2a236ca0f08d91d3e3a6874e9b2f1ddc1c383469b27017c13a4d8f819e34226b7c79d07c1344686c8257001634426b6c5372ca535a63bd82749acb0ce41f0495b83e2256a6b0c503144d357e399862e8df74b2c37d862e94a329447aa474b84461d2a4b2c22512ca1d949fe48fd8b7e23f26aece291ade05e46be4d5b9282587a6acc5852865355e27d8e8a9aab27a46a9c9c923c11d3e3a783e09aa338a46b94d4f8bd6606c2454d4da1de352680d85031ff513fe28084ff20c1351e37e86f90c5d35068b68d409a8b1a341f04d41899a2b5269fc5572bf134eeafa890c9a7300740b64d378aae05140c14d31a6e615b2697c6d9219134b61c482169a53148c0b64d25a8da188c8a54d238dba1cea690cff90842403a526c0651499346e6e08fa708423e9268cc14b11f1345e3508e7689e3029427882949a2b028c06b4d1380f61e4c49287529a23188413a4d0d8cba4632685c7910ea5342613a89370c7e085a436c86d111d34060ed81cf042d33f60528691239a254c22c4cf382da085a675c6f10bf9036e4f780da99d304bc01345818236044c10b4511912a224443e88830a22144c3b281f90b01337602b958899a7334c532814714c1334e0a1814514e933368e493be9723250452e42ad855a2e42665c6310a6916760d1859c993f5b2c2fe4c8385fe3d525d0c2ff1e952cce3a09098855b0ab45998c50855b0ab425e8c6e9723572454f4b3b870a06aa599c4c118a92bd63228eec94931bac5244ad9acf62ad2569c6d905cd293e5278ad30976608a569ca4f196e134465a4a5f8d9a588a52ec68d08b116562ca909a922f245c5474a5b872a0a6a40ed0891fba3edc813881d20e929567a48f470e823c822cfc9410b3d0a761ca829c85a32504168444d887a0f82059c8f9004e13bc06581a3089a02ca529c7a113c1294677482f91fc9293e6538ca3097e32920d2c1a50342009a526c52b25f5292e7f881791d7d245e6138c19122e3072524c25f06ae552a523c8f9023d2916a0e96629487088c03c8428948337ac083902c947f5f8c7934a3d90d6576251dc3c502ba51422bdc2d7075a15ea51cd1f5091518463ca85cf0c2128de07c82bc946b0abcbf54a3380c6017c10b4a31841e45c486286b3095928be25f8a6c937700c423a89ba945b01640428057105d28ae25a97a8945301042fc4a27a3f63b8c27b8ec8944b1cbc511c3b10ea9287e2ab9296943715743c6956721fe607a50cc0ad042d285e1b0870a942b1c941d393289427039c35292d4942308a40ce83af03cd283e22a84530d1a16724cac3b1193d0446088899492f704444bd4a0d82224bfa4cdc1111335251608889448aff04442bf4a0b82225d3a504c1113025281e088981c940b0444c154a0382225fa2500c11127b927fe088930493fb044487849fb822258f24fcc1112fb11ae608886b893ef0444ab049f582225a224f9c1112e9527c6088948893df0444b2249e982225d324f3c11124952796088976293c70444a5649e18222531a4edc11123692746088912e8db3044436c49cb822234024e4c11126ad23be08888ee938f044498049ad82224b5a463c11123a920be08891068f070444463477b8222479230dc111231d17f6088882e8bf704448a345f9822243ca2fbc11121d10fd608890ea87c304443c142178222085a168c1112e9a53da12dd72f04ad085608881c721e5000e00380030181082e9aa89ac822304444ed825b07c1044669f86470ef6044423a8037042a096c10583eb10921ffc9f4420b8bfa082ca78877b1a7e104c20f8d4084b7082c2fb85fb07e9044668882d10ef634fc10585fd0bf253c412d8d1b1a32117420984950c36533442087a71096517c9608d151a2e016c088461b85a227221fac4330ad50f861688d3f139613cc692425b841600fc1f08d690232096c89b42d19a7e13ec1fa8d3f007627443bd8d6d232e21044f08d4d1ac2) (ReplayFast.packedGroup 6 0x13fa920d1cd21cd48ee1628676a46f1244245858b14b948d638c9820a41f483c2064fcb858a43f2749c0b720b139c67e582f91d71235646a8e931ce14726267966a9ce35f0c82f847b1ce1411ea9e8f36a07b182c8e485e88d0f3e147d9903d0d0e411a917c04103ae072c50652198aca4cb2579c55715e5485e2b2971c9e57132c25a8cb49e5327a44bc4f058f2224cc3a946078c56479c3034ce59e0a54f47968f290d0e3caa571c147028a2b8a59fcf3705ea3f5251fc913147d26d64da8ce50a7e2cfa8c6d4e5231948566708252a41f46c44a25209a806439a900c3fb088e18ba889c20d222507760ee81d1042d47fe26296d2a3fb131465e44b9990a12e463851fb89525904359949aa3df09e4b4251eb945e135cbff51e980f6077c6b351e583b2073410b4bc5826e4cd258acc2b162a30ac5e2835915d54756943856ca3a70ba4b0d89f0a3a3542c1aa8c3ea39712cc63851c992820f82513c4ad304913e68fd84f9144d471ea908af0962b0d8458a51bf956a29942a28ab0a36b2fc422851a98aa255f28d2c595215d04de09b8133042d46465f88456965b0d3c5964bddb0ce0d445ee518f977a547457446898d121a3430d97b8a31b3cb4bdd8e3a9fa71734a0c4cfb934633ea6a2cf53299932de3cb8fd297e31a246a24b4795022f4c26b8bd0959332dc5644b37a1662fc42688bee96632cdc5988b4709722d3a8bfd6b12c8145d648e9640a2e716142744ccd8d0633328b6d6a117e132de8b68acb0982338a557ccb7099e12d45574cb7956e12dc65b4bed97da2fc42618a86999f33d46675171995232c425f8caea2df54dcb2a8aaf097e2ad28b5c183044658328b1d30b300929be65e84b3196d29ae4f28d68945f29bc5178a6a93bf14fc4ef5157983e2ec41ad8b04962b0d5c58a514f8f3a26227b3ccb1155a135c6574ce1807a3382720ce411fa23d9a5fec4c709622ff2814c6f1310d3a0e8148e83036a3b628a3d34f1a2d3a3674681b51dc9451631586230c6628e289cc56d221e5fc49b051378e8206ecb904e278c56188c3394cfb886259025a5ccfb16962d3a67dc53f19f533b601b8e2699c300d401c8e2a95932b2467084c319d94496587853f18f11196632846518c542764838c3ca0b3353c2484f53a24a5112667d683199d35662458d59092120ce419849097f713dc84e4ba3a0b24a947a94b9d977e2ba45de8bab2c562d4a53ecb9d14fa13045d14a8da09a4a947a2495d951a6064546895d17f544d648e84aca26746c43bd512fa54a54f24c9d1092cc6264a891c00f23d5444e10381e6889b1e6422649bb884226ea516c0151459096e3d0825a80fb108403e49af8a8a26ba4d3c5c92ba11aa61d489a6884f1aa421342898f120a221bdc22306f543a624090e8927b01ec49e50e38436438a842c431210934de1af8d369487156c52149ab8c8a1e922e0c5c1135525460768950907f1a4441f4d038f16340a883c21f229d28963cb8a24934b1e544d249a98f1a26a24cfc36b133d126e242849aa1f3130c9304f338dba3cca879c431277110ee10d843a91b71e1c46d50f180625e92497c3572ecd151e497854692530f1c49450eb875256f2874c6833115438e0af973aa1a71e2c92250c38b62580a82dc5c12fbd415e1d292929e6b1bfc79a5019874e4ad248dc07b1235401e1808eb69a2f116c68b4e8fa2ea416c74784752121400e80384732005401e803845d201d37ce27e8df289ff417427f8ec89287250c80c4e4f9306393a23bd05b209a11dc82c483f816220fa5d0cba120213b7e76f848aa01b0c743b0832091bf086c46f4d61831e4ce250ec3472c1218fa27cc4f91ac2415a4a1c94308e211dc7fc4927ac12249a4a1d00f1fe211f48064419883244d480a44799cba430c23c8e56927f27a4298492f9286287449f8559125d406680c8ff708e64032802cff51ffe396c80a900b10b2401220ccff51cb640548028643006e1a6c96693fa80271e64009871a882b10647f884151ff9434603d88f8a18b37542408de0a18739747fb4fcd85ba0e5a758ceb11d763c8c17c8fcca1831d644ab85e2a17f1e143834e4f8d5a393a703c92d1d1135e67038d7908ce3602703c48108d2381a85ec6e92fc142be4e48a02a15b0b249bb5085a51255549dc507d9c1e05d476c46fb8df60f8283bc92d0c3541c602293d09d6b09c475a826ea0df1ac432c5067815e114a832cd5f05d541565199160a08b19a431750418192033c013503b88c237ba81cd5cb18c532566438b0d1876322462a8c95182540ae2c385e0a03f05a449c4c779876097c60945418eea150463b8b0c8a9b1534586855518a93fb63c6960713513f7e3978e889fa71cb41f04c778a82152463b4fc1962616fc5824a1f8436287a7dec14b029a009a7dcc22701a6047a7d8c5ff0ad515063ba85410ab62c227d6cbb91f4f15445744fa385aa0d227cfcdb504f2367a7cdc8a9108e223ca668d9a9f173bcc6ea466f808219ba20cc41f08323fb26dcc27f04f236e27c1c6ff0ad13db6a5c8f6c9f031edc32995e108193df6acf87b726c117ee31586330e0217ea7bdc73b13b53de60e685809ee725146d74f6d8f6e4dc42034f658f321b34389844c9327264cacf4f638b5e31f248fc11b0b02247c6d64b91a2c200545c84f61845e047a7afd2e90ad93d7649b8a009e9b)))) (q (q (ReplayFast.packedGroup 6 0x21b603792e32575004e971806f0c6a124c57682c52fea387416297f51c1a1afc4c182ed1bea190c239886d002619ec319869b114a22ac42587ff27d236948a690db274a35f40078d9127de140c6408e051c365f9470a486d858a5fd47068df508e6190c35f89832ea24f5c160886d115222ac42387ff27d236948a686491afa18bcc02865307cd21b688d911f1b925fac702463590da18d416286771aa2402c7069649274a3d1413f8baf16620f9a6a8c6771df637fc598d14f280d21b631a82c515d22c0c598900b1c1a09f47c8975707cd18d6bfa82ad1c1910665dc92f31775068e62e951f2486434a037c06f0c924e948a692e3086a3a3c32981a30ce2106431a964910da2a2e116918490db260c16384650f3a439c22386f10e3518d60378649086a194c0d186710832268c971914d1d1e4e943ce8d50883301bc32484350ca6068c33890db0016601cbc241a380de10d432983ed25c6453474786350c924e942088aed058a1b3c366866d08320fe46a8964910da2ef45dc8bb515161e340d1486d89261afc747898310da47441b082c118ce3b046eec447091521b66ee90151fea01cc321886c9aa32c1424584472bca27a41f444198cda1b3436782c500de10d432990db001a002c32493a5229a1044971840f1f5a10645dc8ae914fe2ecc260964888330b1435f8e8f1e2e35448e88ddd202a3fd403990e908323ea498591f49e2f2c345888a63160e2bfc2608357201517be78b92a51fe9145e3ce82bf2fa6475a063cb0d251e2c3a037c0c700de10d49498e84818f4b8c46c8ae9018e2ed40af8bb9044601bc3368bbb0cd6104457682ed086a145c08085ef1762132c413ce0d1e8a4244b4c8f908bdf2ee45dd878f0822260c57682ed08b65ce45468b532a7e268c0848437088e11148148bb7177e24ec975927a8a2f0fb45dd8bb514fe135cbc286e30a2d01be06392e300de17bc41390169387319c1b08b04904f10d41f687b7057e209c5de8bb915d22ed453f8a8b1776057c37484d70a2d209e976934b06c22c3458784d714c517be03792f5086901be063898325c62bb446c8bb9176a01bc97188d9177a2eec5748bb502be2ee43c682230dd22bb421a83ed0ca612bc28b950b2a7e135c26582d907fa29fc5d8822d26fe03444a8802680df2364574815f177a1e3411185ef05da0b1436786cd14fe068c1f6806f098213345d98bb1269e12b42538445174e038c5db972f078e58c45a9406f91b2402c7068f4521223e441ac806f0c8a270c12941a3858a29fc574815f177a12bcaba950b10fa0b04b97857b174e2d4c5d683c701ca3c92063d14f25c6031c94e82c12f724a7415a82b7253e2bb414a841113060bb4b94843508023a142928527221e598c41392ff0642068c0a6800d008a353c7498e8f20722e8a97fc3cb079a238e8d28216818f10449718aed05da2364aaa8bbd17722ba45d5878d2a16031c4718a1b202a3c5c465969911325c8c97f8bbaa73712b407d9284a71f4c7c7fd52e3a5c61c3a9c4c9bb1b354e068e88b1106ae2bfa533cf6f23a2299c58848d991b25aa29bfcdc708694df60ef80dca6f708b408f53578d7603f415e532fa6ae1b649974cc586aa33129bcc2c125094d6e319831b07a60bac10292bca6b348dcaea8dcea617260c31986f71abe0a6a14ac2af28024c2c00a857b05292cae2bd939a9653029c52e4a6786c20d5c5958a6709822ca29abc31d1aba0c629aac045262e052c0668026a68f041c6cd4909858209c2297c52d121214ba413c273196d068e41381a3045226b29a2c015002e5bbc4bd5333802a06ac5194d3d801634f2997c31d201a0bac007801d0266160406b532b9a8e0d12994c6f12f093be6b0c91d69b774d3c1634da79df2369c13c8dba9df309fc13e8ef8a64f3974163532585260b1a98fc5011d6d4c660f19464a62f57aca32812d0256160498a5303808a4c0c0495313826e0baa987c1ab12f535760ef80451aba0544089811b0bed4c2e15791d6a33b01cc110919ca60f03440255305814e121a299d5330a654c0e08d81131de14c064d19640a5ff0b1453f841120161334b428ff4a5f70b0457d52f585821eda7d6c2c12f612f76387901695db3eb48c790171f5a1c3a1fac11307e90d4e5ee8af906a62bb25eec35f17b94ad6052926b856658fa7d6d26b17524ad47d69016a5e72d4cbb68bb29f5b49ac7d652ed9e8a09fc706526ba52649ac97190169b732bf40398a8e91b336e446c526ba51a49ac57e5189a31236a2971c79d25c5416e353905aa5c71c6c379897ca5bf378c96ed6c11e394b6e48e8108a5b3058c1ba52d794664a1296ad285002e5772968c5a32e554b1e92b8152a5775fd470f52b5a51a4a4e3ce97d2992f325c949834f06b62c92956c2c515554a8e88b9392a53f4424742852d0a5e1974a99529daf6209bc3db827102d25d4a59acb3500e62b0294bc4d10d4e4ab28c7d18f30ce2c441ae8afca5272bbc1a88bd6a52349d4946d28d06b60d3c57f528d95d20d445d548d991b23692940c0f12b8949d657e8ba924d70d5460c4c97992e2c5c1aa8bc8a4d30b1472e8676a4c32bf45d480791839496e3d0949285d304dc17452578f3a524a72ec22d0f3a0f4a596d86706ba2cb223cc4791cba3fc2927c4cf09962ad2925c91d094d491671683989253086c4944df39be6) (q (ReplayFast.packedGroup 6 0x1c4481e84df0b460b04947848b17e2248c36c8eff075a5cbc1dd8aed0a6e3dbc18e83d9188204f43428355186e2a446178b67181a08841e1911119825e72342caff16022c2c3428b088d0f004c8d3879f0462184c16288a90d0e53f459e8bb08d0f22a4009879f0462184c8d383bb2e5e0e842e689652aaa2ef45df8b53176e430c5da424d8cf6004c3cf82310c261734aaa8fef08b6469cb9782ed05820b144c186bf165650bc9aa898d23ee33949e99053049a1a1a4b2c8a929fe137a454c0130f3e1b3426f88a914a6555416c8db31dfe2592529c0130f3e5cbc1188613234e0eec45485e90d9a2bb426f898325da259432493a514a6270a454c0130f3e1b34118861315da137c2e693812aaa15bc7f786630cd222a477fd3a5138522a6009879f0582260c760867b15da55542b784110462184c2e68fef05b2116cb9782ed0d7e36a47b78eff0c861a6c89788a902a2211c014919693875acc13e91f692cb3e6c4e144df8026469c1d6879f2e5e0eec57685370462184c36682c11306137c33086670ac61c444fe903d12823e7c4b2848b17e23b0494ecbab177e2eb45db868517693e7e009879f0462184c57684df0ac61b344fe88810582469c38889832e5e0eec3308667207a0eb435f896509162fc476092f31f3d2596162898300261e7cb978aed09be1b341188613234e0eec33086670e2240f42b189fd11024b8a26fc013234e1e7c1188613058a137c4b294fd147339645d849658026137c3cf86cd15da5cbc1608983253a555416c856f1b66104433186691d8218cc16286bf25d628e44b2529d8f3e469c1dd972f1739137e009879f0d9a08c43098aed234e0bb42ff82c50d7e4a74a7e93012aaa0b642b78db308224bcc72c84dea6031e7cb9782310c26469c1dd82c529fa39649804a538222161c529862ea603319c6198b6d160a58ac63452ed930618ac31186332ea240f430a8e8aa53b004c3cf972f15da1b3494e955505b215bc6d9841125da4bce9d28980a5db116c17680130bfe1afc26f80130f3e0b64aaa8db3058a4bae4c192e3a85e4d544c0529d80261b343cf91a70462184c2e683ad2e5e0b0435f8f9f21b64e94007929c9f3f116c1768da91ede5a447c58f9f09161fdcbf580371b821a0c04d900327114a7e8f08980934305744d041dd83ba17aa6c8c3911b214a4e5ba8a7309822dba814cb6b074e310a2fec799130611344f845e78f120a82037c4131c01004e0098aed0cda4b8c94f929100262bb49479739253e1b344c18711089a1e641f086670cc225042fe90292526179c46a8c3300de0d5458252e3aaaa15aa94fc013058a19b4bfa8de2a53b280c4c052938cce260c33087990e220f844a085fd1ded4a3eb9c86cd0f321c444c1844d229a3e7a6fbc4811bed470e5868b1115ba470c58551c7a38e2ee2438c871288935266a48eb690b7216ca4c51d1975e2ee42698a7ea18b43146b950a38d5e0fca23bc0ab08ad096e23b847108e6428a009c25b0ae6004a88ad11507d5471e2608bb2a23f0c549144dcf901a601258ad521238e2c641ae8b4094cf3a244ab970493e7318c62e84c1152d259680e8fab1ff6378c8748e6084b72bb433486cf0d9a2594533914d04ae27cc2b6955504b60eec6e78491162929b610e8a6c94c3089410f8a60965b230438249f394ce436c007800d274a19a412b914d12ca2bb421686630d9e1b34596856d2aaa096c1e9820713e6447c8e88d171be94746331866913064d6c317511f93064d643174b2da31608241e94a6792ca2bb436786cd0ada5554533835307720eec1d6911f0bd63e7c58ac8d51be90d4e1a98b2d1629447e36786cd07720eec1d68f9f1b9e12427cfd317265d299e4b28aed0ada555421686cf058a0f4c104918b14ce53fa7cdcda91ede11cc77fcef31f3d35364e18bb092cb2bb42b6955512ca436c007914d274a19a412b86cf0d9a0b0412d8eff07420eec6a68dcf8cd2260c7cd85eb1b9e1bea77fcaed0ada4e943348257085a198c4c183d3040e27cc317935b13062bb49d38d5f0a3626024b2d1d1082240a435f89650e7a0ef477f911e92cb0e8416292df177a2ee453f8965177d490e2d18ec4a3a31b3ca4991d09dff36a47c58f6f08e63bfa8e8d02925be447e5de8bb91fda2d4a814c53715d937b617593af3021137e7c58da91ede1fdc32192a5268e137a49fcded0c5e21ac49f50038c8a4f541294fef93d2139a7d6c31927960c821a9c353162914ce99685329f37198c3348983124a25042f24f5b9856153c2ab8b1e9e8f400c7fc8fef1fe13c964c18d5f0eee393c36c83989dff36a47c586170c863e6a6e0ceff1eb609ec6e0426d9d0a09b40b58f470c7d3c5e00b93329c0b2eec5df8699176137fe54b8bb100e62c12620cb13177e0d546204df598ce2ec41abc35718650ece632919d18b90d961b283b304a13646347873a9aa358ac5f44c818ef64152598c22f2d912bb68c3801285cf04dc17348d9879a370c1f048a5880201a2436c6531b5d1af613c8db48c6b0f844f086bc8a2f1aec3ad80fd2e2101be5dc8b53177e28545d64013a5c601bc31a80130cee145c8058e0d2fea4c0432986730c923d1413f8bb915d22eec1119571112e22d44c386a7057e2e9a28bc06f002619dc971863510da4c0432986730c92229428b88d8914b2ebc5dc84d11775) (ReplayFast.packedGroup 6 0x156c69d4215840a08524a3c4d5128d242e17a890a9fdb153c7f6526b8842591a2dbcc8918fa16dc5ba51aba4d6401a6d8c6bb25d636c215cc2b90c4a3d3a6a3cc012a020bba47bc2db1a8e0d2447b91aaa5d70ff49274a7da9de29eeac797a7153d18f61b0863c94f329f453d84d714fa29e453d51bb81364e8c8dd828ca5c70ea45df523185660b1a904cc2d16ca170c61351b7a4d60f82741c8a9215506e60dc8e829c3304bc70c50b7a16e3fea789cf13254a3fc270cd5011c320b8a841c0bb176114ae29582169e3f420c78f500787220f827a8d20926ad11962328f51099a132c5504febacc6139c276959f056a2722530c22314c10aee15d95c49ea32a7c2678c848b5b306c6118c1f184a16b460c4f2795fa309c9588c189e1b30fc58892b1190d3b5e1fc875a8df318b437c96189a833c74b428ffa980335046008f2705fa3a826a0cfeb200e3c72600c2ff05f63af25fdcbfb1c4528165028fea95f304dc1714af3a0663b5c7aa45cb8b96300429f8af88b9714f457945b58b9616d265ec56724610fee1fd86b7094d29065208e66994f32f47a88ca69a0b439c3db8d40923b24748724cc7a36e14b21eacf0d198d06e60dc83d4857350840cf8d0484df0ae4137529d801e553a567c4c70962132456748e38a3a146c471528f8db614b2927c0f7095932f69278ab709a632f2927c4d509a22ad26d8c02701ee36c287ac20921e9483e3ca9254a3933c5c8b04f6dab3e3db285ad0212046105c6f550b1820e4e7a67fd03f22823e1a678c5f501ce5f5444645b599e216d467f4eaf80c203fa1cdce2d073506e60dc81bb1c5d39c682e8f991c3e14547aa4b859ce20c0417a8eae94eb2e0c53a84d7170924f6114893c85ef0bdc816426184460982663d0b521622b0626784cb15812d166638b449ebb05347ae51bf89ce0fa28d9c03100763612897c4eb17d60c7a667d0dd1a790dde1bb8ccf09965a7a6a0c4a9094e03ecb5c4d059e9e5084316859e959b146427542f79fc20bdc76e4ac9959235045664125824a08e2681c20f0412079a5ccc75702aa18fc097834a97170ccc19a8bd32136085a5a7c2f71d312d165cc83a517152b568979020945f28bc5a284c3169d2b368e48acd096a2b52663c3a90746331a4b3cd030f121e3c68240f781ee259a85acf0d216a3342899cb4b289a44527cbc13713f129e625f8a7897871a9c3528bc29ea32aac26b8ca489e75a542798f9704f63d42897d8991ccd4456b2e902ca1bb075c0e582169c77567c71d9108a197567c71d9360a13f1e2c52446c38f161b0c714504b863e29141f443dd87ae0f7482550618a7a155c58d4e198dba33e25e9c21707260ba25e7c63f069516b62d6876c8c532f545e98bcd179618a45e74d51a266458264ecf57193a3cda5f5c9e91e9d2c965eb8beb16b2354457743e387c6418255dcb2500e62aea5fdce191bf50f8e1f18bfb20b941b68848b509f3f5074b318f9ea0c3429483084f3213d3e7e1cc83970db655627cdc19f0b353dee3978a0a9ecf3cdc799cdfb04f63e1a77fc7b704e236b432c865d041a083c8d285349c77598ca0e91189b1709c46d68f330ef504e609c969c993b13dc7a84b8199662e041d38c9c9aaf139cb0d8fee99ef0b94b0d8a0a99cb00dc71d4b9ba0663f9417a8f5494f729f453d84c3173533069a78e8526ad291652293ae988333047b34b4b988240b24efcb4b237e277c26b8b1e9983493cc0b4c41acce3d2a617c16b0dfe238c9b041db83b6073c5198a5a97eb1a3486540db83a6036a52dc1db039e281a34dd1150d35120e8d98df9090635da3bfc0ad14b50e4634783910efe27e25f7cc3318be31143b68c6096572fd45f74b019c662bfe6ab8e7494a7483c00a8017261d28e654f80bb16e9286667b94b70c5d281675e82f31f9d26363f6875292cb02a450c48d9898a132454f48a9801e53e2416c9ef26291fde09789f08d0f05d476e4685881a36bc00a81aa89bf4e04a7f436388ea422c27d8eda849b146c50240d78826362a009c0130f3e0b1411891a70d9a184c576824d2452035c336856313fa2204134d7f52d65035e009879f0462184c8d3824d24521b3406b82690bb617440f283631fde260459e8b1484d3035c009824d0f3e08c430991a7058a09a4a7e918f14710d8eaaa8353147109a6009824d0f3e08c430991a72452035c366959b0b9a2e74aaa8fef231e260206bc01315da09343cf82310c26469c91486cd01ae0ef413b85d104d204447f785610a365d447bd40d780262bb4126879f0462184c8d392290d9a09a408880d70ade13ac6d988810cc64cd438089da81af004c366879f0462184c8d38aed049a48a4134811102b236a4b488f6f05820b1435f95550ac2147428d83532ea2276c46c874f25fe3e2c2c3873b1b8211cc2f48a0306e24e0c00780d70fee471486e911a84d3270c4c0424d80262bb43cf82310c261b348d382c113060bb41dd972f075a137c34387030cc2199c33685630e2227f481e88810d0a22a4191904306ea3b041b1830b061a549c5f8882d0916200412691f71cf209a483648a98cc2260c33386cd15da27f44a0853725391a16009879f15da1a1c36682310c26469c2b189fd1102137c3429043061a270a342c0130f3e08c43098aed0d0e158c36689fd1102198416289830cce2504b9791a70776))) (q (ReplayFast.packedGroup 6 0x27d41f445ef934657f2297c6b30082047408a85f70a5e0ee40a8452f858a010408a90db0d6604641df82bf257e14bc1b68677010a1044bdc893506ce0f441a6918700f604742fb82ed027a116c03584910916168c9f18ed519e614b43bb87530e1e17ba4b3cc7718923dfa2f7c2c5151a54fc06381830fb620241428c7712ce45aa297d18705da116c1628e5d0cee24d4208849109164f8c29785ef16a22a34a9f80c706c231cc64384bf19154afe16284330cee07cc72e4f2faa46389c22c485d806e217495f45ef96a217ba67dc2c51c4e113c04280268d67047408a81190d6628a40f1849092430f24c3146b3823a045408c807b0eae17dc51488ef039612421dfc115269e12b4a6492890d660efc797892099db33846764921a69e4a2408a84ad0efa021c493811d010a24843b9843326da0b1467d97b31b7a576401385f7063a2d441a990169e5f045408e8085010e24843bc877d079201ec86d8f2f004e17dc4e4831f0dc225e41b743bf822a12b49a7811d058a19dc4eb96d5281a01041df836d079207cc8c3836b273f0b9c51f8a2195fa30746058c29120e309a1dfd40d008200a408c8115095a0b14b1186412daa275cb788677269e4a241df83232aaa288264bc3a11cb92886b3f84ef0e06596c9a7845b02025fac5108981208e2c048fb82ff04f24e7c7554a2189de0ed694f904723ee094c13c83b4877f50340208115095a0b14b6a89d7023a0efc190831d075a28821dfc115095a0b14a06804102325b544eb96f1023a0b9c248965b2fca50641df8c9713015066248965b2fca49d44c0540d823204542568491058a5b544eb96f10cee218c9a794c92cb604740478059118e5f9466793f1281a55a48069419251a4a7aa0ccba915fa30641aa929ea81b0b140f983e8877f0efc5d0540988ea5a129f8c6f3199549362a4924c829f0114069814ea7c3264475b5177a2ee42429b7c09115d933462e8936e8da7581cac2469f8e821a7a132c6d32ee209943f84cc9855e0a548864abd99a22af42618cc8a7bb315c54a84d718a94f6602b80fea7ab0ce413853d1ada239d29e7cd3d08153e1610e80bb037909865d58bbd15d209845dc446988d23e12494c2c515d22ef45d68bab177e2d4c5d38bbb17661e2c3758725031e05744944f6d8f6e3db29e6c48502114ea63c693cca063034c98b4ebb8d1e0a62746ccef239e27ea732c22703da052c0a6909a9c63103c9d48c4e836f06dc7188e8c836f3aec73281b720614f363c78c8aa7971da4a974f7b8f2207d47bd8d0aa7074e0c5b551fda796131c8fe53cb995e1344658538389a22dda399caf905ce0674399938307394ee60528ad694af295c0134e0d9f223d14b4d8e0ca753315c2658c54a667034c00d44c588024cca00dc2270035103e26293a88817102c2b0840ea7635accb4d91f6a75b195cb4b44c5898a131c64253ab858a28ac1fc8b50a753318c2688c64a74f01940b652098666482410b4161983a2bf4611854902c14d1e2e38b76a66718c4b2c40c7858a031a6c8c51d1aa52e0636c8d9107c12d165a28b808e03262c52e87508daf2fc4c0045258a4a196c36b8700a1a347c4b0d8a02a137078c86890dc9e172d445cd8f0b0b464cca720c7950ea510364a2840c9c7b426c56a8e3d05ea390284dce3d11d211ba6bcc78f180911be6bc846e970b481c7144b37970a2cda67ac0af268e426a14eccf5208d02b6056909b0d1e0a729ced0631c4a105c8395389930247dc13c9046a48349046605287a50e443a9bfd37f0b7a16ec5bd5383a8da13c431982e6a307562c1904dfd9bfa460a9c0c23f00ce009a9bfcc890b922dd29add41d25da17929accf6f08314d56b269622a69702bc22a53478b2e115a1c7c137071e27e2999d1ff16ca30a46059429184d359615b8d64a41302b41c7940d05d147fe6108c27097e30a2765c4171d95472e6d582f51ba545c69c983e686ff0dfc5d45029a052316a859c62b0c661c045f8509f98ce317c6328c11213e30ca833c58d20cd3cae3298dc6937f49fc15e93572ca105866108c23183205846054593815e164c4df4a6fa2e23cac537490b8d06242a785c759241242925c2d1ff216528aeb758a2b239632122dbd3630b6d2d3e5c28f0b169e3c82383c895112e231445a97250e0d4cbe5df85c3177129b610d8a6c9abf357c3fb530fa45e48aa971d2e316a5450e8a183352f114c2e3678bf0a6031b5c4ed503b95222a8c375903a98ef31dc5dc503ba076298a530ca6128814bfe2398d80a0772a7c7628aa298932dd464483a7189137be81d8df888df37e46f7846f1aed4be664494631549256e996895aa51f2e6c8648af2967f2cfc8104bd1ab96171464440db81ba011406d4bcd95022f342608bd0974b2c146318c69186612246334b9f915257aa5c9ca7315222a94551962b14c50dfe5d68bbf17560dfc5de486b8016005c97546fb90d64a3c37d45b58426578a2d9c6b12d71082e2da820b17262e942d98b9ea06b271421a4df38f1e26ba17dd01b206a0bec7ab4cf584fe5aca2e0c5371be50dde67a83768b6b17042da4ac1898e2b02096c12d2f0d4bce1dc983c81f703ec97c426f80be09ba4b3c5ff12cd4bb61d893f085771a2c15d4ce9848633a26c7c2271b1d342611f8d089e9b089c7a6446d88b611b25c8c23f1721247e11f891e9a77) (q (ReplayFast.packedGroup 6 0xd3c5da815d17560d9c9c8910887bf104491d413586da0552008c13500220afc09e834d058a2ba45dd8ba7175e1a9c1ef8bb90ab6088c1a7970102ba2ef41b58baa87bf461c09a819a869f13441ef4135869e00441e48041008a0afc116834d058a2ba45d383c7023e461421a80e3026a14dc38c836f175605340ae8419173a2d4c093843b176d0d3e00883d100820114006800b027a08b41a683ed069e4db45dc82c51776047c8c280e311a22eca1a7c2c517760afc5d386a715d208b408f918501c60d3c1ff8945176a10149b992372fce39dc5d8440597762ee4a9f8df2869f2ecc5dd83ed08162ee4a9f878f26621802024cebb07c1004615f834f07a20044006800b00925fac14c963f0d1e0f843198623058a4b6cc0397b880930d3c024842d0809038691b848b01c20f82202c04903370b140f94049869e0104022822d1e56010415f834f0f6e0f44024819b0de61bfc1b782ed058a040433b841126da37f43878e711c19066e0208045057e0d3c3db83d107920124008800f027a08b41a682c5082a10441fc83ff26da49f4add85310336113c1b5866b03e2054c86881ed09ca28642d197e514561012227c7b71c760dba0cdc2c507a20f24022800d06ce0db40a697b90e1e066c7478e93174910560208045069e002c1169185281d0d3e02080452b760d3a202cdfd020210145cd8e3d18c615445824405984e2bf42a88f26869f0104022822d230a0f2415f8049058a0d3c33b81f313ae0db41b5971d230e15049478114869f0f441e48041008a0afc006800b027a08b41a682c5250a047c93e84350a6e1c6449a97b90c9e0a6409a836f219205341cb834f1d1615b41f0937310665f9c73b909e869f14dc2b0819b069e600473b81a2869f0b142488e930b4614d43718967069e3b145878add2eda2c1a1a7c2c518e6322c25f8f0c83371d4c91b90c0826b010415f800d058a10d438c97b90532002c94283c906ce432c38c804507a2003409e89b926e6054c2d185d12be2114c73b8b0518ce3184b028c5e822b0b1451040b3858a045408e813529e210c487984050cee275cbfb8d0f011e010405983c906da0dac15f939e816704d421890f3058a19dc37995230232105405988d51cee5fbca6f8d6e8167113c20a813503363a1421894f121e610140478041058a343c33b86f32fee275c329811d057e1e7438d95271a96431c5f0900d01662cdc8fe835b069e2c9a227c415026a10c4a7890f3080a023c02082c50cee5fdc329844f263e405c6a58980889f38c47f84415826a10c487982c50cee453c1628135086219dc32995270232122ca6f849129e243cc202808f023a27f48638dd7257d066e09a82bf210904d60cd852f06d614bc0cd86f5026a5e120cdc01f0336047409a852f2df2113c4da852f026a453ca67841505da14bc09a83c90a5a5c740b2895b25ee28fa296c52f089e007c0cd811d026a5be44da444fa99e1054176923d0336113c09a801f023a045408c81010a5a0f245798b9b0bee28a44ad8af92c5a272a296d0151ee2402c72d8ff51ffe401432180370826601442088490f4e1f0ca2293bf092614b220ac5ef0792007c0cd811d026a14bcb7c844f022a18d41628a2b2016105478945ef8a5e17bc31bc36d1cb918d64d184ac8bdf066c00f8c1e8a5f04d408c852f1d1e461c387452f889e04d400f806b058a461c6338c65160a318c3c58a1b044630cc473932d18bd068e1628c6718ca2c146318a2b034514b63508fa8889f007c0cd8d4d003e066c09a811d2df2113c4da834d229d113e1a681351346590408e96f9057e066c09a801f058a533c6328b05176230445158c6306b6241c54643bf97e218d20cdc119167904d608c819b167a04d20cdc433058a4afc00f81f3023239640cd43b5a67646da0cdc2c513ae5bc433b82bf18ca2c146278c11120e318c9b997f7253e078c3374135a57e0b14219801f0cee533c6fe87110e0607cc4eb96f1057e4a245828bb122ae0d541ad8c33307255548ee830d005213ac1da40b39742307a00fc01f058a10cc33b9523077e046491b89fd057e4d5200fc119091631dc359819b077e047467d801f016604d4b7c8f050bc904d61df8c7719f602cc09a82c5010a5ee422c801d023a0454c12821702da066c22792a7023a0b148f1836706660afc8ac8f0a889f31dc359819b133102ce1df8c7719f6021400f8087286614bc162852d089e24d4bdc8459003a02cc1f4444f8a5a0efc63b801f19f61acc0cd811d022a0b14b7c866b0c6e007422780af12f21bc410b8cf30cd617944fa874f12661b8419985ee8c6f04741df8c7719f6021400f80870a5e045401389c907d114b61df8c7719f61acc0cd811d0a5a5be476a401f8c6e007c22c4ed58cd61bcc16285e50e9e0f242f74cfb858a3cba09ac07b0a5a5c74bcd8135023a5be43598c770336021c335866519f618bc2f287291a1514b61df8c77058a24d4bdc8459003a13b42964cc78d060a3a296cc77265a1acc0cd8cc70a5a1dc43bb85e50ea60f24b61835317b931de35985d30b9a066c29781191a9e0fa2359c119092107a67fb92a51e31066e08c8491022a14bc08c81e9077e04741628c77042e066c76a971d0d6531de2978119058a444c1e683c918ee05944c4893529620fa263bc52f18ed3b56bdc80b698ef045408e81e90d67) (ReplayFast.packedGroup 6 0x166445c90d28b332b7404286a309422dbc252853116ee08c407384b50ef221fc434849d086e10e45b985cf0c2216642b084e126ca2dc2298c2c515ba0214252877d0aae15e42e58b6d01ba17bc2e78b7b0c022dc42b08615040e14c42c2907e8c031e14162863514e517be56e808509422dbc1628a730b962db425b84a50aae1ac45b18b732dbe10e4964907510ca158443e8b4316e1172e56e80850af217345b985d915ba021425286b116c60f1c2508b6f0bea1a8c5bd87850e4608c430a8b710dd2138ca29457995ba4dcc04244a5894a2de2250c11d0941129656e97cd010b2dd404285cb16f102165ba855d010a2ddc35785ef16dd021611186a32e022dac0428a7309ae1294300408584461a8c16285cb16ee2de45a9855d06c215e43598b6f01e60fe49368e7d07fe2db4b3f8b730b4a0212359c78f0be712fc92990d28af32dc425096c51d3d12865b885f30d461abc35d8b7716c60f1c2508b750f1e1acc1ff84d716da29cc0798add0b962de45a986e906c25cd476284af119623041f6887f113e59fc9b2857916e51ace5bb86b30dd2150c56e951f112a2d4c46283611c511ace5bc85cb15b912863b98add0d5e2ddc5b886a32f9a2de43c586e90a9619bc539925501e62d4c1b097350d8612bc46583ed10fe12a49b284a109c62db45b986990b9e2dea337c78b0c6b50e45a9411d87f20472300cadd16de1aec5b186af16ee1e2c8cf951e894b08943009165094a2b72314c8b716c518063e488972a3e2b722e5c5cb0aa2088c2ff834f07fe2db43008b770c5212fc5398b6f01e618d4b658b7b26fe561404288952cb649b443e83ed16e24a545b38369085a268a31ac5510bfe18045bb862914e612fc5b7878f07fe2db41a7877916ca18d49688b5306b603cc2a882230c0a021444a926d0fb22dc40af837a8c6b2d4c5b2835b2b2203cc2ff8b7b26fe50f4042926d16e1180616286af2525172e2a885ff0c6a2ddc16286af0c0229cc5b78b7b0f12172a31ac6a30f1e088c2a8925c8c531e3c351934c8c032dd42a88223058a1abc539929316de039c5a98073021e1f2444b86030b46525a2f7c2c514e61e342e5d2a1094b01cc5a944a1803e2de42228b7309422b7408e8b7109c64d9443d9373110a168c2ec85cb16f504763b9877d0ac2552200fc01f010f5f345b5401fa6e62b7425084a50d762d8c3578b77090a17645bd8787003e29cc26a80e5044201d49c3401f803e3d82042c44516e61aecbf58449086e2b7411180f30d5e2ddc3c7894d0aa21814448888326922da42f78087010a047452b45ef888a2dcc21b86af16ee1e3c56e82230aa21814448888326922da407984a10ef21dcc3be937b01a212142f78a2316f517be2228b73089210dc4a687230b9615f45b884e119950d3e5b5938309a60d3a288cb7507fe2db42f7844516e614b45bb878f09ae29ccb20914915ba0fb45b882230a8a181427185108bdf2dd40848a730bbb135c5bb852d96ea0b1453984d307fe14b456e45cb886e11145b9852f8e464b9a296c2c525262dac5ba852f058a4a4c3578b7514e608945b58b6d0a6e2d4c039842d094e10dc2228b730a5a2dc42b28b790f1a0d842d288e522d6225444895910fb2220cc0f934916ce15ec5b4452d858a2dd45398b530a5a19b45b5452f8d5e2d4c2978b71113a5ca4b718b7916c6235c5b3452f96a60b14539866d0a5b2de43c69438889f19b45bc442f94e616fc3c483ff044a0fc444b88b50d321b121ffc4cb099a0f7e5bb834f858a29ca0aac78d0f12323a09ac0b300220f2403d834f045a04d40648a46826b00441e4807b069e23e41e882bf045a0b1440c813502aa0d9c77f84c50ced04d60088135069f0afc0a58131025e3df41b78719089d049e1a7812707920f7c08990b902a50f7e202834f824e4dcc1a7831106260db41b38011045a05442fb80f3085d0d3e188807b06260db41768127069e004411682c50202052c1ef90410192071c06988c713c628cc31885cb1a6252744138bbb2d5e2ee21efc91b175d049e008813d069a168c1ef831106da01ec093814b03c223e484d815b07fe13965de8bb908a62ba2217c2c52a7e09821ffc22d0ba210bc08f4127802259c41ef831107fe0afc1848367069e004409e822d069a51940a898090bee0e5c07180f3230e14dc0938aef17822f8c5ac8bd717be086c1e385f52ac9049e1ff83df062208b400881510bee461c29b80f3057e0db41b385a30ac224a45d68bab176a049c3b68bb688c7118c3c7958c88c7300c3c58c0488a71574111922503010ffe1ef836d06ce168c008813d045a0d3416281510bee03cc1ff8af71812300c5b0961517b50ffe4cb83ff0f1635e21ffcbab15d205741ff8b5f16ba12fc95843ffa44e2ee21efc3c900f60f7c2279187002208b49e1815502a624dc09590c707fd113e008840ba72244241b7980302a90ffe09e834d058a0ffa1efc011045a0b149c8815328e605543ab81e10bee0afc079871906de3df42b687a32be217442ee84531c0a18a486f8e95210e44542318bb0869f00441168411069e0f7c0aa85f7057e03cc38c840a87bf0db41ef441583c24c5a205d39106de51cc2b78f6d26c11016008822d13fd0e564fd8395015a1a2ca6d43ff95d210145da434fa30e1044008813d069a0b145748bbb0a9a2ee4268878f135e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dac5398073010a2dd42a8822316ee1e3cb918429233e284c1f68b63269e2dba1a7c087064e08045bc8a7300e61e5c0428b750aa2007c4a6834f16ee1e3cb9188970f924b940ff92a906aa2d9c49989e4869f021c1938201089d0c9e53980850bba2dd2100c361010e29cc039808516ea1e342a892fd25a607fc0fc820102dd021e0428b750aa20b145bb878f064e2dac1a7890d112a23141ef8b790ae6021cab38b7116ce4cb45a983ed14850f7e1938b6b010a2dd41a7822d058a2ddc3c785510e922d4c5b2959100f20d6c9694327810a0f7c5ba82c516ee1e3c2a8822d064e2de43a48b5316ca56441ad82bf2a0e26bc0ae8b7116ce15941bc43df858a2ddc5ba801f07fe12fc5b68b6f0a2203cc2d287b516e50c9e00f808716e245245b7808516ea0b145bb878f0aa2088c2f94087810a2dd41628b770f1e154411195ed16ca0afcb61836716c62d4c5248b66810b2d4c0428b71064e2de43d18231010e29cc11086e90a7e01cc1b092830faa1f7443c88cb26ca34fc2718b7b16e6173c3094087864e2de40438b63010a2dc400f82c516ee1a9c3c58b5306c212bc85e83ed11962324b20887f116a2dbc9b286c909c612d45b9889b16d90c9e1ef8a730166109c2018087010a2d4c193983909d6378c1ad8b65234e0c34b59432796a62d8c5b391d706aa0c9a213c3df14e6583c2528b6a88070f7c91a8a7287bf0f7c080879b010a2dc429f801f129a1c6430d84030cda199c330809112825fd45b98fef09c63852201c08722610f7e08080873136021c5b180e5044204043cd808516e214fc0af801f16d601d42138b6f07be4cf43ed87c9021e13245b6931d16e6138c0488fef1bb50f7e0438b63010a2dc45b5842716de04043cd801f129a0f7c26484d516da2ddc98e86670cc22d4c9b7835513fa1c445b387ed087a08c47608a5317e2129a1efc08716c602145b88b6b084e2dbc03a80e504421e6c29f815f021e1f1c3ec885502fe10ac00f83e509f62db498e8fef2119021e1ef82c116ee021c5bc80850cde2dc2043c2c116ee1e8c118808516e2057c00f8b53010e2dbc07e82bf14e608840398901234e461c29b856716d613542018b6d269e1ed4977886d14a60e244df440387ca10ac42b88550fbe22cc0bf86c52b221a641dd8b7a810f2d4c1608b77010e0f7e15f8a72810f02145b8822100e6039c261810f0f8a218492c808686f30dacbd84085810a2de42b1918681b315841fc973121ea12b2042c08519ae2daa042c08507be2dbc2af8411003e08c48c393730b4603645bb84d5098e29cc5b6964101e612ac95385cd0806549c10b843716f62dcc0c492790c02221a06cd3730b461e8c1ef8b6f0abe0b1416087cb14e6132403a822116da17642e68b7b16e61e14391844101b21bac5b3837916ca15ec6a897c088830d845a940d98f0a1c2488188cb118605743ee88ad16ce34dc3a3978f16c902162088085088229cc03a8221093e2ddc1608b6301ca043c3e387d901b22d9c69b8b6516a602441b383611bb1127e20887030d7e19da220c2c516ee1a9c074c2bf16c502160428a73058a2ddcb8788b3118a03a2042c075044202145b3890301b22ddc3ed82c10f920f668668b62810b1e8c118822100ea007c042825d2aaa567cbe086d916ca2e2c071810f0f8e1f6469b408580ea02140728b6305822ddc5a9970f06c222ec1424085844201d44a3810f16ee1f1416088130c51007e35184a116d6007c5bc808507b22ddc16286af0d6229cc5b78b6315ba01d411091650f8e1f143ec887d10260364abb88b716ce2dc412e9555069a59dcbe0959087b3021400f8b790d4612845b5970f1166231456e80e98abe17ba042c01f16f212845b587730d46253c4a583d9069e0f7c5ba8b6f0d5e1aec5bb8b6309aa131c3c583c714e62db4117936d24aa4a9c2b785cd0a6e168c5bd8b730e46512446d86e70dd61b9434a869716ce1fc40b587af218e062404288cb118220f44099279258211040749264810b007c5bc84a1069e2dd43b98b6b07be2dbc3578b7709aa29cc9b685370bde2b7200fc4a116d61dcc042834f16ea2b741ef8b6f0d5e1adc5bb84d5098e29cc5b6822f26da5fdc92a80f3254e3f4c00f853716e2168c5bd8b730952057c27183ed1b5e144c0c4887b110a48e21efc4bd09760f7a042c08516ea2b7429885630e3215e4059849f16de5b748a69317174240445b2831d09d61a1cb59449f95ba02145ba85310ac62dc429b849f16ee12845b586a3094a057c926885310aa1d7c2ccc8b30d9115e656e808516ea14c42b18b7102be14dc2508b6b14e601d4110857916de0fbe073916507de1f122bcc49f0d760b1a298c085230e2dd2252c07916a5127e0428b7509422dac35182c50d5e1ac45398b6f16c6039c56e8075044245943e28861311a127c5b883ed0ac65c7410396f8810b17fc0428adc89431dcc3518add010a12845b785f5094a14c45bb878b0aae16645bd85cb14e64db42b0857916e2168c0fe8b730b9a2db425a86990d8e22cc300c8c50bdf285c5a941fd8dd21c8c271936510f621f444288a103fa48e22e5cadd010a12845b784a50a622ddc8ce8b528b332b7404285cb14e616645b685d90af1172e2528add010a1dcc9b696cb0ac226942bc959116e22dcc2d196048b332b7404284a116de14c45bb84b5094a) (ReplayFast.packedGroup 6 0x517ca2291410a1a448c02b80591fb6124c2858fe3079e164c10b470d8dce02cc24d86b71e1e1a5cb424709816610c4b83469780823f8420884130d2d126e7f0847108ba11d47f38fdb09363952373ceb30dce374c0598fd50a0243f47f246e79faa023c7b480510d6e3c3c13d8eb31fc2108437384731fd11b9e3238505028a4f4a361c0b30d3f10c404843f5879228fa10ac47d0d3d05ee211817a81831084c02408f81820abc7d0829f0d6e3c3c7f48645011e374c05990fd28d63f847ea8fe51caa107c6e794ca811f03040478fe90d3a0ad43738e55042a0fd433b8fd508220afc14680a3079220bc36143f58582030210ac215058a19b4bfa42158182023c7f482af1f420a7c10a86891c4e3f6c208888b1022211c83d8fd4842b030415a808f0d3a0adc7f486e71caa0a3438c8fe50c361c5c38986b71e1e00bc1578fa10d060a7c10a866b1faa108c1fa8fdb1116203483d43f599ea165c22d848518a643ec3068fe70b523152146c3cf042d085604787191fca030415b861b0e2e1c4c11f86551fd21b9c72a82af1f421a0c34e829f128224fc10a881111160a347ed809523221214306897c811f023c6e98fe90d6e3c3c7e4827f005e191412787fd042b211c35b8f0f005e3f847ea8421232d023e1fa8fc901820abc7d0829f0d6e3c3c3848dd300b63f547f4821529963f44047881108225c32384cfe90dcf1b9c06043f5a8d6395210ac6b71e1e00fc0208e551d660bfc8c941db87ea3a0a060c6b70caa09c4942801500c6017c0608e5503b60d9c18e831920e240c441741db818239547f4928500be018c005865504e21c240ed86771faa104410a46c38d6e3c3c51f86c32549085635b8f0f058e16048c782151fc23f2423986e187921b820edc0c11caa4a1402f8063002e005400587b7047e1adc16281bb285e20bc11481db23ca4c2451f92d71fce1d640cf89b68e130dacbd740c1a512374c38480c11fa23fa2384cfe90f6e3f649448dd30d6e3c3c17691210ffa211c3228fe11faa106cc0240c18d6e3c3c7f486450e124a143db80c1009a3f647e4827f1fc2041c20d913c8e133fa4373c29f055e3e84b678fe081830f24060441d8f82449a060c65527aa030435b8f0f1fd2191405a823f005e3f3c3738fa1018a0b1c3fc89db2fea44847f0841d124a041c1d28aa48dcf4a1402f865504e24f5434e86b71e1e0dac1e783d125ae02b436687810cee3f5420889cb222e1b8651f92a483771b3492740c18d6e3c3c7f4802f02021a7435b8f0f0c8a02d437389d901821ef442686e1250a0f2402f822d037628fc10b81cb08811b8614f82af0dc11b9e04e809b0dce3f6a35bc6b702b11b961f580c510891ade7ea86490dca453472a94cf1ba63fa435b8fc90c861c24a338eb28e1305d403e8fe08dcf28d47d046e5a99e374c8a68e551fd2014c0288fd91ed21edc14f8fe12d9e0a547d046e3816643f2370d4cb1f4106ee72a8fcf1fa23f9c3a081bb094a007c7d082291d191b1e028926a8d8711cc7f046b782b23f541898eb3061e3f3c8a68e55036a3fa4a678dd30a023f9435b84170d663f6235bc6431fa2223c42487c326ce3f82359c6490ca610b4a0946a38c8611cc210869a8d2f5c1c7ec468781660242062c09b101e1efc45391c5018a0e9c3d2466f807e5464885811713cd18d651990ec8c53306460e8c2d184e2a3c4d08afc8c2b00ec01b8e328c232d3475b4609aaaa1edcb3c4601a30221722fcd0dd0eb117ce3538e7c8bdf01ec78245dd93c219c22e7d57f237d172eb59904704f647da2bcc0910025157e03a8a868a6328dc163452d80f22bf2289cd91042d14468f887290ea112be03d901f19dd12969d192cd0f49128657e8223094230a42528e9f09ae132c25f8a8f183e308407986e90aba088c3c688e7095e1c3403583ed11965254b3f8899003e24ec61244a58e06463a250cafd0f1a0b1454794391751127e9e88e6e889f0eb40d54441802217e219fc33f1f2d10f62d08f1e885f2e2c173411d8c4a1884a3a40d9823a0362201c20d04520f2420181e7084f04644cd440380b2084c1068229140204d44e343d98322491a1bcc1e11de10d3e2c390ae81d30b140484087887243e200fcadd16a60d3c5bb808516ea021c5bd87890446007c074837914e610bc26b807316da0f645b780fd21ca1ed421b8b7326c61c8cbe781fb12bd0f660428b75010e2dec3c4855125410de615f80e9869e2ddc5b186a716a602145ba822301d229cc26b8073130e1f341ec40e9869e2ddc0438b7b010a2dd41118b630d4e25245b6840316f22d4c0748b6b003e109c73e89870a6e15144578b7110260de48a48b672db62dba213c0e916d60d3c5bb8087010a2dd400f84bf16de144407987b526c5100e0438b7b16a602145ba822307bf15741b086d281d30d3c5bb808516ea0f7c48380e887bf02145ba834f16ee134420883df16a50d3e0428b75010e2dec3c4852d069e2de43368b6b121a225c3e482c514e601d411182c107b10d3e042852d058a29cc5a9808516ea021c5bd87890aba088c30488970f9201cc1b093232b710c9e44b81ff24bd021e0438b52840305741a8837a810f021c1938a73010a2dd42a8801f129a01cc1008b79069e2dac1ef83ff16ce0574a4683550faa55f4411875f065e097c1608b6287ff1e5c49689e487bf)) (q (ReplayFast.packedGroup 6 0x56487780991d4e08d46ca807d1dd201fc76484231dda190c719848107d621243dd817b1d6e0564183808f05da436c00680971d561f0c42083d70006186430e9417000e449c76e400381323a9c11a8d9500fa3ba403f8ec908463bb43218e3309020fac42487bb02f63adc0ac8307011e0bb486d800d0c92025c7558845114e1f0c420881b108e014411b83d70d3643ec10a87871dd604741328ee302e64fec00180c31da60e9c34897eb0b0a0b4c22c86d1269e194c8fa4173820e01cc1b68b11230e1c1c8cc8b0c823b108c321850502e6461c1b684e4813308d403e811d15d9025e7768ec900fa3ba411a8d950846190c7198615132101fe76480310d3d01f603e8ed31dda3b2476e84730d42190c11a8d95111e21243e193b51c6645341fa8ea080fb3bb47648edd08e61a840dd807d085a194c14594872d0a3a8203eceed1d923b7423986430d423b3c11a8d95111e21243e187bb10821e9c02980310a6e347c68e84131d424534719810700fa4654893936700fe3aac04b8099043628d4753827d2c2e4502209c2351b2a3bb476484730d420fd6b42837184f609fc753811d1d6d0a2e11a8d9503760a2c33986491d410a2e0dd827f03e63ada0ddc1bb1d563bb434182351b2a3b2401886bf0d463b720ddcec903763bb411a8d951dba0a2c750914d199238cc75381070d8d0a2e11a8d951d9200c477686a1232e21243ff8643049e06ee7648edd1dda08d46ca81bb1d6e09fc750914d1c6611ec13e8ea70d7e190c350841319923aaa0ddcedd1dda08d46ca82c50d7e0474753827b1d424534719802b020e06ec75590db02b223ec764800d05da0c1c32189bb0d461a848cb808f000e186430e94d8837708d46ca811d1d4e09ec750914d1c663bb40158edd0d7e1a0c3518ec8823b06ec160811c83773bb414583c91d7a19541388331250a005c00a800b0f6e3b3c9ea823f046a365435f89db03763b7420d83711c6645347508a3f005e191412987fd108e1b521b8c2351b2a106c23d8107226e13747758ed30b161b9422c411d823a0dc41a682af056e3aac48d808f06e64f8208eceed023a0a2e24d8ea1046a3654017865504e20cc41a68ec906d619dc37088490ffe4f8448993e8823b08d46ca829f055e0adc4948eab0d06210c719914d1d4200bc57a828b109a1fd412982ed125e04741fa492f8caa08fc33886731c5a186a421c23510863652494c2b7123624a41578eab1c6608d46ca88431dd924a68a68ea107920c7cbf18c1a92370cc4a0894d7002e27e438b86cf1b0d210e8de8edc8dcb4c2c34446e188223b7436ad1971d911a86210869f846a365230fc9fd0c362bb230ac61509021b92287c119012111762398edc88271a0c30a869a846b08d4a678ea0846b3b2476e80b3046a116c23a845d1c66246c769423581661a7c11a84931d92191c01e8edd1d9e4d3c209928907d63d4c75342359d92191c01e8edd29e23b3c20982351da6117424a83eb10821e9c425945f25823a9c4218eaa846b3b2476e89291dba3b24a788ecf0826191c01e80b307d6210442488450f4e1f0c453892f21fa3ba43708ea7288a143477182351dda3b243238edd1c661264755911b09861f3224ccd590d4108d676e8ec929e23b3c20992a5016624bc87e8ee9007a191c1f588410f4e3bb43708ea72282143ca2284990a1a193442288a707ae00fc11a8eab29c612142e04235846a347c68e86831356446c30f87870e3e22841e486d505925f8a370cec9048a273c370492f9dda3b2476e94f11d9e104c01e864707d62104426892f1d4e4a2402d9401053e3aaca65946b1c6524be8f78eb6925311cc776491b807e3362178c2f1011d241e083952a92071bdc6ad48e78372007a472cc63152e134c62748db95b212f42698cb491a3084c1a38d92881349fc9ab8409137d23263d082c11aa123068bd8aec9177004c16348b3a16e406a457d1a70ad922760f087589117361cbdc932a8a63524c92d87730a6121ee059922e90d326cc7b18c8890cb256c27542cb85962eb2259c9f310ca2a7c2598a9890cb12dc2668c6e90af02a415d8ebb0c35129e25382bb0951214ea98848a907b0acc327482f841a34b2295c52b07c1209e1e48aec90331e5c408c22d07a5203e2f28561133106c60d895628fe32e545ad8b9716fa2e243c5892e8fdb3d74784442f8db210ba3efc2f525491f3601a93be8f97026c0198123036a08e49e2433f842e0e7419f83e08f8f0b145dd438b9856309c2508c2287071bd4be3838b070624423e0c143028a2d523dac5512436022a16dc2db0df11ebe32489c08f4b34e44b247818eee1dc43bd93d4866b1dc419a8ad28edb3e7413d8f58887310e487c90e121a51d7e3ce836b2fa51c3625e91648ab3134c2ac46e780f6381a365c15f043616c41ec81430d9515663c6855900ee48cc9b546b788d6296c06e469787760dba2c9c30704a914560da801e893719548b0800b0c924364a558d8688e319dc906801282af0d9c8f3408f893604047ea86b71e1e023c7b48fe10b26374c34b8e550842191c028827b0dce1454a7682ed08b611c40ab8fe68d2f11d40838ed08937023c7b485931ba61adc787827b0dce3f847ea842109365a122c9cfd50dce01040598fe1011e3da435b8f0f09361a5ca6688410f4e1c3413c86e30e123f247f28fd92406) (q (ReplayFast.packedGroup 6 0x3a422d8c30f206e408432183dd00a20c1c18985b1229a399c240888f10921f0cc0a86b3204640b48ca88591f5e10ec81245b1861e40841ee94cf216a108c35990328b53150cb7a43dda99e0c3c6f585a9299e37ec1ee94cf06260c3c02880bf0b62372c1b996b31f3e31122d8c805299e16c46fd85031c4516c62d48051100a533c1898dfb229a360cb5981b71c1212040da8643013a5eac42e87bd0f86212c45593ef0b6212ec70945a9a99e389224dc2071b210f762398e12847b0d9c61941b78b0a500a05fc307011d02be9808934813f0dcc04f8cc680db1f4c3e18149001201b405f405180a2192432980af06da19d2057c051015e0c3c689866d0d6619241898367230e452c24883e90f42353c29281251a061b342d440af80a2194c324836d0ce10146324914b00a206dc189830f100a02bc1b6823d07ba213c2488313061e201411e81ad0916353c74487290935213e0db836d0ac2124424593d709372754bf243dd847a06b41ee85691a2641621eec4910f3e17343668fef047b2c040da902e80a302bc02892e9003d01460db823d06260c1c187864900a202bc1b685731a26198c2b6849109160f7409285e487bb112c24d862e836f0c4c1878805299e0144057836d058a0d3421a8367024a0f9c8c381b7170e2e3c5708b8d1206286a0dbc125058a213c59c81b707ba168c55d8ac50dd6298459a484f99862bbc5eb8be917ca06dc375924287bb379c0da8d7c866f22041f440af86da19243388651299e122c12c800d015e0afc116918507a248dc1df41258452079a057c3d1058e27849a7923680a30144057848a80a3083c32494cf00a218b43198edf095a1abcbbb86710e3210d2028c649041e08f489a848b1dbe1a2432484910b1a52d491b861b0c5619d4208830f1d1250cc2d194cf24fa083c102845b100a0c1c189834d06ce1e844858259215e213c00780291dee06b4b59833723ee014481d810723020f747dd93a301361ef442e812480fb01f4b63908e927313fc2e08503214924be08c8d06925302cc044491b88220242485c36705823ad2481d31b14ed20561e791850109035e06b84211d952016189800281af035c6c643f787ee17ce28593c68877500cbc491cc866f2c0450184ed0d9e1c5c49a40eba4820b1a042c08507a20b140f980eb26da025c19b40eb93a619da042c80502c20d3415f82c51606315c6288c0f01d6021462a8efb0be60db41b58c1d186245540ae88150fb20dea042c2bf181e0f1c1628c5716060d348c39373254e226c2ed80850a6e316c629821b0f0e0644391843b21d60574ada48f793a648ea402c161057e0b1458188f7048a20141b3815891ef31441628c57189e12d419bc2bf058a19dc0f9836d304223dc08a41b1866e36b20b0c161229a06c2427c48b230e20cc2b090b28beb3494886811f24fa0c1c07698088b33066c8c341b997fa45b20b0c34d058a2ecc5dd8ae912061a940dc918702c22ef43c581f30ac22ed4374815f0b321f644628a1f1a7e02149288bbe83732ba45dc8223058a2eec35285511cf906c609383c9069a0afc1628ba717662eec57480eb0d4a240c0d88bb90f1e088c2fa80b30036007c0dc85a312ee52cc4488813247e213c8af45f595d2088c352855b1cf906c61e48903176617d415f8ba701d60f1c093834d058a461c0d881f282c30db40b041b18a6e2ba4059856100362ed400f814302be086c75c81b11c5d240e1628bbb17661a942fa8ae9045a54fc25a84bb230e4dcc5d88baf0b464bbc44d85612f9a2efc5db8bb5177a1e1c0fe477587ce1dd247dc079050923e6bb48c8c91ef0f2447b416186d60f2415f97cd2fee058447bd11516960f2403d812f002223e42024829aa3e2254462855d0f1a20a437597cb19bd20166288c57181e30c41aa80eb04be20148aa45f396720b1462a8b0318ae303c11185f2917309dc0938a1090874274606483d85ce28fa364c6a7043e39f2101c0c9038e06ce31f858082670b14171964319ee04cc86341af86aa097c14241218dfe1e0a027c09b0c8626ec1eb8683036606bc01590fb0c3a223c87887871082040c42694cb0d4e1b2445c82030242013c11c482f8c8a242a3ddca2b058a12ca383d7a125e11b9616293528dc3083c41746dd8d1620f22d8c6432a2d0f662d883d88a0b0064282449b8c76126a1c8c76f072108562dd8214866b1df419a405f80be5f5a0d0c1a11f991b5610f8a6c8da302cc7dc46c781662542351d03d0bd51a864198e9284db08fc136469f847e363a34dc24311ed1a4696a91d68047008c5cc424d849a36ca339c2ed22651876321869a86c712041b146158f26299a2d4c2052349162e11389388a0b002c975439b80f60e6a272c35916911376b4a8e1e89731b745e9449b8c5a240a1c8c7790721117603d898c889f01ec9224413841e47ea1fac7230b5215f21b8c4cf096e3352169ce352d0a395a145c62f0896393a132c55120ad08de0fd91c0846b32946518a4f09824ab210ac2230aa20cb20ddc965053105ee2b9936e82e701cc99192fc823b007c8418a7e8133411c1bc8c9c812f557c25c407f8772113a03ed6c71c2d001e1b3831c8007000c750807d1dd23b2411a8d9508460dc4b428ec908ba3bb2001d14d01323a9c11a8d9500fa3ba403f8ec908463bb43218e3309020fac42487bb02f6) (ReplayFast.packedGroup 6 0x2886b9482c69437015c02c8cce9433224444b88310f924e141c047c19aa60fa2189c7c106251a4613886911d81284e1b38f348d5b260c356906493672a8c54889b3153d1bee31986fa8d57260c09d95e70d56236a49bc02f2d25106e829903f083637ea46dc24d1b66280c2cf851b0b290bfe17f80028ed724dc503423591b608d21ccc72f07620e6415983e082df135c112878d00e615741b08e7d25fa4b4c3b581ff03f205ba507c517058d25ae3c8896a8ef71dec8b049fba1163b6c27d905093e714dc836465d867a197413a89e7802e27e24ecc1130b1527564c186ac8c73177c88e44a38c72128a028c63900a1013e31c804e83fb18e40fe49d38c7228ea4dfc6392ac5228631c88a08fd718e43f547b18c721ec23f7c6390fdd228e31c88a2913f18e444f49bb99d2287237cc6f927ba134c26a8c8493731cbcae34939946609d244ec1df11391706928857289ff170427f893910723b924d9c78d14c61574111815d06b226cc44a96f513722a944dd9227003d26ee3cb83bd22b6169454e49b98dd64ff24d9c6eb06b205743c6855d0fb22094462935f065e5f2c53f49af95d22ee4ad08baa855b0ab41628efa935710bc51f49a1805e09ec127499b8776468a4cbc51b07c1264651c8c628ceb278433a45138b12144a4c6c9e917d647c428d858707c1261e2b1879b131125f601b864327d912e63bb84b9068d259e2658e7c92b303cc2c5977e86af1b8c8c3430786ae33145a040698166089c03495bb057e0d34576895924fa258c1a987110f3a047c07682c5230a475c18380e10c5602da183c34d02b236a436b830722ad258e1dc81259cca04924acc069044e0b141a682bf023e4614add927d01da4b5c1ba83492f721dc405b85a108aa39dc58a43079c7209fc237406984c6089c1a68113019e0324576830712b218fcaaa8927178a34041ba8771004e184c034842d0ae125664ac834d1cba137a4acc307069a032406780d30226098c16291e50c7e436c1dc98631b524a344aad509185121ae1a68353079a5cba183c0c9019e034c0898263044e0c1ca8991e50c7e0afc6d64307869a032406780d30226089c86d8d09033a255419082c5069a204472e82bf0ee224d417483068fa71f4c32c886a92a33754b428d9a929f544479b494d833a0ebc0f5494b8ef25fbc8724947946623220f1c1e3234d251665b9286927f01d41108895112e1f643e4818503fe1fea49dc42d0f9e10cc0094931ae1e24763b48e28921725eca074903a1b60c8247fc0b3260d09ae13588a491eb089c7de8963063604dc01348d38f0e498a455c3a31ac101f6455807d12610be678e800305f2023a455c07d1d8521660a0800287672c1463383b3152d02264cd820f041a00fc0448d01285d215e0e38fbd03a625ea427d0ed002520ee164813d06350c569118315005a0f4a41cc503000520368f08805ac3627a23fdc221255d1f4e3db96b92c810efe38a83be8e2f1ddc4ac437786ee0b1447a45fd8dd6090487f8e288483086cab74049825e0c2419a85fd0e2e090402490070c361fdc3e98333141d09062fe82b304811f4e38b83090c361fdc3978309025e0cd469787f722862e022fec309025e0cd41e785fd0fa51fc671f8d8304f639323e9c3d10fa517f6199920912ca487415882bb0d9e5ee2202c6cd0bf90906184824110ae0dac1e7840515f23d9416347d3a19234bc36689348fa35c0426893ca8e83135425d8ac68d0706b4280c153000606b40a18ae31631128e11088fe8757309c2de85a5003e433c6124373a402247218fc4a309150a3e280800280030dcc17a86450e821a0c1d58839107621343fd828f0002094a18dc31f005a0c6a253d34f2fd6129a3e7c6af269e4e6a3e5d1d7066228fa024d401055e00543c080488f7f315c3dec07917751be69ee955315411b861578dc307960f343708c808a774e2c29d88d3027a20c4856831c894b00d432284a48d6702ccadd45f586be4d720dcc1b92d5516c6016825485770aec02443dd8cfa0aaa189cadb028e2baa187c2c5002619b404843078caa3be211dc23f0d5a1ac437c906e836f1edc8bf414980b6048e059920281ef03dc25440bf879e283205ec02d22b1027e597807700f229a2036c02d02b101461e286eb29b900b640285b1013e453474a80bd07ba02fc359906320e60f5c029802d1f864ffc3e5402d813e014405e906307ae1acc83994cf273a20142d8914d1d2a06d41ee802d017e048c11d830f060e0bb421d90871cee0274664806d21323e74428945e813f027c1ee8051229a2cf46ff409f858a02f429b85b107ba02fc02894cf100a0c3c1838313048a192438c86711b0e19dc3288411229a49f4add8b3d00364dc41e883cf057e1fc42fa8217036a394436b8e751cfe41ec406809e817b02f482e880507ba06dc05e85b1017e0144187830702ee00b4176914d024639d40da81490f9e1f4442687bf27423ed421d90491cee4eca0dbd063017b0c4cc0683dd017a108c2109092817b201428087d30626201402880bf07ba16c40168123047624e41f48143109e210442487bd0f863efc8a681b71d2202f484047d38626201402880bf07ba16c4016893907d21f4c84081b71f7e1ef4420884fa32e424a3dec84d27421ef23e9c805017e048c17683dd0b6200b483d88490fa605240da87bda29a)))) (q (q (ReplayFast.packedGroup 6 0xdf6a618d3d0b3900ae51193e71b3e00ac71b435199c238dc0198e96868b02cc8c243238646406a17ec2c50cde209a12dc25b22ed0b2e32485dc84cb1bd449341b7900a13b20b1cabd0e82338c25e8aca824f1ac435795a4822f005400581170232546446340718e7a1e24038855b0552007c13281270e8a088c176816306d61b4c551416388225fd43c4874514fe156c2ff901702c6555412e81670df22434986889482cf1e8416082770c11058e2088fb0824f17fc20882c5024e025c71880b32929049e208852d058a08a4176890d112a201c093879d0dea243c15f82770c1206dc1ba834502b6084c0b181672a2a3d344ba91d2836f0b142ad85ff0822097493f8ffd11f62bdca868e05036e5252093c90d112a201c2ad84110a5a405c2ff85712aaa097447d812684cb156c03882a9003e1e242ff841105fa099448688950fb22314165870b187e523409342cb882214b4162822905da1e7472e82bf04ee04cc7e38843291a0b2a132c07105fa0b14268826518790bf603887890e8a2a44132c15d287501c61a8835b17560d341af835b05fa1d1c2ad85ff05da1cf42088bbd14fe39741628af707420e0c5dd86991c0a13440a28265003e054ca9c837d24163aa40388ccc84cb0d6c1af8bbd0f3a034c45c826517591d1e15f8a7e85fb0d6c3c4855b00ea134caa682a106fa224444b80b5003e20c43e487fb03f607fc69d813d05e60bf4508937517591d162ad84d3127e5532360c6f92e5229f22a0c22b0bb607aa296c8f7010904ce09980f115f111063c295af0e8d066e34c8787088244fc3608765033511063b487672ae642fa0cdd19b0e89053e2968c1c810b0b140428676824f0b145dc8baf15d22ef45dd82230fa1021604280f3057e0f2411682c506d60db42cc8115024e275c41e41278336166404280f3057e0dac57a836d102a143c11682c50bee11040a78127026a38c42a096a4902b1a1c40a4af7858a2ee45d78ae9174e2eec111929695eb1edc32c84ac95e330041908ca694a7479c0ab836b1855286e223924a8db7286c49444078ca614642169395080e005c8f086250db64f5cbbb89fc945f194c57840198016006400b9637148d273630f97b88e6b09fc6f547318176007a2b4c5731672405a259d2510ad10d06aed8a6886470bc47ab42d585fa000a168c47522c5075625990a308c904ae39a873112f1018e8f58a2e800f018c9bc869d05a228e409581d500c6195413a816b0676001c3af918707150b46371806305aa19248768d8702d60d0494282b70e2a1a7409580030426081c32a823f05a2404a16ac65515e204ac0ea80630d3a08fc19189cd269e0adc13a861f06760c7457e8c29175230845298a8f05aa56ec5fa8f47183d294e03984c31bb1273603192848647195409580630d3a09d449a816b02c64a7a095c1d500c61a7432a827502920c8c0b5833b274a2bb4529812b1b0e24d433b86411e9e104457b84151a6104ae03192850caa09d40b581490d3a2bb49d28a531bfa1c54578833b064604ac0ea8207047e4d3c58b8af5139a2c547a74b17808a105401389430c26029c2438b171592080c98b4b17aa863c4a529c063250a0adc32a827502d60d040a4869d15da2bc49d2833b064607541098207047e1b3c6fe8b170cce19b416889cd082a294a4e6cdfd15ea3964b3089cc962f15b46aa856f0c26104420a8af795ea2bda58ac65500c609d419d834102d60c8c94282b703aa1a741098207047e189449a89d70e2a10441688af79cb2273257aca2327ce3c424e6c9cd1e223c547838ecd07d5273612992a50fea3f144e68ff295e310b4a9341d58caa018c13a833b05da1a740ea815905f1075617681d50d3a488c78e41d58caa018c13a833b02c605ac94282ed0d3a091415b82ef05f248a480d8ffb116613f46d990170d9e0bb491181d511660bc464e41d59e9e36cc38a8934839307240ea821692270e84489831b18552bbe176836e8abf00f48d9403b807600e4a87409f965e027c2af8af080df01bcb2f4aeb9816309c547954118512b8e8d889e08ceb27f433a4ae1aeaa5d6a56ec96523552b6e064863f23c90e1e1f0838713e126ae17689ab18012b6670484951c012b1e5d98bbb096a2ec22dccb2b0b7217146034ac58602000a09dc30d2a0101f618d807d0276598c36f84eb24de4cb417543fb87f661043384abb873a5b62543c02d21b129de78b827494e71dbca614a6d9f2a09e47a548f3a23623cca6549a18c8a26824a6c229129929a60a9800294cf115423746d38a9e1b4a514c4d12ae10cbe12f88b70ed20cba482c6531209288e01b8031007a35c220dc41b05fe378a20dcd9b297e3612156ca2314522b8204bc097055901be20d842100dd107602285f727010016083864529a244f43fe80050839295e1a686cf2e5e295a530cf9104f23d1252dc56d15d9295e8c786cf0d9a19845278983089a199cb9c834d05821a4452b96192521295e3668983089a1b3c50592d90809294e309856a949f0b1433680910d9a1ddc30f4a4d82be560a0d9c1cf019e03240d94a4987f203f435d8c2e87df057c110807507dd290e49689fc87df12f41f74a3b87765e3251cd4cf15d928ae275955503e128a60a18147162d288e0a1814516fd1026274917d1fde005c0b196b906950e26873840901620ed48e683891499) (q (ReplayFast.packedGroup 6 0x22444498897102621843f088ad0f920b7c5d483a92416062c11b8bb10d52051c8d687670e420a94acb81fb031a02e408782ab174e014c9398bb280a71274a59976f00a61eaa155c8b70f5a0aaa11bc789046e4d0a16fcbb903f2102c2f58ae9003e2efc95c88930fc2087c4b785a3028644445d683ad0af61ce40d482df2f122e745d582dd06da057424b806b2fea2bb42b295c3089625e20fcc40b003e2ee410f85a3058a08b45748bbb12ee224c3f081f9177e13d45d4814322222eb41d6857b0c6e2e7227acbb9058a2eec3c78ae9003e168c1d482a7028213d405a81890d66431c20c41f99772168c1628bbb12ee224c3f0878f15d2174c5d8851d175222ac2a38bad03f20ec48af834d10311476b618367069a26ba205c01f0b462edc2f2840b14fe14745744547a67205041d088ed016a137228ecbb9058a2eec3c781910286154490288930fc2539c66d80b50742137640c822d068a0582215d0e71765102e2d18bb9003e2edc0c885e508162eec26b919908560e8444b87c909ba2ee45dd9199003e2244441889510fa04045748483176a19dc510841889e3135c24b81ff12bd13760808ae909ba2ebcbfa87fb03fe125a26ec96f1e09120e1ec87650a9110ae3c7837d09e9102e2f2801f176e06445dc837d0816134c5d7866d177a48441d08d128817007c2f2837d176e06445dc821f0b46102c57485510c06224444988830fc24c44a4584e10742120c9f581f51772168c57485510c06225442a879302021e0c1f0872917722ba42a8896f0bba2ebcbfa857301221374215448387421b9a205c72725da2eb21f1cfa70c050df60a18ae8866b231445042f793061daa15cc2f70b262d2a136c7970e0107562418a4c81ef0c24097833504d900bebcb80491c31000602280012e721472000c001008a00bca6081df00f607840e381d303aa04c41be80c9019a029c4f782b90a4e03dc5648427086a2ce4849437d808a07549c88131000200bc0ef807b038e074c42b88ef067b10d433b41d58002011401794c103be01ec0f081c703a607540a58427067a0f8c2cd837d014e1ddc3bc8857249e10d42a38ac321250f8e000867703aa0cf40e981c7084e0d9c0008045005e53040ef807b03c210d444e885712f6028406680a70fda49b437b433d83a6071c213802f03be01ec064852d10ae10d20eac1d3008a27fc1f18113005e53041b789f303be074c02289ff229a1d5c000947300f607840ea92cf067a2f3a1f1c36f03a6071c0ef804513fe1d5ca39807b03c24cdc5e782b525ad07565cd89b721490006017804503aa102c0ea82c5229a0114a39802f2982077c03d81e1038e074c0d682c12e7213c44e38001086a215c4f7852707c5000659c97f51c3a369470d8dd11b9200046f341d5808a075428ed391005e07841f144af96a22e6c1c541d5858a071c0e989c7008a51cc017851d2982071c0e981d516a219b4436877483ab0bb416294c103be01ec0f084af10ae029c05281d505722072257c2c5095d147616281c703a6271c01794c103be01ec06688572e722d44257c435257500be38c802f03c234c206dc7190ae500be0ef807b008a00bc31880a70a42036c3ad81e10a3a3e6c06684af162a227416086f795922caa06dc04503c2077c01784af00f618c428e80a71f3603341098b15113a0b1cbb987bb165500be58a8045005e4e4406d97390ae5036e0e3858103be01ec0e98217008a00bc09880f903c20b1c1e886630d9a19a446d402f808a071c2c080db03a627bc10b8b1521be077c03d81e116324fc429a85730eee4b3c37b837d164e052c49588ef05da104422d807b058e1afc2ee867b193a2fec0178869254a400c82f4b2b90d2425a593cb19301e14d258ccb15162f1c642168572962b07849b94abd89ba37ea526cd7f1bee38822a1c54326ba481c2d441d983b22af457646398c724d02452c64900da11c232ec0d501f10e663cb83988a9314fc52643ef8a920fba15dc7710cb902a605482ba8e2f1dbc38b461182d222920d8c20d03610dc62648370869f1dbc1a742d585aa1842257c207095d0e3e107838e95ef2fc467a4119823245ea40ac00d10290ede1db8fde86a333b41a84af58cda1a1a49bc03d126d28e60368a38921f19246c346dd8d9a1b7224dc2130935141600b8504824f0b1409347ed8fda27fa21ec22908790a2e4c1828a872b08141ca426d8486357a032c06504d9222ebd9888a83fb16bc0fe44c58016131234fc0c90d3d0d3e3bc834e8d9714fc36543ff921e0ffa257c213095d0e3e102838e95c310448b84ad388b62f42565c2ed1a8d238e4718d54957b04646e647b3823219ba1c3c7b31b610cf615a82c685f32b4c19e838685e7000c04782f305f128de296809094474c4c18d4975a76e49fc00949318e622a8a47dc2b305361cac1f048f7912a224c3ec87e1030207e40de48e795c25d645e448d381660fe421a4283a3260a0a39ac7351b391406280801e918f5c8c44a8897118a22d449848b98776616a0bbc1770005210e6dd8ac8907b2d2c60f41ef83de239a40ac01d014a28da402c64521311d1e34c88d28e8b4c7c80b4741afca122a369c68b0d1e186a1a3c7771b2e0d1c18687f68c131e8c11892290c25177633190448b3b4e3c80b4571b01a418a178c2f120210e0e1c1803d006a39b21c1cce51e59) (ReplayFast.packedGroup 6 0x1e5c1dd978b0116006c63c8241050e321463f9095144a312a143c01b18f2022c3748b0f048232142a282230b46174cb7a8c7f112a21f42a4408b803631e45878241190a15140af8c8b0f3a0a1c00f82d7191a022c62583b1307e168c2e98c7f03221d749028895112221f4441848281170b5c6468c8b050e007c3ce801b18f22c3c1208c850a8a057c0c78373011630a41dd83170eba31fc2e9978a8117322c143801f003631e45878241190a1514111815f0282022c3ec849d0301022e6458287003e090464287e301150dce6458287003e2c3c1208c8506e61ed46144389844618148b488aa86e7322c143801f031e0f0c16b8c8d0f3a006c63c8b0f048232142a2822302be26743a483bb1542081418b8605220a225444880e710fa220c6389277090631fa18bc5a30b561d543968c7e85af322c143801f003631e45878241190a151488388930fc20b5c0c783a7062d0b5e00d8c79161e151488388950fb21e740af8c4b05ae30a41b683ad0af6204461e8aa117760d54039935e85af006c63c8b0f0a8a12741544287ae7230a45878241190a0b5c646849d050d0b5e16b973918521e7400d8c79091e177cc31897312320dac63f8c4b106a30f216bd73918520e8492b82d7297a323216bc34d04823214143c01b18f22c3c0af943a8483090462b82872f9a322a143cb0f003631e43d1937324e2168c2e6801f18fe050cb024241ae12566c646801f050e090463f4287961e006c63c889b263a2a841f78c7084832c3c00d8c790e461ef4365417386e644d200dcb0f0036090416b86c1058d006e1208aa10036322c16b8c850446547c44b87c917760d840b9426b86c22eea120c01b19160b5c6428223048209ac2969863191a0f7c5dd426b80360b5c1208983016609ac15f8389050e03cc4ac87d30c210e2661e8c8b190a20a45dd428784d630f400d8c8b05ae321412087bb0da2034c1c4848930c63232135c0b30036322c16b8c850482260c0b583992a3e2244409886108060bc46388287182a03c4135858a880702cc15f8c15050e5dfc6384287a53648fc96283ed04ba0a1c9b097c12b3e432c1d791188733090416b816b05e21eec06986d1041e0afc37f822707124b5c1a44389826a0f2468142f181665254be283f91462560200dc24105ae006c64282f118ae5ce42968c2930c601c464642f185ae321400d8c570ab6088c1208aa10df22eecb9c8c2900e20bc4646893f12e6180c2d28c7e80370b5c12089830aca2eec51c973918520bc400d83890862341c90c92172f36256c16380590806136c36089848713006c12082d70aca5ce46148a3915da0f2416386c12e7244540178b4a803709042b29739185208a451c80b315da0dac09a83c9057e28fc00d81130e650b5e66b938d230d0b26b978c2884830d0412082c9191a007c1c491a707420eb4625818f073230f416b88370fce0c5a1ccc24104620e6464585632df10e661648c8d2c56007a1c4c2c9191a007c1b3836d187a58ac64542418482321216bc2d7221d090600f82c9191a170c10d82150aa2050c44a88930fb221cc3f0911118960904614967500e208044d38c8b18ae30f427085652211090600f81430af630f4120835517750b2600f821b081630a427a82c90f220db445c899d0e36321455085370aca1be4bfa85bd092e0c9c30142c98712321464584f5003e086c0a185570b1e30f4272851d0faa1f5c41187e12af20b24acd8c6517764d1c12f8c15057e0e6455085471895163e1c48c85081628ec6144547803e063ca73959b05bd0e26645840b1852007c2ae8143135222543ec851d187a0d9cb618389154114761ac824089eb1bfc61e86f319160d640ae801f043613d4642959b18ca2eec9a381430aae287c27287d70fb6097c3f087c9182a0afc550807305be4a2c7c244f599160d640ae93a9244d12761ad8bba88170bb41a042d785920b5c9bb8c4a87c74c8441585a8871318f45dd437d875e5e5a178c35b161d0b7e3988c6485ab3d24952905085870bc47a542ab803a003411680b3148d0a9616a8a04846f0e249a741f9a99e07420c6c18d299e0b040c681d180263a6c86d418d86ae469c11887a3031a494413b93730ba207444a38012831b08c43d186130462469c16087a3031a5da41d8874d00263c5c3bd418da34e08c4160818d03f20f0400982370d9a4b5c2c7831d0576276a11bc01303f734f494241f984620b043d1873903523204009418d8bd24dcc2e680130462469cacd818d03870eb41a0418d9e2e232205dc21d01761d1a0c5d1a7021b08a40cf8867000207aa029c5a31772102c02980b91762174c08680b5031629fc1628bbb2a7e1344222965b058603cc5d7926d0166195c1168dc68317043405a8bb901722ec490991c6821b2efc5dc80b91762007c10f810d14fe134c26b91c7175e2eec222984107da0fe45da8539065a2254449887d10e61f8494a97dd17562eb42bd9299175213844d3410d977e2ee405c8bb1003e087c1628ae9177654fc0a18551042a134422280f311ee224c5d7926d01660d343f08aed0386325c2b640b9899a132c3e38a7e80a7102c00f8bb9043e168c0fc8a7f00a6174c5d8811d06fa02e408681fb01ca23b45d3878f05822eea05cc21f0f92225c1f1405383f229fc2058575003e2ee410f896d12e2168c5df87892572))) (q (ReplayFast.packedGroup 6 0xab4001450f851e424a1b8c37102c50c4e18980028a1b09342c8947c89eb00040a94355954e0d5453244e5963e0d5464c43ef96420d5464d414f829e01b4c31414f8f2226e41ea80eb24a2053c16398630e320ef44eb915b03ea1d64a5e91f12e720f3c1b581cb0fee490488a890b0a9a5e6c2d6414f877a0f5427282c70f2226e407592511a161ca4c4486732e720dac7bd924107de006c0a78c21184e23c454744e58e32618a0e2d7f503890f564c18a4f0afd03ae3c89863077a0dac373925115860f542ef891901d50bc606480cf0c620bc226dc4c322c912765f18a8509862f9a24cd20d23ae1e6416d89d513c9125e61589171751124eba8946c8913260c2ee43078582475a08bc03f022e24a2182c58713b505e618283d1079e0d9c56e8a4480b32c14586905b15f5010e1ab89dd167a02cc249804312520164371870902f25c744da909282f31224021817905da1b8cbdc8497016602442088d070e12260c6738bf3265a28f418386491e25125e3719092891305e402186e3150e0db4343841105da12620f7c20f041228320bcc0430e1202cc035915902f2122424b934f07920f3c24e8b4b195e32c45568c910d4e07ba24ed203222e271c5188cdc892f02cca2e8ca922b21b8c38484968913456402186e30e1202cc035945d0912125ea53895b1e7512266578cb111e22ab20f7c0e511c105e68ac86e301662c14a2e8ba1195e1544849404383de02cc04884110dc62c14021803f0082125c2448a4b02f23b6c7178e9908fe0d6c95244898166024420886e3008600fc8268e811e8a4244244847e83df0104343803f079207bc021849d07a23ab224ec3c9107a10cc20882ed2e721266b458a8c892f1d147f8449387aa10c44214489891210444948043160a0d6c546448980b6533c5304453aaaa114c1a4856b0ade081c3f944538dea15ba220d2e3175108ce5dc8ae917522efc1198bac887f19b4205cbb915d22ea45df8071175d100e0ae89be87df2d3c5d443a58452253400091ce824f049c50542338e4a0e9495541bf843608cc2ae81be87c7551400d43df91aa419c73b43d78a3210fc9ca412785c6049c57c43998f6e1f3a1bdc00126290dce23a8906865b1a3c3bf43178b9a183211cd1ed15d904fe5478c272922308202bcb512aaa137a01ac687006a533c7ac403580ae00d480e405780ae10cc2b840578082091418b8a2d125100d63718245006a00fc1e7946900ae15c40008f08806b3d6421886e31bfa41cc85380351f3a05242b8403588222cf483194cd10921ffc3e188410f4e0f5c84c80b31d2a00d402a944528be14342499087214212647e182392746094c0d6813f05da48ac00143178d0e10440a48f9d1eb209e48318b3d2d090b960208929145a143a16fcb372dba06e216bcfad05c90b268158996850f08b415f9054830334f4190408b9aee4bfc8a8401b848206040458c650042171c5878143003631e429f821b02be0a1cc2d88b9075a323462591110fc61f640bf82c91542583c3df42c9803631e4587815f0042050c10d853f0302090414388b9191a022c63285c730b60eb462591110fc61f640bf80752f9a315a143c02104d706b41a04241804206b41a082410116319401085c7190a06045878143003631e429f821b06da3974b6183ad191a312c196916922210906642808b18ca00842e38b0f0286006c63c853f043606b4550846505be180c44988970fc21f248ae8f848303022c63280210b8e2c3c0a1821b003631e40af8c8b030232149d485a9244e57b4449834d06b230a43f08c3d0af6312c0c791111f0a3234b618aa08303322c587801b18f21ba401081430a7e086c0af824121c6060427187dd18fe232c69f88f8848309ac5874021961e006c63c801f0042322cb9c8c2904823234928848f12e6618c6428c7f06d630f42a2815f06f644a40fb4241803e0084645973918522c3c24e8b0f003e0084645973918520514120808b18ca006c63c815f287a32141438c570be20884550852d1cba1824001428784822c3c00f802119165ce46148145003631e4a1e8c85224a1e742b3960f19a22a8463f82210e46138c5dd807310ed090604585c518c9008600f8021190a4944646808b18ca0a1c2e28240850f008464287a3161e0d341af82c88483007c0108c8524a2323400d8c79161e152c37482410ba2062c1d083af18961c94220424198fe007c0108c8504821e8c2d08c3d24a232343c2801b18f22c3c2a5935d119621fc0fb4241804232149288c8d0f0a006c63c8b0f0a961ba461485f5119621fc2a4402180423234247878d161e088c0458c65003631e44b98c7f0b4e150a010c78d161e088c00d8c790a96022c632815f2c6616fc44a88c50bea30a41dc8021187a0d641f1883b08a50086587808b18ca58cc00d8c790a961e3444a88c50bea30a443e957507da224444185bf0446057c2bd85a118961dcc1e1824118fe23f49a4819718e210dc01087b08483006c63c8b0f0a961e340458c652c66225446285f5185216843b7836710fa55d41f6936509c217fc38194c327ea44e4135901681172c3c00d8c7904823214111854501161ba43c68287191a085424495ed27fa225461e8c29069a21f42bd93650a92312c2708c7f142a007cb9785d514e50a1e1438241190a022c3c68b0f0446006c63c95ed1852) (q (ReplayFast.packedGroup 6 0x1e7411682bf04be1c641b6836b005e07c41f48719016610d4336871300f603ec5f893ad1e5103ee0368719016610d4b0785ef0cca19b4389807b01f60acc47f93330d8e121c9a2802701c2044c4e442b3947e2554537909881f75f141a280f301f6272482093a70b0227bc0d5858909fd07c612f87130f3a01ec227839b1c5a08341ca82b30c3504fe017871906d60db412f806d05ae17bc1f484ff03e2461c09f9789073606744cc413f8e3213fc2d1866d058e490409f425f86da0dac38c802f00da097c16bca3f052b07c41f4425f8a5a1a1c1b6871911ce307457e85551c3d082e49b825283f75afc96e417d80e62ec20b9cdb9175103ae00090aa805f4e9401740b18bd61794245921308961bc4070402f805e0db4b9c931701620c3c16081fa816300bc1b68e5d2e72616c176879d00f603ac2f78d0b03ea156c97693eb0e560b1ca3288fb0df202c2075c02f06da0c64097879d07a608241028e5d30b601ec075863302e605f4021820b05d61cdc95e868b0c3d082e311862b2e721e7437a85eb17e2167c105909682fb18cc245914517e24af437a82d682e718cc311807b14fa1be40b9846481d700bc1b68e5d2e72616c0758a7d24261192075c02f06da3974b9c985b003e03ac46a8491160a2a5c6348c630086170c7098a55209e01cc03a968481d700bc1b68e5d2e72616c03d817d01d617aa0bec2ed12f202c40298091052a3dba075c02f06da0c64b9c985b0f3a01ec31286d926521b8c909961b056e4d62058c979058e5fd4048829f295100be963825f005e1c648c3836b069a107c09e83cf09ea054c0758a8f1752306457e8c2704420574039817d0faa1f6c3ec881310461f244048895065e45941428c0b18420974160935721ce30a436980b10876111490f85d7136e4662075c71909ea054c1a6832d01d618a220fc5791cb9097e12f92c7005f00bc0a9425f85de267c2bc9115167e1c645cd841f230e0f3c27a832d0d0e15fc16391d70dce10fcbfa8c0f1862097c6df457f85821be2196c66d058e1b04196843500864c3c248432d8cda0b1c33586652dee3a148bc85f7274e085c196935714f90cb6159832d0c3d15e638c807b0166021411680110cca10d427a8a471b8e4e44c0145598566401a09fc13f00350c063138003060236aa2a9d0111f2a09f4709454b994e45bc216934e8a4f054c18945198d4e21c21eac3d512b912ce00a800d12511296176918e89472b940a18145170510963438aec860f0d9c18343e79fba3edc8449091204e20bc7a24063a2de29e442c8062807700ec74b43df894e33f21eac06306c22b42040cf89010109a66f881751d7d07166f088e91ee9039e1348655058a10441ea805f01ce1a74a99965726dd039e13482c5038a039ca17937881cf1e4c13484110d9a5d4432a82c501ce566c248848b131628d41ef874f084a5d5c22c8015221609d47c183e6884b0e643e7857f19810f7e13487930ea60ede160928507320ba600a923681cf104416280e7042e0f3c118817a81cf4bb4102879304d2104436693d72ea2071432a82c51c8a0ba4bab83df2696039c00f956b188a2a5c62e8bb1043a29dc8e48c611fd656a403b916526c21c9c3e28c5f11060f62174c3990f9e439c660927f0dfe2bda073c3df003e2a5c62e8c671762318c10e80e70ab1071613486550e7a10441ea92512ea2483402f83b7117e0bf417484570c9219040d682c50d7e10440488a5700565fd421294d7038a128c46c91508947128c1298daa89471fe445386171c49115e0e485f8884b348468d8d731cb212946cd42fd94ae001a174d1e51a021d62134c2c51306104413482e90d9a290c17e84250b820372212c3cf25de15ca1a8ce032d7637ba17ec2e90dc6004a174c6cd084a09a41a8841107ce0ba417e93ea85d3115c009874f13a24f5c16282c1079e128c25984ef06de0ba479a8f8089df0d9c51144b3913a3bc2251c65327ae083c0508daf06f6284c1b78ded0635115e4138758884b09a420882c5221619bc31c875886a309a41628411084a0d4433786e6884b10443338a5e86a3260c496861e84d3104413482c50af109a61628411012210444c186cd0ab641dc2c582690f260f244ab87590966115cba886bf0e7a0f9c212865325c20d442518f310a4e13bc73b858f0aa6319a277d49b08ee0a32259c4110d9a260c2ad868723e2128e16284112fea2af222bc2c508220fa42778017253a2b82134c3c908220b1413493eb0f26255c2c885370b161b344c19077069a156c2e084572cd2056c10984ad0c2a39dc00f809f160a5d1c0c287db0f9231743868a9688af263424d966306365492134c3c91fbe1e4c4ab86cd130641dc20883cf0966146420886cd058a260c83b83c90b1616443c989571fbe1704517865327d61d4c04897511ad609a42a29465279e0d2c22b894b1ea239dc00f80e318c22c1454b8c1118ce30cc0c883c7094509a6162841104d112ce32984b30a964e4a2c8c3c90eb1163e3228af30c2e44ac129458b858a104404882c50d9a260c83b959b0822162c59c84112575162e366898320ee15ca2bfc6ff24fd156e31686330c4a33ac9eb454d8d4e5cf22a5c0170d090e1e8fc871a864f0894269890d064e34ea0ccc0d501fa1aec1c390e5033212140f545478e5a266a2a2c3090fed150ea62801e8a3b) (ReplayFast.packedGroup 6 0xadcb5b8409002e1614254880c83e30f441f491d721da0adc00b80af301e36ca0abc6550d9e1b3405783391211019e1e8865f00be09cc0338d0d07d213fc1f083cf069d016e01c86e300b502be1f484ff13d20f842c385ce81230fa4176886503e1016e27f80b301220a3c3618f990caa48f494489cf02ae09341b581f100b63434057804281233e1c4e781f1012210c451b424d89fe016c32a8d0d247a4a2429983370d9e3592057c935269e08642e785cd22dd02467c3905d00b61954686815714a614cc830403984ba02bc01a824d04ce13fc1f4857104c63d9c001803907de0a941828091290210fa152c043016610c426c929d13ae1d02048c0b3012240fc1f484ff04ba104467f94450a160a948ec43ef800600e482e857107d21afc36686cf13d208643438411086219b42ee867b060a0fbc1e49815122610fc29e87f50f4e33fa1f7c3e9060a000c01c857109fe5fc4824846120050c1617688652f790a96059912322e5099e12e86e31ecd093601a825d130216746a4813f09ee152c7c586cd0d9e4a741524035815e09ec12e8035082209343438304849b1b8c2e5840700dd00d613380af006a20e413d825d07de0fdc371871903e6172c49a842d04990fde2b8847307920a3c1fb43ef851e1b3436783ef0ae211cc1e483f795e64a921f7c83904f6097437185cb13d2101c126c03d1c023894711864d00aa11cc8cb8d4510822b643d383f6806b099c057825d1302167409f84f7080e004c36686cf0a2600d4800929d08e609346a284952011099e057827b04ce0862182c28f1c3d099e3718e12815f411c1338f1d0dc636ac18284111e6e3d2c371855f1eb2465c42087a7080e1c640578f3d28be3d0a057c8391eae3cf42c2864d2732142c2738881015d0c1679b82670dc636ac82388390abe3d647ab84070e32253c79e93d71e96465c32688410f4e517c9cc85f31e850a966d98a030a360c12133c2a51ea904fe9c4852103de04fc133868706aa09fcb5f43559b5609e46df4267a71214840f7813f09ee024496f413f827e144a0f7d55509d6410a09fd38904ce14849c4831d05e604fc0f7856709ca0fbc53684d706aa01a41a041ef8f3a268c57689891b66003c0f7426784ce28aa290c677126a14822a5c59d08663e2a290d3890a961484289454baaaa13ac99a91e08a43099c1a945138b3a4b742198de289ef02cc96f44ed92aa36a2255d14d15da12acb2d8d050efa195c2169527124e275c2c0900d0ec20bcc2e58ba888ef3d8407696dd0b9a122c4199237296a273222bc2bf2fe90f6e82984f7107242349cb806e864f046c2c0863f1b590c5634483da852b00dca3041c5838a3c6a115c5510529078e5828143003d061e821888a810b1e941da40618a2613b2011c023010a018407991da8047008c8ef818725ea004a0c3c08500c2061a011c023162d061e16380fd23b502160118229030e077c00081c724ae021410b4187830e0cb40c39257145e07220c3c2290046021422b821721ba067c2b9856d07f2235424889b10f76425a042c5210ad9008e0119373145e4372011c213041e08ac3d1831523be078c0008187010a04d4bbf960f1b8e258c00891f306de196c011418783c60f240f18001069a1e8c93397090456477c21697f5064e158c9288537027a5d4423b8e77160a31a46338e251bd61cfc0c34327841e21b20f1c1e326e501d603a83268a2b5af40a9450fa05a2ccc84b444f816651721cac0a5072910fe3228252883f0f245a543d38662279c9f9439b9d3209ec7524299858e0a64a3682aa872b4ad475d83d107c10e1e708900e868b3d2c709827f20210cbe19883cf07a2362a196c3c9005d0c3e21987b285d7495c08c42e3afe2235216bcbbf056701cc58942a5851e3cda14dc6e516090a562dd95a7042909a69d7980305c5099e190831d075a4eba0f7c79d0e361bbc4c480b303de0f2c3e0425f8f220e1a10cc50f20a507c6bf9828f14a103ee0ac8081a99e01b4017890f0c9245349d290db06365ee449a8dbd0ce2003c328808101f60b1c408927d2b761dbc55d40fb8d360af4175820914b219e2040c649005e19c43258677299e01b457690db0052003448297b9274a45348d3890f05320a6c25382bf14224bb48a380fb14fa3e248c0829f0822154c8088f9504ce200c3dc88470102223c13440fb81f62b2435096b281f737946c685151af500be3ce802f01f60f4c1038209027e07c4160821902b21ebca4396d506360dd415e839113c1086607d81f1027e39749b7853705821a1c3ce83d30432495c8d3802f0642300457888e7183a006c00f8a8f184e2ea457e8a29127e1e3c1938735036a0a820f8c79d01f60f4c103802f03e20dd4bd786f50caa4584005801704be240c202425f81f64c9a0f8c0fb027e1a1c72e91d7117504fe07d8e5d0cda0b1c09f899f0cd619b43ce80fb07a6082492b8e5d00f607c457693291182010c8a2860683e300bc09f831b01f6267c152866d1cba469c2a59275202104fe335866500f604fc0f8825f2bce4ebc35a875f13fa1594095983684bf03ec2f79257234e00bc03d83e90dc6260427c85e5025627f415b89c300a507c607d866d264d04fe07d866d0cd619943ce83d3040a3974017807b1c5a0e7409f93252bcd04fe33683e9246227f207dc02f0e320dac1b68295027e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ee03283c90571049e0328083882214b2034c0450bee080c0a84065a0a6020c09d8267024e10540328069082e0c94834412785b604ea078c05f01664dea034c13b0caa017c1339053068e191c0348083024e0404187913b009a1a7c98b40658f6e03c4139811b008a107403289ee827704ec133432581660da4576413ba0a60d3c20b841100d2020c80882c5065619dc09d841502364c5c81890690fe6123c2dc413ba02202cc195834f058a104433b89d71f2a414c20b8069010656ec1ba83251fae04ec72e4325864a2eaa195c34f20a60d1c034808301662bb408080231a7a4c5c0a994651d0e0bb41f2832b01662bb420882c51f76389c8ed928108ae2b5a1b4c41101660b144eb83da869f3e5482983470c8e04044744347824e3d2a034c12701663dbc0c3901100d234f4041429b80324a120c3c2bf2509049e9d28083800602cc808808302ea384a041c34f01060d1c05982c515da049c14d906b0c922412093c3470166049c06995bb24fa258c0ac412781662bb429b8347024e0afc0c38b0d003e1b2457d418781660b149b9914d08ed020e8c08369069e02cc0418aed202201a41a382c521b645343248211001a003c93e822d057e0f3496b8b03030e137c059822d230a0afc93e82c503f21594be68b050bd620342364369868e0b1407d434f868e5b0c0ac4083a0a6020c1a790532f7e3a1a1a7d14d068d020e080808304cd0d1e059834515d10cf615f97ea866f5bf4a0a430f85da2e84a3b983285b702cc32a805f26f50ace03d93331a323ee2133c0b31c2507e638882c5091648dc1df4127858a006a04dc0cf15b5013e04d84810c86013c42e41178f4209dc093410f8f7600c2044ca5701d23f2c336818d17b90146639855d160d00d61bb8031858a07e40878031022e022405a8051006a60cc1a28a8f0642078408c40358062043c36782c100690226018810f0d9e07e41608337068a00d61e7803480a300c42d1805104ce089495b88970f921e2408790d50216039403992fa80a3045c01885a30112099c02880b5058a2a94160802f182e0554c384051858a00c42d18089154a043c82981f905660142018c2c5130600c416d912d124a5fd216dc03105b6043c16282b3154900c616d9053058a0c3c19e8759154a0b049b9832d00610cf61e4830f83f2414c02882db058a0b049b9830f0eb200bc5528031982e32245898031191d014619b80511b450c3e16d81f9058a0cf45d0830f01ba0ef4ac38c2c861f414c19e82c5090e029c1a3830f03b24d021a3ce0f0a06363219ec2c528f64c149be42db8a1e045e08781f9022e0f241a24117822e0cda087c10f20a50b0e27a8b4a821f0b1453f82c1174e0b0c5de826715d200c611080e503f21afca8f8891112e204c3e4810f30e61fec01880b500a246347a4861d21d20f72161c2c514fe07e4336832d05860b6c5d7818d177e02d45dc85e715d10a5e9a78bb28113099c07382c125da0224c31801f043e0b0c14b8d130776463c8084297858a099c0fc86bf175e303c62c9751152a414c3c6829701ca0fc486a8897016a1f2419b8051021e0e1c8748f028587022497680e70d9a1e4c0fc866d0dce0ffc1e583bb024e0b0c60e4267867a099c044c3cf07920b143ac8d1301125fd4709433d83f20b143d086cd04ce0d3419683c9079e0cf453f8bb9177e2ba45de9373230e08843c280890a6e384cbfa95a320a62ed4af693c9175213ec897908c867b099c1e782c107921e841a380358112414c1e4834d03f200d40288f4a806b384c16297f50cc6414c01886cd03f200d4a1788a901ba0d0498b928508b60bb473d8f4b067a0e6a01ad05303c2073c01a90551f2902261628089066d0d1e28792b31911099e808818d1772414c1608c130d9a1e840fc82c5068e36dc708825d07324a141338c6f184e5becb97843708ce50bc2458c62868f06345dc80e90cda321c1b08b0c860b000498b405180a20cdc0fc8e870006384c59e8305082201bc21182db27ae424c27d83d72119014619b81f905820b1435f8e871c26426459e8305082201bc21182db0f6e004c7ca834d04f6268404f968f177a1fd43fc84910c3219fc33e8801114e516c99f8617205a1cfc0284305a13211fc18292a5068e0d1219bc2c512360cda19ec6bf2132140c80184fb212e1a0484697e520f10cde19b8b3d06790cde19b9053167a4a9219ed053230207e41c183eb108a229c19e86bf2132446c7dd834787922d2c0249114867b404419b905305824a2459e91ef1f290cde0fc8f4a860b1afc84c8e1321d23eea17cd4cb1e050b6e1608af505b6475c196801285b70dac37a866715ea004c17c9285002e101457a80130cce0be419d87b707321e64330838320a6260c35f82db093227543178b91128219ec73b928722fa00bc1a389fb00de187217cc01308e20a96c1c91d683f301b416081f88083010436d41b1831a15ca056c1b1015a085a147d6b3020e2c02133c2ed17420b0cc19812f05f1098e8a280b6849b410c45e41f1858a0fa41e482c103e21b8cb59815902e61f2c2e541f1858a07c4001814515d107c61f481730dc65aca0abc3d1079e238a057c7710a3636ca033c05b0072488403380af02ae475c15783c92095055e05784ff06724cb41b4833713b60cf2057c65500be0fa427f815707a207c419c932d015e) (q (ReplayFast.packedGroup 6 0x1fa04cc04b045e02cc8d39373057e079414d406983c622ca032c22f0fe6012c11f80b300ca017c7b082bf04e2458482a86f5036658644fb80150032469c7e98b3a80cb1954025c13b016601a4add83490ee249541a182430372583c032822f234e349c8c782d90096291a034c13b037208bc0328411022637f40dd8099022647a403441bbaaaa354c27586330c4a18ec99540998166040404c96b323ee0bfcb4d41b980ca04ecaaa822f016606e410682132b7621b46fe91872aaa15bc22981ef082a026417f81fa80cb04ec03280b3037256ec109955504ae15bc22981ef03c501960dd813b045e01941338113178a55545d88f47128610548b9898084cf019409d9555045e1b1c06880d3124e1dc492a85cd0226099a032c411037639646fe80c300c906e6aaa8375069215bc16640c3807a02cc4a882d3000a030a09dc0b303725b7409d81bb26e600f41628ac7254e176c5ce41b98276137c0dc424b863a13ac0fd41b98372044c12b41b98496034c0dc822f0ac2044c77882670b9a3522133cef113ea260212bc22f0c1e0de42ce424b827606ec16297b917623d1c4a1881f03c710544c041b9a47604eebfb960f037600f405982c5177606e4b6e8b3102762f0cb84889b254e078c25d8bae83c72f645fb8b5d17fe1d8c5fc41b9837606e47e9822f0fe6034cbfb960f082a044c6fe89f503c6501c18982ed03f700f40598101013239e49d841e3afee08bc0dc8fd3022627d43f98415090a032c06882c5016612ac8d341b9845e1fccbfb960f0f3600f416281b901e650144a581e30ba2073c7b9832883c702cc00c93e502da1034209858083a302cc7d141c58166040469081c480cb02cc6908064837702cc0d7c1af06aa378a0d7d6c103f502ee5dd8bcb17aa2a045aa80bb178d065e3b68e24813b02749d981ad0d022104422884b114e110c9dd857528610206036864904ae074404040ad855e1e041b383cf07a209bc32c80ac82f71bfc4a240f18f260b144c192ed0582039c366817b079241dc68989570d0e5fd45818a95175e303c6218c5304420f1c072819701e20d9c618815d035e201c3f540f1858a57bc1a080f11c3d05eec318341031a0b141dd86e71a2605ea090c2c1058a078ca17812128f206ec06e85d9250a004c06d82c503c606ec06e87930ba622a45cf86cd14060fa2090cd1303760b140f180dd0ba61764454942f0cd219b408c824b085a048434b884e824315b43c9898326c205ac09091d5140616cc731424b83c604644138d128407046457641e38376079401786cd0376177c16293db0f2607948ad8a03037607840f28d130b820fa20ddc75903760b1449080dc83771d641e481e3225a1d643d987931316004c0dd81f9a5ea1f3a0f1c983124a44b20b2c00f002e22a40b282f68377121c594849082f30eec01740f1a4a2053c2b940e381c603c4059803d02020bb40dd81e303f237f40bc918d1b3e35c41688295013a366419e8da082f300f405981791b523604a048df882f300f4059802b087e1ff44239197016636d413c817883f3078c07181f904fe05e20fcc1e301e2038c77e827d02f1078e07880e3037602cc01e810105da078c1018f1d03f25a6423d92a51ed5080e6cd90c5254a37520fccf751b52092a0f1cd731c6a390cb4c8e5e837702cc545803d058a10448d3809682f3469c093c2c5007a02cc545953e81c70494071852c824b02cc54540e381c60c24059836701e256ec01e82c5024a2b1c3dd960f19ae24d474581790b9504960718309000602ccadd927d024a007c162811f08ee4dca08fc03d0286031a071c36706360cb4184813d016656ec93e8125003e0b1400d834d007a01ecbdc822d057e0aac0dd9185023e0e5c0718127230e4dcc29b847708aa39ac5828c670bfa30ca093c2c5003600f406381270e1e086c2fe8151031e31320c0c537058a006c01e953f177253cc26888d3175d05461e2840281e302cc078927d0cbe0a1a078c0b32b7649f4092815101e2060487640f180f603c405995bb02a2578c8ba81e3007a0b1432a86710c5e2bb43ce871117e2122c3dd41e3a34e0546059927d045a0afc1b38dac81e31884078413b807a02cc16282de81873bbc1b98f10811b453405982bf045a00f416295bb24fa047c41383cd079251640ac830b077202349b980c3068604ec86d8477001e054473598010dae1c44bdc415181664dcc1628477045a461415f803d1bea5fdcb07880d138606e209dc3c90006396409d406580ca3fe209dd37301660b1423b81e281873ad482a86fd1d450236059822d023e03b48c282bf01860232093cc3b097e30d2061d237058a07e4165408d816608b48c280838f7600f2032c0b302023784a958f74807b01940368f4b20a600f484c847d212e0194041803d21320194059808d0236201408080c313de029c34e835111d21ea2061c12700ca00f484c905308ce023422d82c501be0114061412780ca00f484c905308ce11f4046845b058a00040649097018741e418a9826811b116c03280b3058a39dc344980126f500f68298127027605440328805007a0fac42487c302023a1c3e680b3048a030cb4292a5035a0bb45a59115222e0124a08808c827701944029053007a049c1f588490ffe04ec2f684f48277414c0938805007a0fac42487ff0276094a0a8c3c900c9) (ReplayFast.packedGroup 6 0x2e604d80b1057e0b1401797b928da24d404d801926b6044c116800b06f213ba058c09b01060afc162802f2f7251b449a800b0b62034411687590172044c1a083671e1213bc7cf80b08173002c15f91d706ce0d02041c0c3018e002c041809b01660afcb1b9285079216c406180b9011a0b146f4802f126a5ee404d9635001608b407983c9005e0b1400c809b0b620afc9dc82410a5a00f406f9153283a312427784cb1689037e208803d2cb610b49d5825b15e62e8a041c0190105031e00c85ea8187002c3cb83c912ae002c1e487590032178a05cc01926fe002c1e485a30eb1023601e8019004e023400580b907922efc04d81f5279a1d6205cc16100150236046809b00160f242d88019069a0604574801f05522ea41b3836d175606fc5de408d80322ee2040c52d001501a61e4800a803302e44d280b300325b747b080ef1662483c6a1800b058a01a4942808d0792020426e80e302a6172a00cc069016602e4953822f0032044c77889a51a860b14b0797b9085a0ca40c380c3057e193a061cd43085a002c06183c927d5030e4d28113045e350c2b089f5001616c46fe920f0f2a1d3c4d581fa8173002c1e4809b001614b4b078cd726e616c420a834100160d9c15f831b065e13ac058c0b30b962e7204dc00b079201b40718340812f02cc7b080ed2dba0b14bdc87e8811b182c2b08d5680d316640054065886e0fd202cc0c9016613144ec404b81660acc0a6933280170234025803d0136007c032811b0226002c09d80c6801701940598aed00d21044005805908b6044c05a809b003e025c21680c30a6e012cb2d967f090a078c05883a1238502c60f481ab05f50196059927d058a025cbdc97b3001601a4208822d057e0a6496b806480b302cc025803d0f7603cc9bd809b003e012c162824101662bb4034842d007a1eec9a780592cb6029c06f80450286000a04dc2c5012e5ee4bd980b315da01a4216804b007a089c05887bb01e65904b2d934f2efe1dcc3bc8a310652204413b972f190225cc04d81af06fd02c611380b301a6525436380b6812f02e404b80d30161025e05c82270016025c0598aed0e2a01a421680c3009600f416287bb2c82596c253934f2efe1de45188329019e03244c19581190215dc4b5802f2e7218fc27681e502660c8a05cc06901662bb4005842d0822030c025803d06820bb405c87bb2c825b2c2f5894303d102e603480b315da002c1a082ed003e19943358711085a1044061804b08b607a44c18c9f0bca04ac30f80b9023e1b740018d3d20625adc03240b981e659fa04bc0b315da01a42b282c50096090401e953f17722ba45da80f30f1e132c0af8bb1244e3ee400f4027977202e45d8400b858a012c120803d001639740f180972a7e0d84063400b81660afc11682c5009609040348aed007a009c32a928523ae4b5c02f83cd0016005400b927d039a544c0dc953f018e0d8404b8565054a3b84406829c812f31cc25f8c86804f08b4162804b048202cc5768069085a00f404b80e12d860c74121810909be0b64b2780271a9a132c8c48bb8804f1b1c47f802682130bb411680b315da01a46fe842d0aca02c4089824a81c30b140258241016600f48c780b10226038426591571f720d02070c13f177102c64c180690cca02cc57687150e220afc116804b007a0b148c282ab01c21eea04bc0c30166025c9148da728ee049204bc0b315da012c1dc96c3061a025c12684de812f02cc15f806901862bb402582c50e2a19ac3328d6728ca4c5c09380b11b4d01a606180b315da012c01e82c50cee218c4eb871100d202341208e31012e03cc11682bf005e04248c281d1251a04541d69313063a10546d38bb909a22eba046c2c5011a03ea084c0b3292a3414079822d057e461424281ba80d302cc15f82c500d24d54116918524d20234025803d1c625254084848500a6341496f4109858a00f40258e3108b608b405982bf00d24d548c280f30cee49a404689d710c6030c0f781c503d101a61628677016608b49348aed0c3e08fc0849641230a28bc7bc90c7071a04e4034423f858a012c04b803c83df00f40598ddf08423fda0f1c0b315da0b1401788110cee1dcc48a41db808a1452065d4990d16216a061c5a3009600f406187bb0922121c06580d304da4dfa0d5c2ed028251dc00140c381662bb4061842d01e659042d19497009602cc9bf8ad31f7240e2061c5a301662bb4025803d058a19dc43189d7012e38c407980c31f7219242488487019611142db94972e561cbcb208a2f023607142c081ab027204dc2fb831d075507160598aed0e22034c08d914d05da076c17982bf05ce07440ddc0b315da1c4416282a525ae4a143db802f070a006478b84872cfe165c1df41b981662bb4216967f269e59048e4877d0ee620441c28a1c824b012c01e82c509220494a41413b82863bc40014101875e42ec13b40c3858a275c482917480cb019405981011ae6397c71a96871c850266324867080cb02cc0808dfd1cb207140618dc1052a3e2a025c04b011a469a025c04b045e02cc0328b3124fa4b5a032c09900ca48ea04cc113013208bc36380b315da40c409d80d3254e1584032804b234e0afc44d852707420f0448f89f5070a0bcc615898130ce2c8c58d8b1d21862b7a09dc0d1009608fc117831d064204dc0138a331136))) (q (ReplayFast.packedGroup 6 0x4d6c27c404d820a1c64216817d07921b3c0168e7b06ce0b041e781830ac20c1c18d82ed0cd2198c20886e300620fec0b289f90d5a3c94291838f027201342e58dfd208e471c89d418389120c6c33486631d1642cc2fd86ad07f60afc277417d8d9a00b433486630e3204141b380f10f420f2473d843d091205f42b681830bd613e20c1c48b0922112c407417da6e6158474590b3091606ea082c0230cda1b8c3d082c102fa004c0c692850ada34f49e18105292505f6011842d0cda00c40be9373060a2cf42488183079242e48c587ba830703c40a98367174905f6182945b0b46008c86f834d0f4219a4331866d08221b8c09e8537167a1b3407b817d1bd6374c6fd87df1b5505f66fe82c101e200c408f848b2fd605f458880b3020e060a0bec0310d7e05f40838073177a060e2838a41011e3a54728882f1c7d05f6063809b0e16232c44c8875042a5d14284411f960a05f400c4023825a047c371871903062cf40c4945b0ae61b3416087a101e24f5cba8834d027a14dc6f581b109164ba42e697eb28ca34ac4198023072e1cec81483e1062a01ba0d8cb0518ce56746344189806212449b9830e83070c1408fc6e3002606c4388811f262e011432a81d3038e0bf449c89ef146626ea08fc1b10cce1c5438886e3002619540c1848b17e2047c0c483b713f9062683786b104760cecaf193c322c1060e0c181b10cce1c5438886e3002619540de8d2708ba1b3432a81bb00be06220dec6670e221b8c00986550476234414d81bb03130bf486e4183967a06c433387150dc6004c32a8491013e2fec09886ab04760a62082c655061a443c87695331b26072469e40238dc6008c0fc801280470c8c1079773086e1abc25681890e324f5c36793970ade147c57b83e12ef6124498e871d0b461c641a6813d006214dc07883670046007c096824d043a060c3f08885037a160c0828c3913a62c2a0c1c7d71186060c3858b1086471abc10784ad040a0c8c38c836f27ae1e841609397085e008c7be92a28647083c35784ad0ca6083410286e3002625d474286ff0972276a18ac51f2f250b6e045847522a107be6b28d688077157c49b803a80d30b6c0b184b500d102ee0f7830e80b3132426380588017002c05d4313801626ca0b2c00b02c90c3e00588e48617002c97c4173801605ca031c00b00c50bee00583d485ef002c75742f193064ca2173c00b159d0b7e00591d085b7002c1b842d98016125a169c00b0939053e005814e85a3002c9be42cd80160dea11cc00b04710b2e00583e2858f002c49842c59306286a15fc00b2b490ae60058aea8567002c47942ab93061bea154c00b141d0a6e4c18a428533260c46d429593061a4211ac00b04690a1e00583b284fb002c4c8427393061c5a08ec00b023909c600586f882c7002c0b140bf801602fa0d2c983034909be4c187ec84db002c298426780161ada12dc00b27b1095e00586d4849b002c5c9424b80162f32121c00b08c909060058a7a847f002c53a422f8016329a116c00b1581089e4c1924e83fb002c62041fb8016277a0f7c00b11b1078e00595aa83a3002c45441cd801620b20e2c00b08d5027e005809e837f002ca1741bb93061a8a0dcc00b17d906de0058b468367002c55741ab8016448a0d1c00b1ac5061e00596268303002c68a41618016334a09dc983089904e60058a06826b002c53e41338016564a096c00b2fe904ae4c18940824f002c9ed4125930624ca08fc9831245046e0059518822b002c4e340938016024a089c9830c61037600580dc8213002c16340ff801603fa079c00b155103be0058ab881db002c55540e380162a9a070c00b1561037e0058ab481a7002c53240d1801629fa067c00b150503260058a70818f002c55240c380162a3a05cc00b153d02ce0058a628137002c551409780162a42046c00b1525020e0058a888103002c54c407b80162a52034c00b157d01660058ab68097002c54e403d80162a6a010c00b155900660058a9680232acc005c00b0a5a026c03480210022116c00c803d0166012cbbf87ba80970afc03d802100160f4402c856d0095016604180588097008400c800b0b6200045a88af30716002c008845b0032089c08980b3000201ec01e831b086a04dc82083fd0f750086034807b0032089c005937319ae174401081cf022606cc4fa836f05da002c2d88dfd057e01ec00c80c9019e0c9c0898001044e23d44bd81fa8043004422d80968023006400897090032004400580b326e614b48c385d100425b74216832880430044005852d2c1e00649b985d119ae2c1492881ad058a319c62e802118d2318462f86a50f0e07f2008c0810032002c059808d01a649f4025809b0792258486f8011026a50ac058c56d095d012e00c800b0792012a046c00b065a023204dc32d001502365828019035a002c01e82c5057e068c4bf8083004e317c6338c110042318c46b878b044630ccaf683670941020e00c822701660bc48c24059803203240678227058a27643188059002e278c2008eff033e06dc9b0401980160f24005809b010616c406882bf045a0064162802f2f7202c4242808d0f6e4a1496b91d71a0a03bc09683670662193c1e88a3f185e0e2a046c09b057e0b1401797b928da002c2d8852d011a00641a680b906de054c061856d00cd030e71d842d2195) (q (ReplayFast.packedGroup 6 0x45a0b3c6cd021e5d44040879f006a276c0b385350a1a122a0b3c081006a0ba4a07412181024ba48c380230a86000a08bc4bd160e31cc63a87852b6d043e8c387190319041615184691f1d02ee7248e4b08ce391a040c08101ee1a1c05d801325ea1f3c04040bb8062020407b8687006a03c4160839900da04b405d83c9065a461c082808b189e2ec400c8b0518d2319c1808785220208f460f40bb861e02ec03d84cd18a902060188081021e313c03d84b718a1043e01887bb021e01348c340ffa39637aa01ac0350d0e00d407f8089023103fe1e48035229a016c07b86cf0d9a453401a892f007e0b041e78119017e096c166819d01b739ec277405b806210cc21880f7089e016c2199186806b036c01a804d230e03dc018914d069a03fc000806780ce06f207fc11701b600d402682c10cda198c334914d079203fc0908367086a412c1f48525072904861b7980f1e6a09cc4ed40ffa29a03fa08bc305006903fe1a680671e82149a06dc167020a00d4018914d022e1b3436781ef01b60f3c4d580ff02420d9c11a92e901023072090c0ff006a059c38c8117020a0dbc18d8f0103bd03fe06d86cd02ce04143678035022e45341e787190582124c0f793d7024207440df940f250a03fc1b7831b131e1c641e786cf0d9a041401890af0b9639e459241f1820a5aca07fc367085e21ba06dc1ef006a059c38c820901b609bc0508213058203fc15d826683df07bc06dc03501b6059a0f7c12d03de4c7408b8167020a07c418d96632d6507c6974834083df045c01a81670e3204140e282c1250a077c18d886f06dd077e367803502ce1c641608493024e03743668117020a077ca0e819d2e86598c0f7812d06a107be04f96b283bf27e41b389f0837707bc15e4167822e00bc8c3812d1672387a09dc31101d5045e1e48035822e1e64090818d15da19b43338661020a1c44366867502764534095801300be059c190831d1a461a34872803510a606fc0dd41678276199c3cc82c103e1045e15f914d0f420634b97925b0452077c1628de314b6059c08b82f302e50b1692d87a12e5e0634576886b02ce15b215fc1bf05824a1400942bba5d206fa040d5a9003212c4040410f831a043a0ecc1d905d50ae605582f68557042413897f902690a6e00d82cb18a2130c03d429989023a1a14ac09f29510a2e2b984248507006c62784d5003109be959867684d71e14374854910f22cb2131c34d00cd095e9de95710ed22e120e9c5c32332224c45687892459025e059832d0136155c0a181ad04d60d9c126809701e2074c00d421f81ba3a1a0a7c0dd0e623a1a073c17904ae053c29b802f0742307461380c3003e49845d480e7043e03c41d8801b183655c43c7842911e2063c44a8891112e5c6c15c93bd07da308440388310f9222d43b385170702042c362825d0505039e073822e84af00bc1dd82568313309c0c480c284af03c401783bd024a168c0b98c2715fa030c00f84f1003504963c881250ea1092e64c8cbb03ee32e20b8c171220908ae8d083f0828b0514115423b875e0e9210cc6871149062e2e8818a83f31df415d41f18caa0a520f5c3a70a75079e10d88f683a70d642fe41c982560a2a0ded1c701a106ee07888c88363130c21c4091831a042202dc34d0122016c125418989ae006a0c1c1ab2e724d420b1cae709aa0582034c16305ce01a400d417d99060bfc74e4165858e319a0aed51f112a20942ae878d06b20574abc883b2a0d055e0a98161000504e6371821882470f1c07287ee822304442198013085a19a43318909250e1bfc09c41118cd2198c33680f715da28e40d5843101121b3c366932d0556122408883530472460a088caed031a00c480b87bb011212cca69818d006248dc2459145051610dc185801f0626095c0888b0d18fa30ec637819119e249ea088c4c100a103de0be87a1079e0b0435783c9024628e48c380f10cd2198c07b866d02ae04440b241578a0a13fc2f593f90bc2079c0959469024e10d41fc8db327ee5e0cbf5833f02ad05f609180f709fe1abc091866915da10c4c2086cf035603dc0be8db307d105f6bc082ab2fc9048e026893a81ef1b3c35781050a0a05f435786690cc60414282812315da03dc68993a50cda10d41fc8183060a461c5a88e8f17360e2c1b3814d24262e920c1c6af020a14140918aed060a10d41fc86690cc603dc68993a50cda0f3c8c38b511d1e2e6c1c58367174a0c7c137417d8792048c576416587921abc036817d0cda01348c3816482fb377424441658db227a473d8a3f2f2a0e2a088c6af079201341f9914d0cda1414166918728d210d41fc811102af0c6c25741118d5e0fcc166804d0a0a51a421a83f91e7502a615889651a02098a026c6690cc61c64082804d015204442b683c90a360c6cb3181398256276a088c0a9009a04142b084eb07920c6a057ce77278e2352054c3c90e320b043d0836f009a10b43348663020a1b340ab83cf0222083c02f848902ca04e416282bf1b6602bc05490ca82731a0c09c801e82cb1c64366804d02ae083c1e7810508b60d0409cc1110f4203c40f58707059215b2026c105009a07c2045c2db011611ec6fc404d8dc60414b5986cd020a05f41e4831b005a10b438c86cf1cf612241b382c1079e060c2b0804d07be1a3409c8127088e059209cc9f919f2) (ReplayFast.packedGroup 6 0x56c026834d244d019614180df0a72481444a889110fa220c24180d280430164615806900ca00440c4879b0ace32f4069816102a60c5c01080f70d320364773853f01c1019604180df021216bc391806900b230ac02682150aa22254448887d1106019407083d903ee233c0b380e306fa03ca032c56522ce5e541fc821309c20194254408380b2002c615406980b230ac005815480b3023c034805901c2062414180ef010614dc069826b034e0042047c06900b203840c4828301de008434c808f0a7a429a047c28301de1a6429b80d30b8a42a4135860b0022499c0ab4059831201a4047802100b203dc06c80ec811f062404185612e12058c5344083a30e0622034c069010604d408492730069020e03484d702120554041972919261a9c1e38cbb026a1e2c3818b1f1eb6023c0428cbf0e4602447298c990dd60cd4afc409180d2135c381815501063d6c58f810907f25b8c37f816b250e47541a6834b020e09740398a172eca0a12047c70300d2135c0418f5b163e04240aa9729192603941fc8cbb02ce08740c884a3011e5b8c37f816b250e47541a6834b020e0974039863d2dca0a12047ce5302a23262042c3bd2979020e03484d7197632e438182cf09c61ba43c58705119621fc9b2804c80d301a414184cf010632cc655918726e614dc582868304d6007c2e88cac81075c241a0406980d2335cb89406989aa133c06c8ca12e12054c28e400ba30e1c440054017815e0a1a005c00b230e159c3d18017011e0f8200bc901234e08c43d1800b26e6461c88f8567130e533c44096b3229a436c01a8287001a08dc91b809e80175f348c39373120208c43d18987234e1a1c0888711001618246ae9319006a0bb41da829f046e20cc22a80691cee0a52005c711022a4dcc48082310f46261c8d382830106220427591e109ce354c4f08239063a244400780170b9a174402f8085034a04fc00540838d0e00ec11887a3120237f44c391a70e06260482396b3053a0bfc1b28175012208dc0418edc82c7058c15642a5854a00d43d1927121ce00bc14542a58506054c1b6978d006a439c5ce848b03bd0a8eb31910f13ea16d4273429b865a016a145c1df17610a0eacd92510506037459e428796020d8cba4428385064944280428385060eec7204283ab36494406e93730b465da43a6872f0506461cbc691a719ae14dc5f7801b003e025c39884cf1d0d0a0e9b9874d04e700bc02d427180360824267807a84b7096c021426f9ff610cc80b859d09fa010480d41a5834a0e7a133d05305aa4a9417c425b808212420c1c183089d06f641f81bc844f12149b940c5a0a63c8477a8f491e723a1c1f58841108a1e9c40080c5066e5112055c1431db1029e00d8b11118e2c3200ec229077a1e5c4b994bd27d607d48da8af723221414006801d014e02ac49e82270eae0fe42d08a008487107c5d041fb8b0a4f1c8b9863328f9020e0f981fb09aa12ec041423f8036012c2618c6c847b4d3c01a404d963e034c26b804c84731c6417940c983e62d7c26b80c8846b1a9428c422fa1ce00d2009c01305550866009829a8313004c0c4405980260162104c0130505058e00981628133004c04c400b8026002a09fc013027d03ee00980fa80c7004c03141fd80260bea021c013008507ee00982d283e7004c5dd401b8026006a0f8c013055107be009895483bf004c14341c9802609c2034c01300d106e6009888a836f004c23141b3802610620c6c0130485059e009823e82ab004c1174135802607f2095c0131381048600981fa822f004c0dc41158026275a088c0131c4d042600991fe820f004c0db40f7802606ca078c013126903a60098134817b004cbdc40b1802607ca047c0132da90226009840e8103004c6c3405b802619da026c013164100d600981088063007c1d183a9189a4bb464740258b6e1794852402385ea023a009c081002600c40268025058203c43d086630cd2008c07b803509161244bf589990d9a04ac0e4858d25961b641e783c90636045469e90348063020400980f10cda008c01a818d022212442b68d4f04720fa2012c34100470204009803501ee122c24885d5004619b40268025086a08a416082b900620dbc4c989c513ea4f0c1f440318046004c07b80250102013421a803509160b0415c82290f4219b424885d525d200c41b386cd215e0c4c55e8107093d009604080350026124443d8023017a0f241e886cd0452284468180db00b5008e009808101122bb433680352ff604447af4013804a004c074802301e20b04189812d167202c464a8155044a00c42698b031862557462c401386ce004a087c2ff1eb102c601182df0061004e009802581d2008c14540138792009497a868700260094329808101d200d42458d350d9e1b3408b810f00460f3c217959f0161009634380e9021e008c0128d6d025a387a08bc0e90431043e087802301d24f5c1b78acb05b1043e074836f0d0e344400940e9865a03a400980e905822bb438882a5250a005c20282c1250a00bc8eb86670cc25ce42bd849902560f2c78b4023821e020408b931d0d0e063416091870ade0f241cc80230242598c09681f082430c6cacf836e822f043c01886870242461c011856f022e147c28d8e78822f043c04091870ade06341a681212f9200c4974959b02ce05ac00f824d025a)))) (q (q (ReplayFast.packedGroup 6 0x51bc000d31700020ee492b949302961dcc01a81c7162a0004114804501f20b9410b8aed0ada044c0b58635102900960128047262e011411483af0002495c0808b1503c215b401a812f28564bcc07c80a50226272a023c04d2296011c12a8621075a15ec03181bf030e068c0c08275073a02843bc82bd0069018e0268255075a0c6c16e85b1234e15ec8a586250c46011c012894d2e725cbc3b780350cf20a4468081690ad901360128063013e10cc0348229033a02a40478065009a049c0e29743006a439c27480af0af605b44e582b53052172c0f98133022d02be0049047158a40ba047c0c300d22534114809f00c602bc1b68009006a023c0cc80e9058502be054856d004902a60618069129a067404f8063004a15842b280a900120dbc51f80af05c200d432e808e8153009404f8561018601a44a6822900c600d4047972901aa033408989cb0152068407c408f806a4bb40128127038a023c2f040c380c60242034c03501ba030c9b9848521ce074404f81a7004a15842748063234e002c012801b003e01a404b8b07098660a2061c035037e0744012806301860244047c3cf07a2023a061c03525da027c012842d269e006c2db82410bca425a051c00b00b5027e012806301620242031c3af003e0eb4004814700050096012819d0146534c57683c9004a06a40ce80632dce028c102820d039a068c51f80250352067403196e7040a08340e6806786360022031d2ed004a06740518205041a07340d1820f00ce00d404f8779057a018c2568e850af626ac0044063804a083c0ce8205041a07340df80a303464bb404f8779072600d415e918721da15ec0048063169d027e01281a90146019c01a820f033a06fca698aed03761aeca5a80dd1332121a033c025033a028ca6983d115d900960128aed00ce08a42134067840600961e480d30186019c8c3809f25da507401240d38b62019c0e880d3260604eca38839681a70f2404f80af001257ec1b38067037e074401a83cf042e05b4069941d073a1ddc3bc82bd1d0a55fa069c06703a206fc04f80af00120d9c1e7821702da0f4401a831b230e4bb41c892b50ab20a4c2958529095a254c012c70f004902be1768a3f06de0ccc1464067815e0954004806700020ebc114809f06de030c9048a3e81870ac401a40af80ce00d4158823b1a0200b403380a500020ebc05780d502263d02057c067045208ec6808001075e0c6c0938367038a05b495a83d1084e0e4429584350535019e00083af0b62019c1b3904a80cf0ebc67c876f0b6200d43bc8f3f000208a41a68009085e03f48c380670485027e196879d04ee080a048cc0101070c8400440698b620f441e48083079e4c5c29b81bf03a202d401a808f25da01a2047d41d0e7206a495a82b107c2450c694821680d3007c10d801b0b6e01a442c800906ce023c3c380911772321c61d80732ab9024600d84d721ae01cc130408f8036323c5df816f191101a618980690af60022041c0dd003e02d4141800b230e14dc0d381c3234e0d341a0978d006a016c66b9373173a30dc24290e7049a086c00d8073030a1f543ed88830f92042c26d823f18d6492463a40698096031c46f809a80cb06741d78b150a81015600d80b3099e019402a8b0d00d2002c588406980aa2c341418b130166133c381806907420ee48c7819a80d302cc2678055161a0a0c58986990d8a22c4456878703165a0458587230e850156059845b00aa2c4c7e0869925850156034848f010602cc0d682250bfe133c02a897316222c2c3e881b1014e2c0c5838b51003a3b5a041c0b300d208943c784cf15f61a9c4a48b1312e62c2c2d3822a80d302cc267806588b6053a02cc5d30a8d01361d7818a801301340048083003501361a080092e120a0c0f790988067466444a88c50f1e1574ab340099752309c061801b001230ac0b78afc801300cc026801f184e006c3c7800924ae5e5c57e8173069a46a460c4033984e019400d80c32332224c456804d003e1e3c1d083bd075e30b460d87252ce64e2c34a8ba9184e019400d80c32332225c3e488950fb2089402c804d00122bf40b9855125ca042c50c81ff237600cc0bf4065984e16942dd804d003e01a46164059809a309c02c85a500ca007c034c9731849019661380590b7630b202cc0c30036309c3c78009233e466202ac02f077a007a026c0c3184e006c2de817309e22bf2014c26f1bc500866f1801184de1a1a004c083021208bc02c8c2b0106042409a801109ae130c26a8449088a01344438889111a21f440b800900420164615801109aa130c26b8083026a04242248445009a2234443887d1112205c00481552e525b8c64981070a9a3262010c1210ebe092a004ccbb13d627b408481550a6e15941258cb9163e0dac0af85490442138c3b4802107da4d3c64988b702460974a228055032a064c132885100520022026c0830022135c0848135088a32ec21b815500b230ac02680e70aca32fc65c89b70a5d013602c8c2b0022135c0418109026a111465d843702aa01944db80830022135c0848135088a32ec21b8059185605540328cbf0e4601342be4065805e04944ca85a32691013627084e32f2a32e2010ccb9163e0484b66401180b230ac034802101de0a0c3c880e7024a04d408480df1316177c3c7801102ce019407091671312) (q (ReplayFast.packedGroup 6 0x1e1c2088bab01560d347d392b1027a01b45da929501c208d49b440aba4ae2bb426f801080db2eac019801f15d23e9c0368bbd02ba0dba036d73904d200240368eb0810f08a40f991991122218426b819d004a02940f6813d005621ec576834d287a2ed40428bab0aa24ac2042c1f3265a5b8c1f6949f176501d600e8bbe806700745df80d100b2009c00e8ae903e62ee499780ab03e6466444988ad112a21cc41087d909ae06b42088bad00662ef403a800908820a9c0a080e680eb0eb4017403383e659d401980090af62eaa02cc02700a700d40039186804f009c02c8687003a2ba40f98baf1772007c02980d1177e04b4205878f054201d405a813d036a35d40e995d680b3009c00e8baf08165ce40264027801601345d7401d850601640138085077a00bc5de8283009a25cc02c8ae9175e007401a802703e62ec45dc80d1176e547c4488861010e10aa042c11d043d0166042976100b20214574828307760db41b38bbd016e2ee41b681b706ce0d340f980c509ae584c06740c586da2ef41b3815d175502de5af80c902ba2d5a02cc01f016e2ba40428179177a157414180c5202e1e5c1dd805923c622bc2b482070b7a050c4d4800303ce00aca328511016a4b3c8d1966f14ba1232062cae9177a02dc2ae81f30f1e03cc06883c3031e031205bc283177102161418bb9010a03dc07e8bbd15d215743ac8ae9079202dc00f40fd801200bc1e4812504be0564343812d00f2106a07bc28300a503ce1418053144a2eb2077c367001103b6218823c81cf15440a2874b04020a24284871f12fa11fc4208303103604a205bc00902820d7c05b40e387720022062d72311261f842de94e709e2040c0b840b7a02e01e400140ab874e074a04ac36d00110246196800e8087010c265951f0aba22544b388c51239018603c80908087089411180b2801f003c030804315da1e74b97807880c3003c01794590086018421680790ace357438a871105da519469e83b5006a0a7c9a780e9036652a41c38f6f01b60adc5359237023d024e23c81e8801f00bc007809300c2159c0bc8055031a0ee400f937f0bd602aa007c04315da003c034842d0ace15942758035003660a49a78240801f010c335914d04b22bb401a800f085a159c2b2934f0922122c8b980e93051024e0048061085a159c0ac80451741018657680438866268cc4480430cd6018424581d9007e024c34982f080c3060c21994cf00d213fcbf883e8808b00b401a404182fa405a016d34f01d100ae1398411085a00ac38c80bd00c2078401685db006a116c0d6934f01d202dc04a8044805b01840f0802b0e3201e4184802d04e610b402080cd0ada0314acf8035269e03a4130828b20a63a1c2408f9280c309cc066827300561c640788079061210b42b6806107a23ab4071959f28ca0f3c1a68041060a3ab4245856d017a10b429b80ed01de083411e845921ee039a077c535042e1df42c68a2681db084c29a93eb2426039e07481b3049a384c072c073014d038e09893df0e81018669e83cf0e3203c434e8d0d0caa14d402f813100c100ae13991a7005600bc062842d0ada038c69e90ed2d6e4d840bd8d4e818b195402f81d7039643742b6816b0c69011682986011d0d00ae9d28273085a010429b802b03e200bc0748f6f007a2ef2015c079018a053402293a530a609cc2168035005e4d6c9a7802a818b01e49d29853015204bc139842d082a00d4017934f005609b49ad402b84e64e946fe842d0822010403c82ed1a2e00ac24587bb1bea3c4a015cd17005610dc07290531ede4a9406240e5835e06f2071d14d03b50336003803481472c3405c835b00e6378a03cc03500f2001c051409dacc2350203cd223001201e405883c90e320dbc216803501e24d3c07491150ce60124a0e91d480f3488c0048079006a09cc216934f01d260ca03cd22900021b8c24888d5031a455c08f8dd8806f21243e1803701390136208805a807b07cc06897271771005e03b80790165001e02585670ac210cc29b842d269e03c405e823126e6013400b848b10665c2401e81fb001a2824a3290db000e172a00bc28b002e39dc22884550ba25192026c283009a069c59e828a807b0d34141918f09be08c4b8481a7234e0a8c00f803d009a0e840718361019a2c4c8618b0a81c7006c5888c7318f601cc2618e0a819b006c584919d18d501365da8bbd177e2edc1358ae8807b031c01e80b2809701342b3856108660a0c29b87a3234e0004012801b009603740e8801f044e069c274809721ce5accc14902f0986038c1d38c468097006c14197a124e2049c02a84e92d6660a4071811f099e00f601e809b04d6012a026c561086635741e480cd07720132066c01b074202d414180dd03a2007c11381a709d203349b990e70b465accc14823f032207043f388dd2372038e16b80c681c30f1437688a281bf00b400440db8532414a06cc6a5293e438442f40d584c60242069c3b1005d033610e821b0165030e1dd8008815f0eb400440a986320bbc00440a5804a2842050c01b08b608b40f1821e813f043c80e408f9b263e5a034c31d05e60022032c09107a20f3c4d580db0011018e32a89ab07a6019a02ac0551609013612a804d03ca0024000802505e6446427c404d800209540484001800213d4004914d28ee013409782ee809b) (ReplayFast.packedGroup 6 0x1e0008da2800b00047a24003808a2d2a000c00305da0004013800715d9000e00e8027002a0914000800300d202a416893e71bfa00241dd82530ff2229c3fa884d00360ee400f83ad027a0e8400b801918d2311400284d500ee08743c385c903d6063c80c82b30fc9005e00a82450002000c03480a905a200040138016800b009c00a82450002000c03480a905a24f9c6fe82530ff2229c3fa884d254a00f2000c01d07920014012800906da0f240028025001200d400a8003053610b418d934f0056000446a828a804b0bb403c8038800b0cb41e480350006009c122804d000a02f4016800300120c6c00080370052005421d935711d65b7c1228025021a062c2c2818d0e1e0f9a014c02708de09ec0144025803e0024001831b000200dc00a8055004e4d5c04b946500e6299a002c3d1079e0f2401a8245056a0adc0028001004a018a002c035056e0ad41e883cf079200540018027048a1a7410b803305da001407f836f023e0ce457b8ad480670a6c013800906ce546a00ac003048a0054054801500060914019800100d100ce013801515da116c001824527ce007400382ed077201a46fe82530fea1fe442688a7007a4a94208804d001607242b58d3d221e43b40194007801201e4003401580060f2400a800100ce00e600197e2802b0f3c01a845b003a00e4176836d06ce013405e803721da18d47428015269e3b7a01bd2a5006d00e601393e7003a0f2401a845b0006091400482490536001459f80ff0822399c1f5827b108221147bf884d114e0abc7d782b3206d00de0138f32805b001407f827b1efd008e9399236800f000c12282f2800b008c001c0050006009c1228007005a007400380f1000a002401a8003007200ec097804921925134199941d26ae002401c803b079e01e402682470492009c12280eb007e08ec4e58cf923e203d452e8e771ece065c3f882a5157a0fac279803704f63e3201fc00902a600ee0138245158a189a01cc027048a06ba016c9bd00c22bb2003c003005d001612280050612007400180d5004e09140028dfd05da0c2400e80b104161fd44268035085a4d3c0038719009a0a7c01c80ad06620204a6b802d008e02941898e870e62099a01cc34d004e09147b38245254a116c01c87bb1f2900160138aed003a091401a8027000a001c216802d0689001613980038792000c186807900bd000e1e4805f0792000c01d801d000a00fc01a8027048a0d14025842d005900fe01a8245007e2e8402d8009254a002c1dc80a0807f09c410c81c9044e439a002c003003a011c1e683cb006a60c400280090dc20ad415b81f9077204dc7cb83e101ba0cec4d689ef0236375c03f8597090d00ee2088003004e091400e804d022a00d438a871100160f2c02380cb039200cc0958655056e0ad430f808f026e26b44b4812d004246bc2ca829c8067009c1228f6e800b009c1228f8b1de61af2001c3c9007e0014208803b0006009c12292a5006620e413f80931cee5fc44c04003804e091420d82ff013e09ec0018e611a663ddc02786e11f5500ee3238411048a009c01d824f2d0a1ff44238e7705c6016201fc245306200746fe8027242a1fd43fc884d114e00fa00bc06b00b900160138245000a106c17f809f1ff6398400b8041084605dc58140179a66000c122806525ba1b847d58017009d01962408027048a02745668980800b0014212405f804e2bb202ec08b22a100160028009048a009c01d8dfd242a1fd43fe87f9109a211c453806d00ba09fc0018e5900ca0faa02ec05d048a37f4013805f006700cc0ea405f804e378c122803b07d604fc41c96b3009a1b7c27586550936261c02f8b0502f202240ee907c80bb12441228dfd004e0172036c027007f00f401f806b84fe396201fcd771bf211ec06d403d848a00f413f8ef31cae3fe437082b31f4900f60138de31aee37e413c82b31b6a1b846e24005807e00149e9803311a90016013803f007a36247158ec7000a414a01ec03f007a09c4829403d807e116c1228027007637f412887fd0f72414c245940b007a01ac0028e57278239a45668afe80d739cc8588fb2807f00fc1228027007637f412887fd108e019406b8acd00b101961228dfd004e01bc56698272d66030457f403f80ca00fc82988d50411019601f80330412414a01fc491048a009c01d8dfd04a21ff4423803f00bb122cbf88059b04e5acc0608b00807f414c16f85cd2cc6000c013803d007e05d47fd403f851e02ca01ec0271bf500ce73b97f1050d00a608280ba804f00a4013825a805304e41ab8012804f009c035868700520f244978433007e091401a82e5023227741e78025033206aca3480bf01f201740cf81cf00660194a5a807c8067009c03586870052046421982e513ba0f3c1e480350332461c00480e905ca09141214027869a1a1c0078433000203b48c381fd0271007602c8bb900ea16ec068803300b2007400f8027075e0ee4119402780662ba4013805900ea007c0f984d7003a021c01e806d2e7208ca036cbab177a05741bf403d8066016400f9797177a01b429b803c80db01d457480270066007c0438bad0e4a0f0c0f991991122218444a887d0f0e01b4bcb8085177a2ed4aba86e907da227c3528297006901b603a8ae9004e00cc00f8087175a1c940f99199112a209443e889909ae))) (q (ReplayFast.packedGroup 4 0x1422f83cf07920f4400c8013001a32240fa92ed003a2ee4643801b15de2c345a8919d004a31ba00ecaf30a8a2e6a001c00508be0f2400980270005003e00c800f002500660488013853600460028425025a1a1c013845f08350036002800d0026001c008845f002a0f3c1e8801b15de2d44012932d01d20fb406c805118dd00460088004800f004c0038005004e117c001c42d0005004e02d800d805e001e00680070792003e002800f00232bb4252826e801f14dc219801b000a007425280a30042135c072400d800e006c59c804d18aa5c9c62c4007800a117c04883c9000a10940968687004e106a002c005012a037c00391870e1e0052003c005079209cc077801d012a037c1a685370dc603342168313008a029c0398006800b0014005c053001601348c3800b0dc600a2002c00d15da004c51c86870022003c09c814900ae0012006c00d01861d6407d802b01050036016805b085a08f4022801d003600cc07d90db0c924534108809901c602bc1e6800d1d0e06e4328801915c6008c26f805504fa077c0218164806700b402d842d008a1b8c1a2801c805b1b8c048812d0392384a014c01d025a316458183611bc5008e0118034804f0bb403c4025949200d200cc6b90069005e176944c80030004140401580023d52004c0011e45) (q (ReplayFast.packedGroup 3 0x1c000832d0136001422f80b9002a1574059400380060006003800501a200045768009009a026c03d835d04dd002604884248003001c06880b9000a00040639863003e002404d835d1fd900260038001018e618c00f8537003602e43c780050022034c092808d0166168c1c440018a6e001c06880050012013404d807b06ba10cc38588cd1016000412e845f035d00260488005000e02e403d80710165001e00d80050032003c1e4845f01e2004c26b800725da19ca003c00d0032003c1a683d10792001422f80f1000e004c004854f191d002600d84d7044a00140048af31736095c01880171372323a009c007001e) (ReplayFast.packedGroup 0 0x400180530535000e00580018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38601 : (runProg 6 (evenMask 217) (s38601,get4 s38601 0) p38601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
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
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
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
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h58 h76 h84 h86 h88 h96 h98 h104 h106 h116 h118 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s38601 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R (R Z7659 u58 58) u122 122),(R u1 Z4 1)⟩,⟨(R u15 Z736 15),Z4460,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1800,(R Z5301 u84 84),Z1800,Z1800⟩,⟨Z2475,(R (R Z6855 u58 58) u122 122),Z2475,Z2475⟩⟩,⟨⟨Z165,Z3724,(R (R Z7811 u58 58) u122 122),Z165⟩,⟨(R (R Z992 u24 24) u52 52),(R Z4770 u84 84),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1943,(R (R Z5410 u22 22) u86 86),Z1943,Z1943⟩,⟨(R u49 Z2706 49),(R Z7017 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z353,Z3996,Z353,Z353⟩,⟨Z1305,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1305,Z1305⟩,⟨(R u42 Z2151 42),Z5869,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3068,Z7191,Z3068,Z3068⟩⟩,⟨⟨Z588,(R Z4220 u84 84),Z588,Z588⟩,⟨Z1471,Z5106,Z1471,Z1471⟩,⟨Z2318,(R Z6729 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3260 127),(R Z7354 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R (R (R Z7696 u58 58) u98 98) u122 122),(R u65 Z30 65)⟩,⟨(R u15 Z763 15),Z4582,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1831,(R (R Z5332 u22 22) u86 86),Z1831,Z1831⟩,⟨(R u113 Z2525 113),(R Z6879 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R (R (R Z7842 u58 58) u118 118) u122 122),(R u65 Z221 65)⟩,⟨Z1141,(R (R Z4796 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2015,Z5542,Z2015,Z2015⟩,⟨(R Z2779 u22 22),(R (R Z7052 u58 58) u122 122),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4056 u76 76) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1340 u122 122),(R Z4976 u76 76),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2224,(R (R Z6168 u58 58) u122 122),Z2224,Z2224⟩,⟨(R u63 Z3126 63),(R Z7241 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4264 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,Z5186,Z1500,Z1500⟩,⟨Z2347,Z6756,Z2347,Z2347⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7422 u58 58) u122 122),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R (R Z7741 u98 98) u104 104),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4648,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1894,(R (R Z5351 u22 22) u86 86),Z1894,Z1894⟩,⟨Z2541,Z6919,Z2541,Z2541⟩⟩,⟨⟨(R Z270 u22 22),Z3858,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4864,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2039,Z5593,Z2039,Z2039⟩,⟨(R Z2880 u52 52),(R Z7131 u98 98),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z471,(R Z4108 u76 76),Z471,Z471⟩,⟨Z1387,(R Z5027 u76 76),Z1387,Z1387⟩,⟨Z2247,Z6584,Z2247,Z2247⟩,⟨Z3197,(R Z7270 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z695,(R (R Z4304 u22 22) u86 86),Z695,Z695⟩,⟨(R Z1551 u86 86),(R Z5212 u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2363,Z6781,Z2363,Z2363⟩,⟨Z3378,(R (R Z7485 u58 58) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R (R (R Z7765 u58 58) u98 98) u122 122),(R u65 Z127 65)⟩,⟨Z923,(R Z4733 u76 76),Z923,Z923⟩,⟨Z1927,(R (R Z5385 u22 22) u86 86),Z1927,Z1927⟩,⟨(R u116 Z2678 116),(R (R Z6981 u58 58) u122 122),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z299 u86 86),Z3880,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1273,(R Z4911 u76 76),Z1273,Z1273⟩,⟨Z2083,Z5792,Z2083,Z2083⟩,⟨(R Z2961 u122 122),Z7159,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4168,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1414,(R Z5070 u84 84),Z1414,Z1414⟩,⟨Z2273,(R (R Z6672 u58 58) u122 122),Z2273,Z2273⟩,⟨(R u63 Z3234 63),Z7320,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z715,Z4386,Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5268 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2395 u106 106),(R Z6827 u118 118),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3452,(R (R (R Z7617 u58 58) u104 104) u122 122),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,(R (R Z7666 u58 58) u122 122),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),Z4484,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,(R Z5310 u84 84),Z1813,Z1813⟩,⟨Z2479,(R (R Z6862 u58 58) u122 122),Z2479,Z2479⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3738,(R Z7818 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1038,(R Z4776 u84 84),Z1038,Z1038⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5414 u22 22) u86 86),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2738 113),Z7022,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4016,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1317,(R (R (R Z4946 u22 22) u76 76) u86 86),Z1317,Z1317⟩,⟨(R (R u42 Z2162 42) u58 58),(R (R Z6028 u58 58) u122 122),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R Z3094 u58 58),Z7216,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z618,(R Z4236 u84 84),Z618,Z618⟩,⟨Z1481,Z5118,Z1481,Z1481⟩,⟨Z2328,(R Z6738 u98 98),Z2328,Z2328⟩,⟨(R u63 Z3267 63),(R Z7363 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R Z7714 u104 104),Z35⟩,⟨(R u96 (R u79 Z787 79) 96),Z4600,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1843 u52 52),(R (R Z5337 u22 22) u86 86),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2529 113),Z6889,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R (R (R Z7851 u58 58) u118 118) u122 122),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),Z4814,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2025 u104 104),Z5551,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2826 63),(R Z7075 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4068 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1355,(R Z4983 u76 76),Z1355,Z1355⟩,⟨Z2231,(R (R Z6232 u58 58) u122 122),Z2231,Z2231⟩,⟨(R u127 Z3151 127),(R Z7248 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4276 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1519,Z1519⟩,⟨Z2351,(R Z6762 u118 118),Z2351,Z2351⟩,⟨Z3320,Z7429,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R (R (R Z7747 u58 58) u98 98) u122 122),(R u65 Z69 65)⟩,⟨Z879,Z4688,Z879,Z879⟩,⟨Z1901,(R (R Z5359 u22 22) u86 86),Z1901,Z1901⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6924,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z275,Z3862,Z275,Z275⟩,⟨Z1235,Z4872,Z1235,Z1235⟩,⟨Z2043,Z5753,Z2043,Z2043⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R (R Z7136 u58 58) u98 98) u122 122),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z480,(R Z4124 u84 84),Z480,Z480⟩,⟨(R Z1392 u95 95),(R Z5043 u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2251,(R Z6624 u118 118),Z2251,Z2251⟩,⟨Z3201,(R (R Z7276 u104 104) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z703,(R (R Z4312 u22 22) u86 86),Z703,Z703⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5225 u84 84),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u42 Z2367 42),Z6788,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3395,(R (R Z7577 u58 58) u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3686,(R Z7778 u104 104),Z139⟩,⟨Z941,(R Z4742 u76 76),Z941,Z941⟩,⟨Z1931,(R (R Z5389 u22 22) u86 86),Z1931,Z1931⟩,⟨(R u116 Z2685 116),(R Z6992 u98 98),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u15 Z314 15),Z3884,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1286,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),Z1286,Z1286⟩,⟨(R Z2131 u106 106),Z5807,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),(R (R Z7166 u58 58) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4184,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1424,(R (R Z5076 u22 22) u86 86),Z1424,Z1424⟩,⟨(R Z2289 u106 106),(R (R Z6700 u58 58) u122 122),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3241 63),(R (R Z7331 u58 58) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z719,Z4404,Z719,Z719⟩,⟨(R u42 Z1730 42),(R Z5275 u84 84),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R Z2399 u106 106),Z6835,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3458,(R (R (R Z7632 u58 58) u118 118) u122 122),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R (R (R Z7672 u58 58) u104 104) u122 122),(R u65 Z22 65)⟩,⟨(R u79 Z750 79),Z4504,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1818,(R (R Z5318 u22 22) u86 86),Z1818,Z1818⟩,⟨Z2503,(R (R Z6867 u104 104) u118 118),Z2503,Z2503⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3758,(R (R Z7825 u104 104) u118 118),(R (R Z192 u76 76) u84 84)⟩,⟨Z1063,(R (R Z4786 u22 22) u86 86),Z1063,Z1063⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z5422,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2745 113),(R (R Z7030 u58 58) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z379 u24 24),Z4032,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1326,(R (R (R Z4950 u22 22) u76 76) u86 86),Z1326,Z1326⟩,⟨Z2210,(R (R Z6100 u58 58) u122 122),Z2210,Z2210⟩,⟨(R u116 Z3105 116),(R Z7228 u98 98),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4248 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,Z5160,Z1491,Z1491⟩,⟨Z2338,Z6743,Z2338,Z2338⟩,⟨(R u127 Z3291 127),(R Z7378 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7723,(R u1 Z39 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4616,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u116 Z1854 116),(R (R Z5342 u22 22) u86 86),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2533 113),Z6896,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),Z4820,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2031,Z5556,Z2031,Z2031⟩,⟨(R u127 Z2841 127),Z7102,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4084 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z5013 u76 76),Z1369,Z1369⟩,⟨Z2238,(R (R Z6448 u58 58) u122 122),Z2238,Z2238⟩,⟨(R u127 Z3162 127),(R Z7252 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z679,(R (R Z4284 u22 22) u86 86),Z679,Z679⟩,⟨(R u96 Z1530 96),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u42 Z2355 42),Z6767,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3327,(R (R Z7446 u98 98) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R (R (R Z7752 u98 98) u104 104) u118 118),(R u1 Z91 1)⟩,⟨Z888,Z4704,Z888,Z888⟩,⟨Z1918,(R (R Z5374 u22 22) u86 86),Z1918,Z1918⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6945 u58 58) u122 122),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z286,Z3868,Z286,Z286⟩,⟨Z1259,Z4881,Z1259,Z1259⟩,⟨Z2047,Z5758,Z2047,Z2047⟩,⟨Z2912,Z7146,Z2912,Z2912⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4128 u22 22) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1397,(R Z5052 u76 76),Z1397,Z1397⟩,⟨(R u42 Z2255 42),(R Z6635 u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R Z3224 u118 118) u122 122),(R (R Z7282 u58 58) u122 122),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z707,Z4340,Z707,Z707⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5231 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2378,Z6813,Z2378,Z2378⟩,⟨Z3415,(R (R Z7590 u98 98) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z156,Z3708,(R (R Z7793 u58 58) u122 122),Z156⟩,⟨(R Z965 u84 84),(R Z4751 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1935,(R (R Z5394 u22 22) u86 86),Z1935,Z1935⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z6997 u98 98),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3974 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1290,(R (R Z4928 u76 76) u84 84),Z1290,Z1290⟩,⟨(R u42 Z2137 42),Z5813,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3049 127),Z7177,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z573,(R (R (R Z4191 u22 22) u84 84) u86 86),Z573,Z573⟩,⟨Z1447,(R (R Z5082 u22 22) u86 86),Z1447,Z1447⟩,⟨(R Z2293 u76 76),Z6714,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3249 127),Z7338,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z723,Z4420,Z723,Z723⟩,⟨Z1786,(R Z5282 u84 84),Z1786,Z1786⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6841 u98 98) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3465,(R (R Z7645 u98 98) u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,(R Z7683 u118 118),(R u65 Z26 65)⟩,⟨Z758,Z4568,Z758,Z758⟩,⟨Z1823,(R (R Z5327 u22 22) u86 86),Z1823,Z1823⟩,⟨(R u49 Z2514 49),(R (R Z6873 u58 58) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3762,(R (R (R (R Z7832 u58 58) u104 104) u118 118) u122 122),(R u1 Z199 1)⟩,⟨(R Z1072 u86 86),(R (R Z4791 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1983,Z5517,Z1983,Z1983⟩,⟨Z2767,(R Z7046 u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u88 Z391 88),Z4044,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1336 u122 122),(R Z4970 u76 76),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2217,Z6136,Z2217,Z2217⟩,⟨(R u116 Z3117 116),Z7234,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4256 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1495 u95 95),Z5164,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2342,Z6749,Z2342,Z2342⟩,⟨(R u127 Z3295 127),(R (R Z7391 u58 58) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3598,(R (R Z7734 u98 98) u104 104),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4634,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,(R (R Z5347 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u113 Z2537 113),Z6909,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z258,Z3831,Z258,Z258⟩,⟨Z1167,Z4825,Z1167,Z1167⟩,⟨Z2035,Z5573,Z2035,Z2035⟩,⟨(R u127 Z2850 127),(R Z7121 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4098 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,(R Z5019 u76 76),Z1376,Z1376⟩,⟨(R u42 Z2243 42),(R (R Z6532 u58 58) u122 122),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3166 127),(R Z7258 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,(R (R Z4296 u22 22) u86 86),Z690,Z690⟩,⟨(R u96 Z1538 96),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u42 Z2359 42),Z6774,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3357,(R (R Z7472 u104 104) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R Z7759 u98 98),(R u65 Z116 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4716,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1923,(R (R Z5380 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u113 Z2633 113),(R Z6975 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z295,Z3876,Z295,Z295⟩,⟨Z1264,Z4901,Z1264,Z1264⟩,⟨Z2051,Z5775,Z2051,Z2051⟩,⟨(R u113 Z2953 113),(R Z7154 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4144,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1404,(R Z5063 u84 84),Z1404,Z1404⟩,⟨Z2259,(R (R (R Z6651 u58 58) u104 104) u122 122),Z2259,Z2259⟩,⟨(R (R Z3228 u118 118) u122 122),(R (R (R Z7292 u58 58) u118 118) u122 122),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z711,Z4360,Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5239 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2388,(R Z6822 u104 104),Z2388,Z2388⟩,⟨Z3434,(R (R Z7604 u58 58) u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z161,Z3716,(R (R (R Z7802 u58 58) u104 104) u122 122),Z161⟩,⟨Z972,Z4760,Z972,Z972⟩,⟨Z1939,(R (R Z5405 u22 22) u86 86),Z1939,Z1939⟩,⟨(R u116 (R Z2699 u84 84) 116),Z7011,(R u116 (R Z2699 u84 84) 116),(R u116 (R Z2699 u84 84) 116)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3986 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1296,(R (R Z4935 u76 76) u84 84),Z1296,Z1296⟩,⟨(R u42 Z2143 42),Z5835,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3057 127),Z7184,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z581,(R Z4204 u84 84),Z581,Z581⟩,⟨Z1456,(R (R Z5086 u22 22) u86 86),Z1456,Z1456⟩,⟨Z2301,Z6723,Z2301,Z2301⟩,⟨(R u127 Z3254 127),Z7345,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4440,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1796,(R Z5287 u84 84),Z1796,Z1796⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6846 u98 98) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3491,(R (R Z7650 u98 98) u118 118),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R Z7660 u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z741 15),Z4468,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,(R Z5307 u84 84),Z1808,Z1808⟩,⟨Z2476,(R Z6856 u104 104),Z2476,Z2476⟩⟩,⟨⟨Z167,Z3733,(R Z7813 u118 118),Z167⟩,⟨(R (R Z993 u24 24) u52 52),(R Z4771 u84 84),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z1944,(R (R Z5411 u22 22) u86 86),Z1944,Z1944⟩,⟨(R u49 Z2707 49),(R Z7018 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z354,Z4000,Z354,Z354⟩,⟨(R Z1313 u58 58),(R (R (R Z4942 u22 22) u76 76) u86 86),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u42 Z2154 42),Z5870,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3071,(R Z7195 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z589,(R Z4222 u84 84),Z589,Z589⟩,⟨Z1478,Z5111,Z1478,Z1478⟩,⟨Z2319,(R (R Z6730 u58 58) u122 122),Z2319,Z2319⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7355 u98 98) u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R (R Z7704 u58 58) u122 122),(R u65 Z31 65)⟩,⟨(R u15 Z765 15),Z4584,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1833,(R (R Z5334 u22 22) u86 86),Z1833,Z1833⟩,⟨(R u113 Z2526 113),(R (R Z6880 u58 58) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3774,(R Z7844 u118 118),(R u65 Z225 65)⟩,⟨Z1142,(R (R Z4797 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2016,Z5543,Z2016,Z2016⟩,⟨Z2806,Z7057,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R Z4978 u76 76),Z1341,Z1341⟩,⟨Z2225,Z6212,Z2225,Z2225⟩,⟨(R u63 Z3127 63),Z7243,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4266 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,Z5187,Z1506,Z1506⟩,⟨Z2348,(R Z6757 u104 104),Z2348,Z2348⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7423,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R Z7743 u98 98),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4676,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1896,(R (R Z5353 u22 22) u86 86),Z1896,Z1896⟩,⟨(R u49 Z2547 49),Z6920,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3859,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u88 Z1218 88),Z4865,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2040,Z5608,Z2040,Z2040⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7132 u98 98),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4114 u76 76),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1388 u95 95),(R Z5028 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2248,(R (R Z6599 u58 58) u122 122),Z2248,Z2248⟩,⟨(R Z3198 u58 58),(R (R Z7271 u58 58) u122 122),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z696,(R (R Z4306 u22 22) u86 86),Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5214 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2364,Z6782,Z2364,Z2364⟩,⟨Z3380,(R (R (R Z7488 u58 58) u118 118) u122 122),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R (R (R (R Z7768 u58 58) u98 98) u118 118) u122 122),(R u65 Z128 65)⟩,⟨Z924,(R (R (R Z4735 u22 22) u76 76) u86 86),Z924,Z924⟩,⟨Z1928,(R (R Z5386 u22 22) u86 86),Z1928,Z1928⟩,⟨(R u116 Z2679 116),(R Z6985 u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1282,(R Z4912 u76 76),Z1282,Z1282⟩,⟨(R u42 Z2084 42),Z5793,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3018,(R (R Z7162 u58 58) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4172,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1416 u32 32),(R (R Z5073 u22 22) u86 86),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2274,(R (R Z6687 u58 58) u122 122),Z2274,Z2274⟩,⟨(R u63 Z3235 63),Z7321,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z716,Z4388,Z716,Z716⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5269 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2396 u106 106),(R (R Z6828 u58 58) u122 122),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3454,(R (R Z7622 u58 58) u122 122),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3515,(R Z7668 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z746 79),Z4492,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1814,(R (R Z5313 u22 22) u86 86),Z1814,Z1814⟩,⟨Z2492,(R Z6863 u104 104),Z2492,Z2492⟩⟩,⟨⟨(R Z189 u76 76),Z3739,(R (R Z7821 u104 104) u118 118),(R Z189 u76 76)⟩,⟨(R Z1045 u22 22),(R Z4780 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R Z5415 u22 22) u86 86),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2739 113),(R (R Z7026 u58 58) u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z376 u24 24),Z4018,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1319,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1319,Z1319⟩,⟨Z2189,(R Z6064 u98 98),Z2189,Z2189⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7220 u104 104),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4240 u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1482,Z5129,Z1482,Z1482⟩,⟨Z2329,Z6739,Z2329,Z2329⟩,⟨(R u63 Z3269 63),(R Z7370 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R (R Z7716 u104 104) u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z788 79),Z4604,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1844 u52 52),(R (R Z5338 u22 22) u86 86),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2530 113),(R Z6891 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),Z4816,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),Z5553,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z7081 u58 58) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4072 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R Z4987 u76 76),Z1356,Z1356⟩,⟨Z2235,(R (R Z6291 u58 58) u122 122),Z2235,Z2235⟩,⟨(R u127 Z3152 127),(R Z7249 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,(R (R Z4278 u22 22) u86 86),Z669,Z669⟩,⟨(R Z1525 u22 22),(R (R (R Z5195 u22 22) u84 84) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2352,(R (R Z6763 u58 58) u122 122),Z2352,Z2352⟩,⟨Z3321,(R (R Z7433 u58 58) u122 122),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3642,(R (R Z7748 u98 98) u104 104),(R Z87 u98 98)⟩,⟨(R Z885 u22 22),Z4692,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1905,(R (R Z5360 u22 22) u86 86),Z1905,Z1905⟩,⟨Z2594,(R Z6930 u118 118),Z2594,Z2594⟩⟩,⟨⟨Z277,Z3863,Z277,Z277⟩,⟨Z1236,Z4873,Z1236,Z1236⟩,⟨Z2044,Z5755,Z2044,Z2044⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z7138 u104 104),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z491,(R (R Z4125 u22 22) u86 86),Z491,Z491⟩,⟨(R Z1393 u95 95),(R Z5044 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2252,(R (R Z6627 u58 58) u122 122),Z2252,Z2252⟩,⟨(R Z3203 u58 58),(R (R (R Z7277 u58 58) u104 104) u122 122),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z704,Z4316,Z704,Z704⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5226 u84 84),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2368,(R (R Z6792 u58 58) u122 122),Z2368,Z2368⟩,⟨Z3397,(R Z7581 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3690,(R (R Z7780 u104 104) u118 118),Z141⟩,⟨Z960,(R Z4743 u76 76),Z960,Z960⟩,⟨Z1932,(R (R Z5391 u22 22) u86 86),Z1932,Z1932⟩,⟨(R u116 Z2687 116),(R Z6993 u98 98),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,(R (R Z4923 u76 76) u84 84),Z1287,Z1287⟩,⟨(R Z2133 u106 106),Z5810,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),(R (R Z7169 u58 58) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4188,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1427 96),(R (R Z5078 u22 22) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R Z6711 u58 58) u118 118) u122 122),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3245 63),(R Z7333 u98 98),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z720,Z4405,Z720,Z720⟩,⟨Z1735,(R Z5276 u84 84),Z1735,Z1735⟩,⟨(R Z2400 u106 106),(R (R Z6838 u58 58) u122 122),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3460,(R (R Z7642 u58 58) u122 122),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R (R Z7677 u58 58) u122 122),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),Z4512,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1819,(R (R Z5323 u22 22) u86 86),Z1819,Z1819⟩,⟨(R Z2504 u104 104),(R (R (R Z6868 u58 58) u104 104) u122 122),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3759,(R (R (R Z7826 u58 58) u104 104) u122 122),(R (R Z193 u76 76) u84 84)⟩,⟨Z1064,(R (R Z4787 u22 22) u86 86),Z1064,Z1064⟩,⟨Z1977,Z5427,Z1977,Z1977⟩,⟨(R Z2750 u118 118),(R Z7032 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u88 Z382 88),Z4034,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1328,(R (R (R Z4951 u22 22) u76 76) u86 86),Z1328,Z1328⟩,⟨Z2211,Z6104,Z2211,Z2211⟩,⟨(R u116 Z3106 116),(R Z7231 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4250 u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1492,Z5161,Z1492,Z1492⟩,⟨Z2339,Z6744,Z2339,Z2339⟩,⟨(R u127 Z3292 127),(R (R Z7381 u104 104) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R (R Z7726 u58 58) u122 122),(R u1 Z40 1)⟩,⟨Z811,Z4620,Z811,Z811⟩,⟨(R u116 Z1864 116),(R (R Z5343 u22 22) u86 86),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2534 113),(R (R Z6900 u58 58) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z244,Z3828,Z244,Z244⟩,⟨(R u88 Z1159 88),Z4821,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2032,Z5558,Z2032,Z2032⟩,⟨(R u127 Z2846 127),(R (R Z7106 u58 58) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4086 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R Z5015 u76 76),Z1370,Z1370⟩,⟨Z2240,(R (R Z6489 u58 58) u122 122),Z2240,Z2240⟩,⟨(R u127 Z3163 127),(R Z7253 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z682,(R (R Z4290 u22 22) u86 86),Z682,Z682⟩,⟨Z1532,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1532,Z1532⟩,⟨Z2356,Z6768,Z2356,Z2356⟩,⟨Z3335,(R (R Z7451 u98 98) u118 118),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3652,(R (R (R (R Z7753 u58 58) u98 98) u104 104) u122 122),(R u1 Z92 1)⟩,⟨(R Z889 u22 22),Z4708,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1919,(R (R Z5377 u22 22) u86 86),Z1919,Z1919⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6964 u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z288,Z3873,Z288,Z288⟩,⟨Z1260,Z4897,Z1260,Z1260⟩,⟨Z2048,Z5764,Z2048,Z2048⟩,⟨(R u49 Z2932 49),(R (R Z7151 u58 58) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4132,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1398,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1398,Z1398⟩,⟨(R u42 Z2256 42),(R Z6636 u104 104),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R Z3225 u118 118) u122 122),Z7283,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z708,Z4348,Z708,Z708⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5232 u84 84),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2382,(R (R Z6817 u58 58) u122 122),Z2382,Z2382⟩,⟨Z3420,(R Z7591 u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z158,Z3710,(R (R (R Z7796 u58 58) u118 118) u122 122),Z158⟩,⟨(R Z966 u84 84),(R (R Z4752 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1936,(R (R Z5395 u22 22) u86 86),Z1936,Z1936⟩,⟨(R u116 (R Z2696 u84 84) 116),(R (R Z6999 u98 98) u118 118),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3976 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,(R (R Z4931 u76 76) u84 84),Z1291,Z1291⟩,⟨(R u42 Z2138 42),Z5831,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3050 127),(R Z7178 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z574,(R (R (R Z4192 u22 22) u84 84) u86 86),Z574,Z574⟩,⟨Z1452,(R (R Z5083 u22 22) u86 86),Z1452,Z1452⟩,⟨(R (R Z2294 u76 76) u106 106),Z6719,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3250 127),Z7339,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4424,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1787,(R Z5283 u84 84),Z1787,Z1787⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6842 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3467,(R Z7646 u98 98),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,(R (R Z7684 u58 58) u122 122),(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4572,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1825,(R (R Z5328 u22 22) u86 86),Z1825,Z1825⟩,⟨(R u49 Z2515 49),Z6874,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,Z7833,(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),(R (R Z4793 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1989,Z5518,Z1989,Z1989⟩,⟨(R Z2776 u22 22),Z7047,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u88 Z393 88),Z4048,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1337 u122 122),(R Z4973 u76 76),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2218,Z6140,Z2218,Z2218⟩,⟨(R Z3120 u122 122),(R Z7236 u118 118),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4258 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1496 u95 95),Z5168,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2343,Z6752,Z2343,Z2343⟩,⟨(R u127 Z3296 127),(R (R Z7394 u58 58) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R Z7736 u98 98),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4636,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,(R (R Z5348 u22 22) u86 86),Z1885,Z1885⟩,⟨(R u113 Z2538 113),(R Z6910 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z262,Z3832,Z262,Z262⟩,⟨Z1171,Z4828,Z1171,Z1171⟩,⟨Z2036,Z5577,Z2036,Z2036⟩,⟨(R u127 Z2852 127),Z7123,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4100 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,(R Z5023 u76 76),Z1381,Z1381⟩,⟨(R u42 Z2244 42),(R (R Z6564 u98 98) u118 118),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3175,Z7260,Z3175,Z3175⟩⟩,⟨⟨Z691,(R (R Z4298 u22 22) u86 86),Z691,Z691⟩,⟨(R u96 Z1539 96),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u42 Z2360 42),Z6775,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3359,(R (R (R Z7473 u58 58) u104 104) u122 122),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,(R (R Z7761 u98 98) u118 118),(R u65 Z117 65)⟩,⟨(R Z915 u86 86),Z4720,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1924,(R (R Z5381 u22 22) u86 86),Z1924,Z1924⟩,⟨(R u113 Z2634 113),Z6977,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3877,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1265,(R (R Z4904 u76 76) u84 84),Z1265,Z1265⟩,⟨Z2052,Z5777,Z2052,Z2052⟩,⟨(R u113 Z2955 113),(R (R Z7156 u104 104) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,⟨Z1408,(R Z5064 u84 84),Z1408,Z1408⟩,⟨Z2260,(R (R (R Z6652 u58 58) u104 104) u122 122),Z2260,Z2260⟩,⟨(R (R Z3229 u118 118) u122 122),Z7295,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z712,Z4368,Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5244 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2389,Z6823,Z2389,Z2389⟩,⟨Z3436,(R (R Z7611 u58 58) u122 122),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z162,Z3718,Z7803,Z162⟩,⟨Z973,Z4764,Z973,Z973⟩,⟨Z1940,(R (R Z5406 u22 22) u86 86),Z1940,Z1940⟩,⟨Z2700,Z7012,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3987 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1299,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1299,Z1299⟩,⟨(R u42 Z2145 42),Z5857,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3061 127),(R Z7186 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z585,(R Z4208 u84 84),Z585,Z585⟩,⟨Z1464,(R (R Z5087 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2313,(R Z6724 u104 104),Z2313,Z2313⟩,⟨(R u127 Z3255 127),Z7349,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4448,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1797,(R Z5288 u84 84),Z1797,Z1797⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6847 u58 58) u98 98) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3493,(R (R (R Z7651 u58 58) u98 98) u122 122),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3508,Z7662,(R u1 Z8 1)⟩,⟨(R u79 Z742 79),Z4476,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,(R Z5308 u84 84),Z1809,Z1809⟩,⟨Z2477,Z6858,Z2477,Z2477⟩⟩,⟨⟨Z174,Z3735,(R (R Z7814 u58 58) u122 122),Z174⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4774 u84 84),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1959,(R (R Z5412 u22 22) u86 86),Z1959,Z1959⟩,⟨(R u49 Z2717 49),(R (R Z7020 u104 104) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z357,Z4004,Z357,Z357⟩,⟨Z1315,(R (R (R Z4943 u22 22) u76 76) u86 86),Z1315,Z1315⟩,⟨(R (R u42 Z2157 42) u58 58),Z5872,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R (R Z3092 u52 52) u58 58),(R (R Z7201 u58 58) u122 122),(R (R Z3092 u52 52) u58 58),(R (R Z3092 u52 52) u58 58)⟩⟩,⟨⟨Z590,(R Z4224 u84 84),Z590,Z590⟩,⟨Z1479,Z5112,Z1479,Z1479⟩,⟨Z2326,Z6731,Z2326,Z2326⟩,⟨(R u63 Z3265 63),(R (R Z7360 u98 98) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R (R Z7711 u58 58) u122 122),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),Z4588,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1836,(R (R Z5335 u22 22) u86 86),Z1836,Z1836⟩,⟨(R u113 Z2527 113),(R (R (R Z6883 u58 58) u118 118) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3810,(R (R Z7845 u58 58) u122 122),(R u65 Z226 65)⟩,⟨Z1145,(R (R Z4798 u22 22) u86 86),Z1145,Z1145⟩,⟨Z2019,Z5547,Z2019,Z2019⟩,⟨(R u63 Z2814 63),(R Z7061 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R Z4981 u76 76),Z1343,Z1343⟩,⟨Z2229,Z6216,Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z7244,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4268 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,Z5189,Z1507,Z1507⟩,⟨(R u42 Z2349 42),Z6759,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3317,(R Z7424 u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R Z7744 u98 98),(R u65 Z66 65)⟩,⟨Z864,Z4680,Z864,Z864⟩,⟨Z1899,(R (R Z5354 u22 22) u86 86),Z1899,Z1899⟩,⟨(R u49 Z2548 49),Z6921,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3860,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4866,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2041,Z5623,Z2041,Z2041⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7133 u98 98),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4116 u76 76),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R Z1389 u95 95),(R Z5032 u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2249,(R (R Z6600 u58 58) u122 122),Z2249,Z2249⟩,⟨(R Z3199 u58 58),(R Z7273 u104 104),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z697,(R (R Z4308 u22 22) u86 86),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5222 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u42 Z2365 42),(R Z6783 u98 98),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3392,(R Z7568 u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3683,(R (R Z7775 u58 58) u122 122),(R u65 Z129 65)⟩,⟨Z926,(R Z4737 u76 76),Z926,Z926⟩,⟨Z1929,(R (R Z5387 u22 22) u86 86),Z1929,Z1929⟩,⟨(R u116 Z2681 116),Z6987,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1283,(R Z4917 u76 76),Z1283,Z1283⟩,⟨Z2121,Z5803,Z2121,Z2121⟩,⟨(R u63 Z3019 63),Z7163,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4176,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1420 u32 32),(R (R Z5074 u22 22) u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2276,(R (R Z6688 u58 58) u122 122),Z2276,Z2276⟩,⟨(R u63 Z3237 63),(R Z7325 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z717,Z4392,Z717,Z717⟩,⟨(R u42 Z1723 42),(R Z5273 u84 84),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2397 u106 106),(R Z6832 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3455,(R (R Z7626 u58 58) u122 122),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R Z7669 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),Z4496,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,(R (R Z5314 u22 22) u86 86),Z1815,Z1815⟩,⟨(R Z2501 u104 104),(R Z6864 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R Z190 u84 84),Z3741,(R (R (R Z7822 u58 58) u104 104) u122 122),(R Z190 u84 84)⟩,⟨(R Z1046 u22 22),(R Z4781 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5416 u22 22) u86 86),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2743 113),Z7027,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4020,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1320,(R (R (R Z4948 u22 22) u76 76) u86 86),Z1320,Z1320⟩,⟨Z2191,(R Z6096 u118 118),Z2191,Z2191⟩,⟨(R Z3096 u52 52),Z7222,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4242 u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1483,Z5153,Z1483,Z1483⟩,⟨Z2330,(R Z6741 u104 104),Z2330,Z2330⟩,⟨(R u63 Z3270 63),Z7372,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R (R (R Z7717 u58 58) u104 104) u122 122),(R u1 Z37 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4608,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u116 Z1852 116),(R (R Z5339 u22 22) u86 86),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2531 113),Z6893,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z4817,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),Z5554,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2837 127),(R Z7097 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4076 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,(R Z4989 u76 76),Z1364,Z1364⟩,⟨Z2236,(R (R Z6292 u58 58) u122 122),Z2236,Z2236⟩,⟨(R u127 Z3153 127),(R (R Z7250 u98 98) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,(R (R Z4280 u22 22) u86 86),Z671,Z671⟩,⟨(R u96 Z1527 96),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u42 Z2353 42),Z6764,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3325,(R Z7434 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R (R Z7749 u98 98) u104 104),Z88⟩,⟨(R Z886 u22 22),Z4696,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1906,(R (R Z5361 u22 22) u86 86),Z1906,Z1906⟩,⟨(R u49 Z2610 49),(R (R Z6931 u58 58) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z282,Z3864,Z282,Z282⟩,⟨Z1241,Z4879,Z1241,Z1241⟩,⟨Z2045,Z5756,Z2045,Z2045⟩,⟨(R u116 (R u88 Z2892 88) 116),Z7139,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z502,(R (R Z4126 u22 22) u86 86),Z502,Z502⟩,⟨Z1394,(R Z5045 u76 76),Z1394,Z1394⟩,⟨(R u42 Z2253 42),(R (R Z6628 u58 58) u122 122),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3213,Z7278,Z3213,Z3213⟩⟩,⟨⟨Z705,Z4320,Z705,Z705⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5227 u84 84),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2376,Z6806,Z2376,Z2376⟩,⟨Z3399,Z7583,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z146,Z3691,(R (R (R Z7781 u58 58) u104 104) u122 122),Z146⟩,⟨Z961,(R Z4747 u76 76),Z961,Z961⟩,⟨Z1933,(R (R Z5392 u22 22) u86 86),Z1933,Z1933⟩,⟨(R u116 Z2690 116),(R (R Z6994 u98 98) u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3886,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,(R (R Z4924 u76 76) u84 84),Z1288,Z1288⟩,⟨(R Z2134 u106 106),Z5811,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),(R (R (R Z7172 u58 58) u118 118) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4189 u22 22) u84 84) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u96 Z1433 96),(R (R Z5079 u22 22) u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R (R Z6712 u58 58) u118 118) u122 122),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3247 63),Z7335,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z721,Z4407,Z721,Z721⟩,⟨Z1765,(R Z5277 u84 84),Z1765,Z1765⟩,⟨Z2401,(R Z6839 u98 98),Z2401,Z2401⟩,⟨Z3462,(R Z7643 u98 98),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,(R Z7680 u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z4556,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1820,(R (R Z5324 u22 22) u86 86),Z1820,Z1820⟩,⟨(R Z2505 u104 104),Z6869,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨Z194,Z3760,(R (R Z7828 u104 104) u118 118),Z194⟩,⟨(R Z1070 u86 86),(R (R Z4789 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1978,Z5464,Z1978,Z1978⟩,⟨Z2755,(R (R (R Z7036 u58 58) u118 118) u122 122),Z2755,Z2755⟩⟩,⟨⟨(R u88 Z385 88),Z4036,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1331,(R Z4966 u76 76),Z1331,Z1331⟩,⟨Z2212,Z6108,Z2212,Z2212⟩,⟨(R u116 Z3114 116),Z7232,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4252 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1493,Z5162,Z1493,Z1493⟩,⟨Z2340,(R (R Z6747 u58 58) u122 122),Z2340,Z2340⟩,⟨(R u127 Z3293 127),(R (R (R Z7382 u58 58) u104 104) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R (R Z7729 u58 58) u122 122),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4628,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5344 u22 22) u86 86),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2535 113),Z6905,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R u88 Z1161 88),Z4822,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2033,Z5562,Z2033,Z2033⟩,⟨(R u127 Z2847 127),(R Z7111 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4088 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,(R Z5017 u76 76),Z1371,Z1371⟩,⟨Z2241,(R (R Z6491 u58 58) u122 122),Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R (R Z7255 u98 98) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,(R (R Z4292 u22 22) u86 86),Z688,Z688⟩,⟨Z1533,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1533,Z1533⟩,⟨Z2357,(R Z6769 u98 98),Z2357,Z2357⟩,⟨Z3341,(R (R (R Z7452 u58 58) u98 98) u122 122),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R Z7754 u98 98),(R u1 Z104 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z4712,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1920,(R (R Z5378 u22 22) u86 86),Z1920,Z1920⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6970 u58 58) u122 122),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨Z1261,Z4898,Z1261,Z1261⟩,⟨Z2049,Z5765,Z2049,Z2049⟩,⟨(R Z2935 u58 58),(R Z7152 u104 104),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4136,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1402,(R Z5059 u84 84),Z1402,Z1402⟩,⟨(R u42 Z2257 42),(R (R Z6648 u104 104) u118 118),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R Z3226 u122 122),(R (R Z7286 u58 58) u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z709,Z4352,Z709,Z709⟩,⟨Z1659,(R Z5234 u84 84),Z1659,Z1659⟩,⟨Z2383,(R Z6819 u98 98),Z2383,Z2383⟩,⟨Z3432,(R (R (R Z7596 u58 58) u98 98) u122 122),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z159,Z3713,(R Z7798 u104 104),Z159⟩,⟨(R Z967 u84 84),Z4754,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,(R (R Z5396 u22 22) u86 86),Z1937,Z1937⟩,⟨(R u116 (R Z2697 u84 84) 116),(R (R (R Z7000 u58 58) u98 98) u122 122),(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩⟩,⟨⟨(R u79 Z340 79),Z3980,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1293,(R (R Z4933 u76 76) u84 84),Z1293,Z1293⟩,⟨(R u42 Z2140 42),Z5832,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3051 127),(R Z7181 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z579,(R Z4196 u84 84),Z579,Z579⟩,⟨Z1454,(R (R Z5084 u22 22) u86 86),Z1454,Z1454⟩,⟨Z2295,Z6720,Z2295,Z2295⟩,⟨(R u127 Z3251 127),(R Z7341 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4432,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1788,(R Z5284 u84 84),Z1788,Z1788⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6843 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3488,(R Z7647 u98 98),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3557,(R (R (R Z7687 u58 58) u118 118) u122 122),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),Z4574,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1827,(R (R Z5330 u22 22) u86 86),Z1827,Z1827⟩,⟨(R u49 Z2518 49),(R Z6876 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3764,(R (R Z7836 u58 58) u122 122),(R u1 Z201 1)⟩,⟨Z1075,(R (R Z4794 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2001,Z5523,Z2001,Z2001⟩,⟨(R Z2777 u22 22),Z7048,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4052 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1338 u122 122),(R Z4974 u76 76),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2219,(R (R Z6165 u58 58) u122 122),Z2219,Z2219⟩,⟨Z3124,(R (R Z7237 u58 58) u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4260 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1497 u95 95),Z5169,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2344,Z6753,Z2344,Z2344⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R (R Z7397 u58 58) u118 118) u122 122),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R (R Z7739 u98 98) u118 118),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4640,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1886,(R (R Z5349 u22 22) u86 86),Z1886,Z1886⟩,⟨(R u113 Z2539 113),(R Z6915 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3837,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1181 u95 95),Z4859,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2037,Z5581,Z2037,Z2037⟩,⟨Z2855,(R (R Z7127 u58 58) u122 122),Z2855,Z2855⟩⟩,⟨⟨Z459,(R Z4104 u76 76),Z459,Z459⟩,⟨Z1382,(R Z5024 u76 76),Z1382,Z1382⟩,⟨(R u42 Z2245 42),(R (R (R Z6567 u58 58) u98 98) u122 122),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3177,(R (R Z7264 u58 58) u122 122),Z3177,Z3177⟩⟩,⟨⟨Z693,(R (R Z4300 u22 22) u86 86),Z693,Z693⟩,⟨(R u96 Z1542 96),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u42 Z2361 42),(R Z6777 u118 118),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3372,(R (R Z7478 u58 58) u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,(R (R (R Z7762 u58 58) u98 98) u122 122),(R u65 Z118 65)⟩,⟨Z917,Z4724,Z917,Z917⟩,⟨Z1925,(R (R Z5382 u22 22) u86 86),Z1925,Z1925⟩,⟨(R u113 Z2635 113),Z6978,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3878,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1267,(R (R (R Z4905 u22 22) u76 76) u86 86),Z1267,Z1267⟩,⟨Z2053,Z5783,Z2053,Z2053⟩,⟨(R u113 Z2956 113),(R (R (R Z7157 u58 58) u104 104) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4156,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1409,(R Z5065 u84 84),Z1409,Z1409⟩,⟨Z2261,(R (R Z6669 u58 58) u122 122),Z2261,Z2261⟩,⟨(R u63 Z3232 63),Z7296,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z713,Z4372,Z713,Z713⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5245 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2390,Z6824,Z2390,Z2390⟩,⟨Z3437,(R Z7613 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z163,Z3719,(R (R Z7807 u58 58) u122 122),Z163⟩,⟨Z978,Z4765,Z978,Z978⟩,⟨Z1941,(R (R Z5408 u22 22) u86 86),Z1941,Z1941⟩,⟨(R u49 Z2701 49),(R Z7014 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3988 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1300,(R (R (R Z4938 u22 22) u76 76) u86 86),Z1300,Z1300⟩,⟨(R u42 Z2147 42),Z5858,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3062 127),(R (R Z7187 u58 58) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z586,(R Z4214 u84 84),Z586,Z586⟩,⟨Z1465,Z5093,Z1465,Z1465⟩,⟨Z2316,Z6726,Z2316,Z2316⟩,⟨(R u127 Z3257 127),(R Z7351 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4452,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1798,(R Z5289 u84 84),Z1798,Z1798⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6849 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3495,(R Z7653 u104 104),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3510,(R Z7665 u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z743 79),Z4480,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,(R Z5309 u84 84),Z1812,Z1812⟩,⟨Z2478,(R Z6861 u118 118),Z2478,Z2478⟩⟩,⟨⟨Z180,Z3737,(R (R (R Z7817 u58 58) u118 118) u122 122),Z180⟩,⟨Z1023,(R Z4775 u84 84),Z1023,Z1023⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R Z5413 u22 22) u86 86),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2719 49),(R (R (R Z7021 u58 58) u104 104) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z366,Z4010,Z366,Z366⟩,⟨Z1316,(R (R (R Z4944 u22 22) u76 76) u86 86),Z1316,Z1316⟩,⟨(R (R u42 Z2159 42) u58 58),(R (R Z6027 u58 58) u122 122),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R (R Z3093 u52 52) u58 58),Z7215,(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨Z591,(R Z4234 u84 84),Z591,Z591⟩,⟨Z1480,Z5117,Z1480,Z1480⟩,⟨Z2327,Z6737,Z2327,Z2327⟩,⟨(R u63 Z3266 63),(R (R (R Z7361 u58 58) u98 98) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R Z7713 u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4592,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1840,(R (R Z5336 u22 22) u86 86),Z1840,Z1840⟩,⟨(R u113 Z2528 113),Z6884,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R (R (R Z7848 u58 58) u118 118) u122 122),(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),Z4813,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2024 u104 104),Z5548,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z7067 u58 58) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4064 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1350,(R Z4982 u76 76),Z1350,Z1350⟩,⟨Z2230,(R (R Z6231 u58 58) u122 122),Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R (R Z7247 u58 58) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4274 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1510,Z1510⟩,⟨Z2350,Z6760,Z2350,Z2350⟩,⟨Z3318,(R Z7427 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R (R Z7746 u98 98) u118 118),(R u65 Z67 65)⟩,⟨Z878,Z4684,Z878,Z878⟩,⟨Z1900,(R (R Z5355 u22 22) u86 86),Z1900,Z1900⟩,⟨(R u49 Z2551 49),(R Z6922 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3861,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4868,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2042,Z5679,Z2042,Z2042⟩,⟨(R Z2883 u24 24),(R (R Z7135 u98 98) u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4120 u76 76),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R Z1390 u95 95),(R Z5033 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2250,(R Z6604 u104 104),Z2250,Z2250⟩,⟨(R Z3200 u58 58),(R Z7274 u104 104),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z702,(R (R Z4310 u22 22) u86 86),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5223 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u42 Z2366 42),(R Z6786 u104 104),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3394,(R Z7571 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R Z7777 u104 104),(R u65 Z130 65)⟩,⟨Z940,(R Z4738 u76 76),Z940,Z940⟩,⟨Z1930,(R (R Z5388 u22 22) u86 86),Z1930,Z1930⟩,⟨(R u116 Z2684 116),(R (R Z6991 u58 58) u122 122),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1285,(R Z4918 u76 76),Z1285,Z1285⟩,⟨(R Z2130 u106 106),Z5805,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3023 63),(R Z7165 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4180,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1421 96),(R (R Z5075 u22 22) u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2285,(R (R Z6699 u58 58) u122 122),Z2285,Z2285⟩,⟨(R u63 Z3238 63),(R Z7330 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,Z4400,Z718,Z718⟩,⟨(R u42 Z1729 42),(R Z5274 u84 84),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2398,Z6834,Z2398,Z2398⟩,⟨Z3456,(R (R Z7629 u58 58) u122 122),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R (R Z7671 u104 104) u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),Z4500,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R (R Z5317 u22 22) u86 86),Z1817,Z1817⟩,⟨(R Z2502 u104 104),(R Z6865 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3756,(R Z7823 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1048 u22 22),(R (R Z4785 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R Z5417 u22 22) u86 86),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2744 113),(R Z7029 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z378 u24 24),Z4028,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1325,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1325,Z1325⟩,⟨Z2197,(R (R Z6099 u58 58) u122 122),Z2197,Z2197⟩,⟨(R (R Z3097 u52 52) u58 58),(R (R Z7226 u58 58) u122 122),(R (R Z3097 u52 52) u58 58),(R (R Z3097 u52 52) u58 58)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4244 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,Z5155,Z1490,Z1490⟩,⟨Z2331,Z6742,Z2331,Z2331⟩,⟨(R u63 Z3272 63),(R Z7375 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R (R Z7722 u58 58) u122 122),(R u1 Z38 1)⟩,⟨(R u79 Z793 79),Z4612,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1853,(R (R Z5340 u22 22) u86 86),Z1853,Z1853⟩,⟨(R u113 Z2532 113),(R Z6894 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3826,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),Z4818,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2029,Z5555,Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R Z7100 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4082 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R Z5012 u76 76),Z1366,Z1366⟩,⟨Z2237,(R (R Z6348 u58 58) u122 122),Z2237,Z2237⟩,⟨(R u127 Z3154 127),(R Z7251 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z676,(R (R Z4282 u22 22) u86 86),Z676,Z676⟩,⟨(R u96 Z1529 96),(R (R (R Z5198 u22 22) u84 84) u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u42 Z2354 42),Z6766,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3326,(R (R Z7443 u58 58) u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R (R Z7750 u98 98) u104 104),(R u1 Z90 1)⟩,⟨(R Z887 u22 22),Z4700,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1907,(R (R Z5373 u22 22) u86 86),Z1907,Z1907⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6939 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z284,Z3866,Z284,Z284⟩,⟨Z1242,Z4880,Z1242,Z1242⟩,⟨Z2046,Z5757,Z2046,Z2046⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R Z7144 u58 58) u122 122),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4127 u22 22) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1396,(R Z5051 u76 76),Z1396,Z1396⟩,⟨(R u42 Z2254 42),(R Z6632 u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3219,Z7279,Z3219,Z3219⟩⟩,⟨⟨Z706,Z4336,Z706,Z706⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5230 u84 84),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2377,(R Z6811 u104 104),Z2377,Z2377⟩,⟨Z3412,(R (R Z7587 u58 58) u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z152,Z3707,(R (R Z7786 u58 58) u122 122),Z152⟩,⟨(R Z964 u84 84),(R Z4748 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,(R (R Z5393 u22 22) u86 86),Z1934,Z1934⟩,⟨(R u116 Z2694 116),(R Z6996 u98 98),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3911 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1289,(R (R Z4927 u76 76) u84 84),Z1289,Z1289⟩,⟨Z2135,Z5812,Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z7176,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z569,(R (R (R Z4190 u22 22) u84 84) u86 86),Z569,Z569⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5080 u22 22) u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6713,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3248 127),(R Z7336 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z722,Z4408,Z722,Z722⟩,⟨Z1770,(R Z5281 u84 84),Z1770,Z1770⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6840 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3463,(R Z7644 u98 98),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R (R Z7681 u58 58) u122 122),(R u65 Z25 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4560,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1822,(R (R Z5326 u22 22) u86 86),Z1822,Z1822⟩,⟨(R u49 Z2510 49),Z6870,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,(R (R (R Z7829 u58 58) u104 104) u122 122),(R u1 Z195 1)⟩,⟨(R Z1071 u86 86),(R (R Z4790 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1980,Z5511,Z1980,Z1980⟩,⟨Z2764,(R Z7043 u98 98),Z2764,Z2764⟩⟩,⟨⟨Z390,Z4040,Z390,Z390⟩,⟨Z1335,(R Z4969 u76 76),Z1335,Z1335⟩,⟨Z2214,Z6112,Z2214,Z2214⟩,⟨(R u116 Z3115 116),Z7233,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4254 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1494 u95 95),Z5163,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2341,Z6748,Z2341,Z2341⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7387 u58 58) u122 122),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R (R (R Z7732 u58 58) u118 118) u122 122),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4632,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R (R Z5346 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u113 Z2536 113),(R Z6907 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z249,Z3830,Z249,Z249⟩,⟨(R u88 Z1162 88),Z4823,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2034,Z5563,Z2034,Z2034⟩,⟨(R u127 Z2849 127),(R (R Z7117 u58 58) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4092 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,(R Z5018 u76 76),Z1375,Z1375⟩,⟨Z2242,(R (R Z6492 u58 58) u122 122),Z2242,Z2242⟩,⟨(R u127 Z3165 127),(R (R (R Z7256 u58 58) u98 98) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,(R (R Z4294 u22 22) u86 86),Z689,Z689⟩,⟨Z1536,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1536,Z1536⟩,⟨Z2358,(R Z6772 u104 104),Z2358,Z2358⟩,⟨Z3352,(R Z7469 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3660,(R (R (R Z7758 u58 58) u98 98) u122 122),(R u65 Z115 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4714,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1922,(R (R Z5379 u22 22) u86 86),Z1922,Z1922⟩,⟨(R u113 Z2632 113),(R Z6972 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3875,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1262,Z4899,Z1262,Z1262⟩,⟨Z2050,Z5774,Z2050,Z2050⟩,⟨(R u113 Z2952 113),(R Z7153 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4140,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1403,(R Z5060 u84 84),Z1403,Z1403⟩,⟨(R u42 Z2258 42),(R (R (R Z6649 u58 58) u104 104) u122 122),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3227 u118 118),(R (R Z7289 u58 58) u122 122),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z710,Z4356,Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5237 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2384,Z6820,Z2384,Z2384⟩,⟨Z3433,(R Z7598 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z160,Z3715,(R (R Z7801 u104 104) u118 118),Z160⟩,⟨Z969,Z4758,Z969,Z969⟩,⟨Z1938,(R (R Z5404 u22 22) u86 86),Z1938,Z1938⟩,⟨(R u116 (R Z2698 u84 84) 116),(R Z7009 u104 104),(R u116 (R Z2698 u84 84) 116),(R u116 (R Z2698 u84 84) 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3982 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1294,(R (R Z4934 u76 76) u84 84),Z1294,Z1294⟩,⟨(R u42 Z2141 42),Z5833,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3056 127),Z7183,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z580,(R Z4200 u84 84),Z580,Z580⟩,⟨Z1455,(R (R Z5085 u22 22) u86 86),Z1455,Z1455⟩,⟨Z2300,(R Z6721 u98 98),Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R (R Z7342 u58 58) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4436,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1789,(R Z5286 u84 84),Z1789,Z1789⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6844 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3489,(R Z7648 u98 98),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3561,(R (R Z7690 u98 98) u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z762 15),Z4576,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1829,(R (R Z5331 u22 22) u86 86),Z1829,Z1829⟩,⟨(R u49 Z2524 49),(R (R Z6877 u58 58) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3765,(R (R Z7839 u58 58) u122 122),(R u1 Z213 1)⟩,⟨Z1129,(R (R Z4795 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2002,Z5528,Z2002,Z2002⟩,⟨(R Z2778 u22 22),Z7049,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4054 u76 76) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1339 u122 122),(R Z4975 u76 76),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2223,(R (R Z6167 u58 58) u122 122),Z2223,Z2223⟩,⟨(R u63 Z3125 63),Z7240,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4262 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1499 u95 95),Z5183,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2345,(R Z6754 u98 98),Z2345,Z2345⟩,⟨(R u127 Z3298 127),Z7412,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R (R (R Z7740 u58 58) u98 98) u122 122),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4644,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1893,(R (R Z5350 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u113 Z2540 113),(R (R Z6916 u58 58) u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z269,Z3854,Z269,Z269⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4860,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2038,Z5583,Z2038,Z2038⟩,⟨Z2859,(R (R Z7130 u98 98) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z465,(R Z4106 u76 76),Z465,Z465⟩,⟨Z1383,(R Z5025 u76 76),Z1383,Z1383⟩,⟨(R u42 Z2246 42),(R (R (R Z6568 u58 58) u98 98) u122 122),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3192,Z7267,Z3192,Z3192⟩⟩,⟨⟨Z694,(R (R Z4302 u22 22) u86 86),Z694,Z694⟩,⟨Z1545,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1545,Z1545⟩,⟨Z2362,(R (R Z6778 u58 58) u122 122),Z2362,Z2362⟩,⟨Z3375,(R (R Z7482 u58 58) u122 122),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R (R Z7764 u98 98) u118 118),(R u65 Z126 65)⟩,⟨Z922,Z4728,Z922,Z922⟩,⟨Z1926,(R (R Z5384 u22 22) u86 86),Z1926,Z1926⟩,⟨(R u113 Z2636 113),(R Z6980 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3879,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1268,(R Z4907 u76 76),Z1268,Z1268⟩,⟨Z2056,Z5784,Z2056,Z2056⟩,⟨(R u113 Z2958 113),Z7158,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4160,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1410,(R Z5069 u84 84),Z1410,Z1410⟩,⟨Z2262,(R (R Z6671 u58 58) u122 122),Z2262,Z2262⟩,⟨(R u63 Z3233 63),(R Z7300 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z714,Z4376,Z714,Z714⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5248 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2394,Z6825,Z2394,Z2394⟩,⟨Z3439,(R (R Z7616 u104 104) u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z164,Z3722,(R Z7810 u118 118),Z164⟩,⟨Z984,(R (R (R Z4768 u22 22) u84 84) u86 86),Z984,Z984⟩,⟨Z1942,(R (R Z5409 u22 22) u86 86),Z1942,Z1942⟩,⟨(R u49 Z2705 49),(R (R Z7015 u58 58) u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z349,Z3992,Z349,Z349⟩,⟨Z1302,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1302,Z1302⟩,⟨(R u42 Z2149 42),Z5865,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3063 127),Z7190,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z587,(R Z4218 u84 84),Z587,Z587⟩,⟨Z1470,Z5105,Z1470,Z1470⟩,⟨Z2317,Z6727,Z2317,Z2317⟩,⟨(R u127 Z3258 127),(R (R Z7352 u58 58) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4456,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1799,(R Z5291 u84 84),Z1799,Z1799⟩,⟨Z2454,Z6851,Z2454,Z2454⟩,⟨Z3496,Z7655,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38601 ok38601)

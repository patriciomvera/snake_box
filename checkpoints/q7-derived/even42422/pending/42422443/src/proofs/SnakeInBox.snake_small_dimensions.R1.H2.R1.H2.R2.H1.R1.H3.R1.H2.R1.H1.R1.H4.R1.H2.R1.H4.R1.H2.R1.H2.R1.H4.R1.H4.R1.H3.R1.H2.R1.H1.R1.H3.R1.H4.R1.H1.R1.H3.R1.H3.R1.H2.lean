import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s32474 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227987) (lf 91266713255974) (lf 90117)) (node (lf 88859811120685952419553314) (lf 138546787188752) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197523471) (lf 8043744299713359953998) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991998988336) (lf 6936642379230459625480) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9195012228) (lf 10938941456) (lf 882808885621522488) (lf 9195012228)) (node (lf 1433647) (lf 131948912115736) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 891817738975625228) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 9002902895471056437256) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 981891932828155950) (lf 1044943972449714246) (lf 14161207443)) (node (lf 3825541145) (lf 9297942731852075089960) (lf 3825541145) (lf 3825541145)) (node (lf 8389304349) (lf 882810541465698342) (lf 8389304349) (lf 8389304349)) (node (lf 2105567) (lf 7748542315054057996300) (lf 2105567) (lf 2105567))) (node (node (lf 1946329101) (lf 85763786211344) (lf 1946329101) (lf 1946329101)) (node (lf 56630687899719) (lf 1135002771931070510) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 936856487451033668) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 8560226080294565445652) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3490145) (lf 108856349229104) (lf 1335435)) (node (lf 1384489) (lf 1080987063388209168) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 9298167939321234718810) (lf 1712209) (lf 1712209)) (node (lf 7986896947) (lf 1044909887320260616) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624270987) (lf 136350381572112) (lf 108858899480632) (lf 13624270987)) (node (lf 3288719377) (lf 6420223628153316507676) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 81370236092436) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125199416) (lf 6567707499954620760076) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14295408787) (lf 954870335869190202) (lf 1098993765584830546) (lf 14295408787)) (node (lf 138001260044443) (lf 954855485617012776) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564843680) (lf 105015306240048) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1056889) (lf 882786895388770324) (lf 1056889) (lf 1056889))) (node (node (lf 270359) (lf 85766739034128) (lf 270359) (lf 270359)) (node (lf 44535120453701) (lf 7822257256844736544822) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803301) (lf 1044943972181205062) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359023) (lf 107756703318052) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 1098986069003108400) (lf 13221568645)) (node (lf 57727112224777) (lf 819747494782369816) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192777) (lf 860280996443275272) (lf 62128917192777) (lf 62128917192777)) (node (lf 66528306045013) (lf 945830694041813000) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11745222795) (lf 136352529055768) (lf 8560172059089269456956) (lf 11745222795)) (node (lf 16308986035) (lf 8855220867485170778140) (lf 16308986035) (lf 16308986035)) (node (lf 16644833492) (lf 945837291984273428) (lf 16644833492) (lf 16644833492)) (node (lf 16980599019) (lf 936825693676011532) (lf 16980599019) (lf 16980599019))) (node (node (lf 963870385950048390) (lf 136352529055816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2072765) (lf 9150539916047970631720) (lf 2072765) (lf 2072765)) (node (lf 1990891) (lf 882810542271004722) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 1098959680723877908) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 1008898681950502928) (lf 1237135) (lf 1237135)) (node (lf 6107521035) (lf 1080966172667084858) (lf 6107521035) (lf 6107521035)) (node (lf 16040943787) (lf 114356457824336) (lf 16040943787) (lf 16040943787)) (node (lf 3506491) (lf 7248216100) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 134148204101680) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 1080959575597105176) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438002440724053245970) (lf 105012488142856) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114389) (lf 7231970428395444469768) (lf 16712114389) (lf 16712114389))) (node (node (lf 82209907429028706310520840) (lf 878304193193394216) (lf 7748569367438147846212) (lf 82209907429028706310520840)) (node (lf 65424633258023) (lf 1134992876326420508) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389402715) (lf 108864469516324) (lf 8389402715) (lf 8389402715)) (node (lf 1153060609606975676) (lf 891789696731381772) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6107389979) (lf 1135023667417153620) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 819750794525327406) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 127556167467064) (lf 16443580645) (lf 16443580645)) (node (lf 3227925) (lf 846758101054357524) (lf 3227925) (lf 3227925))) (node (node (lf 303139) (lf 954863182198259728) (lf 303139) (lf 303139)) (node (lf 5033730061) (lf 1080980466318344264) (lf 5033730061) (lf 5033730061)) (node (lf 16175194319) (lf 6124949611188743929864) (lf 16175194319) (lf 16175194319)) (node (lf 3227975) (lf 936859778536783908) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 945847188461338662) (lf 155659)) (node (lf 96218610196615) (lf 1080977167783411728) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967755) (lf 9298276019115222040654) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419314385) (lf 7674512142180183867400) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11275411588) (lf 107214061027344) (lf 1098981670956531768) (lf 11275411588)) (node (lf 11142049619144025096206) (lf 1135020364117164056) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 7852433429) (lf 936853735249412108) (lf 7852433429) (lf 7852433429)) (node (lf 16577781943) (lf 9002920909869565952008) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 8560235117180634153034) (lf 7748434236364146507923)) (node (lf 11511308765289750265880) (lf 7896026211044618059816) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 794719) (lf 1044940128051331110) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 7748569336651822268428) (lf 2056383) (lf 2056383))) (node (node (lf 103914386186389) (lf 4832034832) (lf 103914386186389) (lf 103914386186389)) (node (lf 98530627489893313900199942) (lf 8855392014166615818286) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 1044942878508122180) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 9002956945263654748180) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3195235) (lf 7248216112) (lf 872488965)) (node (lf 57727112241189) (lf 1135043453861691408) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465169) (lf 9298276037806919712880) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 747672308692598792) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 107213658325016) (lf 1098989367538040888) (lf 1155085)) (node (lf 7583703081) (lf 7600815248872875294748) (lf 7583703081) (lf 7583703081)) (node (lf 16577650899) (lf 105013292957716) (lf 16577650899) (lf 16577650899)) (node (lf 17249018101) (lf 7305577262904345001996) (lf 17249018101) (lf 17249018101))) (node (node (lf 14295408773) (lf 1080971125435793466) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150619963546) (lf 1080956277062434856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 107758515421232) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 1044916484390027284) (lf 17249050873) (lf 17249050873))) (node (node (lf 221199) (lf 1008892084880637968) (lf 221199) (lf 221199)) (node (lf 44535120453641) (lf 1116992771199664182) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621465828) (lf 1098987168514957382) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162419) (lf 115454224236580) (lf 3162419) (lf 3162419)))) (node (node (node (lf 882786900221427845) (lf 3506545) (lf 1044943972181000240) (lf 882786900221427845)) (node (lf 57728185999369) (lf 954855485616750616) (lf 57728185999369) (lf 57728185999369)) (node (lf 101553901350691461298454544) (lf 105012487716872) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13724918087124272316500) (lf 7231925392399170682888) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892968591) (lf 878304192388087836) (lf 945859283089244220) (lf 13892968591)) (node (lf 16443220147) (lf 7822239228152575868956) (lf 16443220147) (lf 16443220147)) (node (lf 67626072694811) (lf 81371108990996) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315707) (lf 1098955282677268492) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 963883583041880142) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 8855401018067335692328) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 936846585403932722) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260681) (lf 891794094777892884) (lf 3260681) (lf 3260681))) (node (node (lf 2214830105) (lf 819750793317302288) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 8265123232001670463546) (lf 120410416439435) (lf 120410416439435)) (node (lf 1126030764498567338) (lf 1044950569250971730) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440961) (lf 936852081955274788) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3187075) (lf 9002893911361545863218) (lf 1122313)) (node (lf 12550758539) (lf 100060390408216) (lf 12550758539) (lf 12550758539)) (node (lf 133605092925651) (lf 860268902083624972) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443547861) (lf 7305793433487435923464) (lf 16443547861) (lf 16443547861))) (node (node (lf 1204243) (lf 963877533915988008) (lf 945863681135755332) (lf 1204243)) (node (lf 135801968418983) (lf 9298140883638609985564) (lf 135801968418983) (lf 135801968418983)) (node (lf 6107602973) (lf 114355585286180) (lf 6107602973) (lf 6107602973)) (node (lf 140754468896956) (lf 76973062160396) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14698127515) (lf 1117010368419266646) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 9297978763947629002798) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 134153237332024) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 7748515297854340235284) (lf 3375385) (lf 3375385))) (node (node (lf 1368227) (lf 1135007169977434128) (lf 1368227) (lf 1368227)) (node (lf 663621) (lf 1135024762163740744) (lf 663621) (lf 663621)) (node (lf 16040911055) (lf 7305541231908302716936) (lf 16040911055) (lf 16040911055)) (node (lf 3375433) (lf 1098989367538040868) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 9002812842170206535722) (lf 1204357)) (node (lf 100617059360903) (lf 981901273039798288) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 8855446078252865290324) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541456) (lf 9002677715489687502856) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 2885902347) (lf 13086818320) (lf 945863679390810168) (lf 2885902347)) (node (lf 131403384971431) (lf 981902372551442456) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916693) (lf 1044940126306500620) (lf 14295916693) (lf 14295916693)) (node (lf 66528440393833) (lf 9002947931467330224136) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190542357) (lf 954870335600754742) (lf 1098989367538319434) (lf 46731190542357)) (node (lf 11585104750433446281258) (lf 7822257249148155150376) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1843423) (lf 1098983323579875366) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 8560235083095773691916) (lf 1958079) (lf 1958079))) (node (node (lf 103914654638221) (lf 123151744958480) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023109831) (lf 8855419035764380090414) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129453998121) (lf 122608700719172) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 91262686642212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 936852081955274800) (lf 1409392645)) (node (lf 31338833174537) (lf 837755296490422296) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412305) (lf 860264503768612872) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 8560036922513145774088) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 13086818328) (lf 1098992666072973368) (lf 10537246859)) (node (lf 1466419) (lf 8264898035527627112476) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 882810540257738772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 8559955859918876213260) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 116561319460936) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 7896134297435675148328) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 127556167467056) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 9002758786880050085908) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319067) (lf 783718697226534928) (lf 1319067) (lf 1319067)) (node (lf 57729259970569) (lf 9298113876334496874550) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621449384) (lf 1044946171204460618) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359031) (lf 882803388063301668) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3228021) (lf 111057922768944) (lf 2617434119)) (node (lf 15570641062) (lf 1116985074618007576) (lf 15570641062) (lf 15570641062)) (node (lf 16107839694) (lf 882780300131205128) (lf 16107839694) (lf 16107839694)) (node (lf 16712114419) (lf 882780298319167496) (lf 16712114419) (lf 16712114419))) (node (node (lf 44531361898505) (lf 963877533110681628) (lf 7674737355146901635140) (lf 44531361898505)) (node (lf 16376103090) (lf 8855274910680699322396) (lf 16376103090) (lf 16376103090)) (node (lf 138003407855771) (lf 12818186276) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 909804095509233676) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428896601853558792) (lf 1117005970372755534) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1441222253529727024) (lf 9150566937645734903848) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 7047258181) (lf 105015306715186) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 1044916484390191124) (lf 3293453) (lf 3293453))) (node (node (lf 2214797329) (lf 954858784151683088) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173196812426) (lf 981897974504865864) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 127556167499880) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 936856480001851428) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 9002920932959310135346) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 1116992771199516696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 860280996711710732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 8560172030501967134728) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 1116985077504344104) (lf 1098986069003436100) (lf 5570207763)) (node (lf 1107989974220161174) (lf 9298239962830412316700) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794709) (lf 127550328922148) (lf 794709) (lf 794709)) (node (lf 1007735) (lf 7453367388276404027404) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 1117012567442522202) (lf 14698111115) (lf 14698111115)) (node (lf 125908377182341) (lf 8855274920576303972398) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 105015977803836) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 7674737328758622568468) (lf 3375389) (lf 3375389))) (node (node (lf 1315106069458231330) (lf 1135009369000722448) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 663565) (lf 1135026961187029064) (lf 663565) (lf 663565)) (node (lf 1974385) (lf 8559919828922833928200) (lf 1974385) (lf 1974385)) (node (lf 3375437) (lf 1098992666072973348) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 936846584397054000) (lf 1204359)) (node (lf 8486322024707362447522) (lf 1135023662652096528) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8191291231262545068174) (lf 8855419057754612645974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986913395) (lf 882780298319003656) (lf 7986913395) (lf 7986913395))) (node (node (lf 10403029131) (lf 119859854393360) (lf 909835981346619448) (lf 10403029131)) (node (lf 1071961176664227982) (lf 1117015860944044056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295802005) (lf 122604942622732) (lf 14295802005) (lf 14295802005)) (node (lf 113643749955258445950943288) (lf 1044909887589253128) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182981046450943836164) (lf 1080971125167358006) (lf 1044949470007853136) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 8855274917277769089064) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 909832139498405930) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 9003056020057410568204) (lf 8658067569) (lf 8658067569))) (node (node (lf 846764701413228692) (lf 756690501989793808) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 963883583311200390) (lf 9298167915131978907694) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751456828358694338600) (lf 909835982755938374) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424553) (lf 93465736462372) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 936856480001851440) (lf 4630683653)) (node (lf 26940786647049) (lf 1080949679992307736) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436416017) (lf 105012487553032) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 882780298319101960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973579) (lf 117660831105048) (lf 134148204101688) (lf 1140973579)) (node (lf 12550856883) (lf 783712101901647900) (lf 12550856883) (lf 12550856883)) (node (lf 16711950549) (lf 909832138022010900) (lf 16711950549) (lf 16711950549)) (node (lf 8389615675) (lf 76969035464716) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 123158389325896) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 7896161319033439420456) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 134153237332016) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 81367618945044) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 927833887449874448) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 1098989372571549770) (lf 8255266891) (lf 8255266891)) (node (lf 3277113) (lf 108856349229092) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 1098992666072973360) (lf 11208302727)) (node (lf 15570641032) (lf 95662343831576) (lf 15570641032) (lf 15570641032)) (node (lf 50033618231379) (lf 945860934235734024) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 945830694041878536) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 26940249612297) (lf 1116999920441557020) (lf 9002902928456405270596) (lf 26940249612297)) (node (lf 16376103060) (lf 981870486714122268) (lf 16376103060) (lf 16376103060)) (node (lf 1126021967331868826) (lf 6375800868) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389566525) (lf 7674647252368028483596) (lf 8389566525) (lf 8389566525))) (node (node (lf 3959660571) (lf 1008922875703066708) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 9298167911833444024360) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 107758515421240) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 7305757411287486660628) (lf 3490065) (lf 3490065))) (node (node (lf 6509830161) (lf 1080959575597105168) (lf 6509830161) (lf 6509830161)) (node (lf 7315529803) (lf 1135020364117164104) (lf 7315529803) (lf 7315529803)) (node (lf 7449927727) (lf 134153237332076) (lf 7449927727) (lf 7449927727)) (node (lf 3293509) (lf 1098986069003108388) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 945853785531105330) (lf 79790579942186610048679940)) (node (lf 1392780) (lf 113254932742168) (lf 1392780) (lf 1392780)) (node (lf 5704933445) (lf 860290892316508172) (lf 5704933445) (lf 5704933445)) (node (lf 7986667575) (lf 7674737322161552801800) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 107214061240366) (lf 936857581392625734) (lf 10403094675)) (node (lf 8120639543) (lf 7895990182247599030312) (lf 8120639543) (lf 8120639543)) (node (lf 794653) (lf 134148203995172) (lf 794653) (lf 794653)) (node (lf 14093889000144529899614) (lf 9002893890470824935436) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1946378261) (lf 1135030264486920288) (lf 1946378261) (lf 1946378261)) (node (lf 1026937276495052932) (lf 981880382318772270) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 891820484734795844) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 8560199058696801173524) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 119852807815184) (lf 1368103) (lf 1368103)) (node (lf 7315431437) (lf 1117024657037197384) (lf 7315431437) (lf 7315431437)) (node (lf 62129722499121) (lf 6272559592575707807752) (lf 62129722499121) (lf 62129722499121)) (node (lf 3490127) (lf 134148204101668) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 9002812839971183280166) (lf 155653)) (node (lf 88859811084653856798556166) (lf 954876376337989648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 8265105228598277226574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991730552880) (lf 7231790284410349322248) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 92368171745412) (lf 13086425104) (lf 909830483788398648) (lf 92368171745412)) (node (lf 26941189349415) (lf 136347495497752) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 891789698409218060) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 7674755336560062316552) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 1008913530592428078) (lf 9003056051943247773766) (lf 12013756563)) (node (lf 8120639529) (lf 819747495990444072) (lf 8120639529) (lf 8120639529)) (node (lf 1024029) (lf 882796792805621798) (lf 1024029) (lf 1024029)) (node (lf 2105535) (lf 8560199054298754662412) (lf 2105535) (lf 2105535))) (node (node (lf 4093878293) (lf 92361661284368) (lf 4093878293) (lf 4093878293)) (node (lf 47833655336967) (lf 7822347324439237607470) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781927) (lf 936856481008582724) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 936830093601931284) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3514795) (lf 111055640920112) (lf 1597579)) (node (lf 26940786663461) (lf 1135030259721961488) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465225) (lf 9150666044325327929434) (lf 5436465225) (lf 5436465225)) (node (lf 8255332403) (lf 74774038741000) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476885643) (lf 136352529055760) (lf 1098987168514752568) (lf 11476885643)) (node (lf 7583703087) (lf 6715371533333206204444) (lf 7583703087) (lf 7583703087)) (node (lf 12618104422856248672278) (lf 860278798225293332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130805) (lf 666609714423037964) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537312389) (lf 963877535123947578) (lf 1099005860212736104) (lf 10537312389)) (node (lf 7010609527555859234970) (lf 963862685005971496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 12818251824) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 909808493555646484) (lf 8657969249) (lf 8657969249))) (node (node (lf 270351) (lf 927827290380009488) (lf 270351) (lf 270351)) (node (lf 57729259987013) (lf 9150422830154240180278) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 108864469827654) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440943) (lf 108856349163556) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 909835981346619440) (lf 10000375941)) (node (lf 31339370061833) (lf 837761893560287256) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750363153) (lf 105012487651336) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434676557187077582389332) (lf 1044909887320358920) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706443) (lf 138551552344088) (lf 882808888305942588) (lf 13892706443)) (node (lf 133603213598867) (lf 9150368772665060474908) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 1044940126843371540) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 945832893064970252) (lf 16980599003) (lf 16980599003))) (node (node (lf 13745439023113) (lf 138546787188803) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091037) (lf 9298113868637915480104) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 882803389875388466) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 7231925398996240449556) (lf 3326211) (lf 3326211))) (node (node (lf 1564823) (lf 1080956277062172688) (lf 1564823) (lf 1564823)) (node (lf 58829979607051) (lf 1135009369000837178) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250187) (lf 122609506025552) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 134148203675684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3473785) (lf 7674728338052042227762) (lf 13355901063)) (node (lf 12550791339) (lf 1116988373152940056) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020455122562727954) (lf 74774039224328) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461525) (lf 7305757404690416893960) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 82209907429036952849072140) (lf 107213658587176) (lf 8560226106682844512324) (lf 82209907429036952849072140)) (node (lf 11437512781245968695318) (lf 8855392004271011168284) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6510305309) (lf 108858027065380) (lf 6510305309) (lf 6510305309)) (node (lf 1153060609606975676) (lf 909804095509299212) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537361555) (lf 981902379597906006) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 7822239238048180518958) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 127550328922168) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 7305793440084505690132) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 963870381587218448) (lf 319523) (lf 319523)) (node (lf 893003) (lf 1135023662652096584) (lf 893003) (lf 893003)) (node (lf 16175194287) (lf 630578717843881992) (lf 16175194287) (lf 16175194287)) (node (lf 3260743) (lf 945866977925742628) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 1044926380263669798) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 1117005965339246608) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300559) (lf 8855401042256591503444) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731804368) (lf 7748299118475156291592) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 2885787659) (lf 107214597963792) (lf 891820483057057848) (lf 2885787659)) (node (lf 11142328842871013457934) (lf 1080980466318344216) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 64327135043605) (lf 936825694683004940) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 7748569334452799012872) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 878304194132918326) (lf 945866979670638666) (lf 1220629)) (node (lf 1531963) (lf 8264961092519480180776) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 1044926379995160614) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 8560226075896518934540) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186381) (lf 113254932348944) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217785703672605851654) (lf 9150539919346505515054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 1044942872669577284) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 1044916484659019796) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 134148203675696) (lf 1409359877)) (node (lf 31339370061863) (lf 756690501989793816) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412361) (lf 105012756471820) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662547) (lf 7231871349203642138632) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946263563) (lf 107214061027352) (lf 945870276460675128) (lf 1946263563)) (node (lf 62125695639569) (lf 7822176177757792567324) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430134423) (lf 860285395295158292) (lf 14430134423) (lf 14430134423)) (node (lf 16712114409) (lf 7453151215494289850380) (lf 16712114409) (lf 16712114409))) (node (node (lf 954848892909928580) (lf 1116999922454822970) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 1116985074618269736) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 108864469516336) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 81371108507668) (lf 17249050865) (lf 17249050865))) (node (node (lf 188431) (lf 1080949679992307728) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 1135007169977581622) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461608) (lf 1004417079669555274) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195187) (lf 127550328537124) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3539313) (lf 108858899480624) (lf 1105927)) (node (lf 89464347826477860678582280) (lf 981877083783626776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 132506252353743) (lf 74773166489608) (lf 132506252353743) (lf 132506252353743)) (node (lf 13724936101522781798484) (lf 801715507710803976) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 927837190347636870) (lf 107212853280796) (lf 1044938474891575356) (lf 927837190347636870)) (node (lf 16443138197) (lf 8855256896282189807644) (lf 16443138197) (lf 16443138197)) (node (lf 67626072629275) (lf 1098983322371915796) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846250203) (lf 8560036924712169029644) (lf 16846250203) (lf 16846250203))) (node (node (lf 31338296188937) (lf 981897981551394894) (lf 31338296188937) (lf 31338296188937)) (node (lf 4094107697) (lf 9150548923247225389096) (lf 4094107697) (lf 4094107697)) (node (lf 1876069) (lf 945860937054306354) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 909808493555810324) (lf 3293449) (lf 3293449))) (node (node (lf 2214830097) (lf 837765192095219728) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 9298239979323086733370) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389533805) (lf 115461539594322) (lf 8389533805) (lf 8389533805)) (node (lf 3473729) (lf 103361341259812) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13745036271623) (lf 3219847) (lf 891810590002561074) (lf 13745036271623)) (node (lf 15772115115) (lf 954863182198259736) (lf 15772115115) (lf 15772115115)) (node (lf 133605361361107) (lf 666609717040283660) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618513108) (lf 7453367386077380771848) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1543675923) (lf 981891932425502760) (lf 9002956971651933814852) (lf 1543675923)) (node (lf 135801968320663) (lf 9150593952646429409308) (lf 135801968320663) (lf 135801968320663)) (node (lf 1024091) (lf 115461539381284) (lf 1024091) (lf 1024091)) (node (lf 1056887) (lf 1098955282677432332) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 1135024766928781398) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 837765193034842158) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 882810542942093372) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 8560172037099036901396) (lf 3424537) (lf 3424537))) (node (node (lf 1400995) (lf 102259413696528) (lf 1400995) (lf 1400995)) (node (lf 7315529797) (lf 1008926169741606984) (lf 7315529797) (lf 7315529797)) (node (lf 16040911023) (lf 7453115184498247565320) (lf 16040911023) (lf 16040911023)) (node (lf 3424585) (lf 945870276460675108) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 7674728333653995716650) (lf 1335429)) (node (lf 127005875364007) (lf 1008922871206674448) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 9150666041026793046100) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731804368) (lf 747672307484622856) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5033385995) (lf 113262784528400) (lf 1044942872669356088) (lf 5033385995)) (node (lf 855780147877691534) (lf 1008926169741606936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 117112149942421) (lf 1044912086343999500) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926621122665) (lf 8560235080896750436360) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182728842672787832836) (lf 963877534855512118) (lf 8560235120479169036368) (lf 10182728842672787832836)) (node (lf 11585104750433446281242) (lf 7896044225443127574568) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1827035) (lf 860290894329774122) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 945832894810177548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386137229) (lf 131948911722512) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393151111) (lf 9150566940944269787182) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500509225) (lf 1098986074036666436) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 91263223513124) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 103361341259824) (lf 2483134469)) (node (lf 57728185999399) (lf 85766739034136) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434513) (lf 630578720997998600) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 747672312182259720) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246853) (lf 113262784528408) (lf 115455969345592) (lf 10537246853)) (node (lf 63225878437907) (lf 8855193845887406506012) (lf 63225878437907) (lf 63225878437907)) (node (lf 15101255893) (lf 882786897200971796) (lf 15101255893) (lf 15101255893)) (node (lf 8389615731) (lf 666609717912698892) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691175955) (lf 117660831105096) (lf 3691175955) (lf 3691175955)) (node (lf 8389107741) (lf 8265069178910537269288) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 127550328922160) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 765693304271880212) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 819747494782369808) (lf 1319063) (lf 1319063)) (node (lf 57729796874249) (lf 8265123229802647207990) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 111063493083210) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 1098976173398310948) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 945870276460675120) (lf 4765048839)) (node (lf 127554691580040) (lf 1134999473395925016) (lf 127554691580040) (lf 127554691580040)) (node (lf 131956429430990) (lf 891817738707189768) (lf 131956429430990) (lf 131956429430990)) (node (lf 139104664576213) (lf 891787497708126216) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175837705) (lf 981891931620196380) (lf 7748524331441874059332) (lf 26939175837705)) (node (lf 134153036513428) (lf 9150422815860589019164) (lf 134153036513428) (lf 134153036513428)) (node (lf 138003407790235) (lf 105015306240036) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 936825693676109836) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345598984) (lf 1135020368882270286) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1441222253529727008) (lf 9298140890235679752232) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7047258149) (lf 1098983324385181746) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 81371108671508) (lf 3375377) (lf 3375377))) (node (node (lf 270361) (lf 963865983540641808) (lf 270361) (lf 270361)) (node (lf 8634058124478159274122) (lf 1008919572671742024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 127550597431391) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 945863679390810148) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 7748569357542543196210) (lf 40133852274697)) (node (lf 12684976269) (lf 1135007169977434136) (lf 12684976269) (lf 12684976269)) (node (lf 8929206032956583854226) (lf 105012756086796) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147447) (lf 882780301003620360) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 1116999921246863400) (lf 8560199086184591867974) (lf 5570256915)) (node (lf 1107989974220062870) (lf 9298275991627431346204) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389402709) (lf 12818677796) (lf 8389402709) (lf 8389402709)) (node (lf 1007711) (lf 7674728317161321299980) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 1135026965952036954) (lf 14698373275) (lf 14698373275)) (node (lf 125358554259650) (lf 9150422825756193669166) (lf 125358554259650) (lf 125358554259650)) (node (lf 6912794663) (lf 103361341546556) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 8560181044298291658772) (lf 3391773) (lf 3391773))) (node (node (lf 10773348921001831055364) (lf 113254932742160) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315529741) (lf 1080987063388209224) (lf 7315529741) (lf 7315529741)) (node (lf 62129856946281) (lf 630578721870413832) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359055) (lf 115455969345572) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1098976173398310960) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1080981565829988368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297806) (lf 9298276023513268551766) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255348851) (lf 891787497707962376) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476770955) (lf 123156241842192) (lf 936857579513495608) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 1117024657037197336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416725) (lf 1098983321835044876) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259515448) (lf 9003056017858387312648) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981046451145187332) (lf 1116999922186387510) (lf 9003056057440805912656) (lf 10182981046451145187332)) (node (lf 138001394393259) (lf 9150422822457658785832) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450596896) (lf 945860936517435434) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056893) (lf 1098955282677858316) (lf 1056893) (lf 1056893))) (node (node (lf 846764701413228684) (lf 783712100156669968) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1035941177349128326) (lf 9150666020136072118318) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 936857580520210502) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162411) (lf 97859890708516) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 945863679390810160) (lf 4630814725)) (node (lf 57727649128485) (lf 1116978477548142616) (lf 57727649128485) (lf 57727649128485)) (node (lf 7584096337) (lf 74773166325768) (lf 7584096337) (lf 7584096337)) (node (lf 2007157) (lf 891787497708060680) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 119859854393368) (lf 7305793462074738245692) (lf 3154255887)) (node (lf 12282388627) (lf 7822203199355556839452) (lf 12282388627) (lf 12282388627)) (node (lf 15034138836) (lf 909808494965243924) (lf 15034138836) (lf 15034138836)) (node (lf 8255332411) (lf 76969572335628) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159239) (lf 131948912115747) (lf 12282159239) (lf 12282159239)) (node (lf 12685107357) (lf 8043735271623384268840) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 134148203995184) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 882786895388868628) (lf 3219847) (lf 3219847))) (node (node (lf 1269903) (lf 954855485616750608) (lf 1269903) (lf 1269903)) (node (lf 6107553867) (lf 9298239977124063477814) (lf 6107553867) (lf 6107553867)) (node (lf 8255266859) (lf 1098989367538212938) (lf 8255266859) (lf 8255266859)) (node (lf 3359035) (lf 111055640920100) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 115455969345584) (lf 13355786375)) (node (lf 1400875) (lf 954858784151683096) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 945830694914506760) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028053) (lf 1044909887320424456) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44533509398537) (lf 1135014318951071772) (lf 7674755369545411149892) (lf 44533509398537)) (node (lf 1499191) (lf 1008892084880998428) (lf 1499191) (lf 1499191)) (node (lf 1126021967331803290) (lf 105015977410596) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8389500989) (lf 9002812825677532119052) (lf 8389500989) (lf 8389500989))) (node (node (lf 6107144219) (lf 1008922877850550356) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 9150666016837537234984) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 108858027065400) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 7453331363877431509012) (lf 3522833) (lf 3522833))) (node (node (lf 794657) (lf 1116988373152940048) (lf 794657) (lf 794657)) (node (lf 5436432397) (lf 963886874261880904) (lf 5436432397) (lf 5436432397)) (node (lf 7449731119) (lf 134148204101727) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 936857579513495588) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 9002956961756329164850) (lf 79791760605864921497911300)) (node (lf 12617859212) (lf 116553870278680) (lf 12617859212) (lf 12617859212)) (node (lf 7852433491) (lf 882810539720867852) (lf 7852433491) (lf 7852433491)) (node (lf 16712130803) (lf 7748524298456525225992) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 927848737299611694) (lf 9002947965552190685254) (lf 12013707411)) (node (lf 31339772715033) (lf 8264925063722461151272) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389402653) (lf 105014500917286) (lf 8389402653) (lf 8389402653)) (node (lf 2105595) (lf 7674737324360576057356) (lf 2105595) (lf 2105595))) (node (node (lf 4093878299) (lf 1117024662070427760) (lf 4093878299) (lf 4093878299)) (node (lf 1026937276495052932) (lf 1008901980485648430) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 909834889686761540) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 909808495837659156) (lf 3408159) (lf 3408159))) (node (node (lf 30239724216359) (lf 123151745351696) (lf 30239724216359) (lf 30239724216359)) (node (lf 892941) (lf 1135039055815114824) (lf 892941) (lf 892941)) (node (lf 62129454063665) (lf 666607514862911496) (lf 62129454063665) (lf 62129454063665)) (node (lf 3244369) (lf 91263223595046) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90119) (lf 3293523) (lf 1044926379994841126) (lf 90119)) (node (lf 88859811120682653817520134) (lf 963883575726948368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 8855401038958056620110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279994892218925104) (lf 7305577260705321746440) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 92368171745412) (lf 107212852920336) (lf 936852081955274808) (lf 92368171745412)) (node (lf 26941189349391) (lf 138546787188760) (lf 26941189349391) (lf 26941189349391)) (node (lf 7852433477) (lf 909832137485139980) (lf 7852433477) (lf 7852433477)) (node (lf 16577880247) (lf 8560199052099731406856) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 1080971124630487086) (lf 1098987168515063878) (lf 14161240211)) (node (lf 8120639513) (lf 7600878305864728363048) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438240485404) (lf 891817740720455718) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 2056439) (lf 909804097791148044) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 95660598820880) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 56630687883271) (lf 7896161322331974303790) (lf 56630687883271) (lf 56630687883271)) (node (lf 15503777959) (lf 945863686705791044) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 9002947938064399990804) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 114354578456624) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 1117024657037197328) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510223439) (lf 9298276025712291807322) (lf 6510223439) (lf 6510223439)) (node (lf 7718199347) (lf 1098953083654012936) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 138551552344080) (lf 936859778536783928) (lf 13624369291)) (node (lf 62125695688721) (lf 6862945485923151052828) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104422856248573974) (lf 747678908379611156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 6936642381429482881036) (lf 16712130793) (lf 16712130793))) (node (node (lf 117108525670533) (lf 981891933633462330) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029098) (lf 981877083783888936) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 105015977410608) (lf 942181) (lf 942181)) (node (lf 1056881) (lf 936830091722522644) (lf 1056881) (lf 1056881))) (node (node (lf 778273) (lf 954848888546885648) (lf 778273) (lf 778273)) (node (lf 40136939708425) (lf 1008906378532159542) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899561) (lf 108858899685446) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506479) (lf 111055640854564) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 936857579513495600) (lf 13221601413)) (node (lf 57728186064937) (lf 92363808899096) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843385361) (lf 860285394489851912) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724936103172250681444) (lf 74774038839304) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222791) (lf 878294296783290396) (lf 7674737350748855124028) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 9297942725255005323292) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6107586635) (lf 1044916484390510612) (lf 6107586635) (lf 6107586635)) (node (lf 16980598971) (lf 1044912086343516172) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759301641) (lf 138551552344136) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564859) (lf 8043744278822639026216) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 891817741525762098) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 9002812830075578630164) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 1116985074618007568) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 8855392020763685584954) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 1098992666073096272) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 882808885621522468) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 7748515314347014651954) (lf 13356032135)) (node (lf 11745452171) (lf 1135002771930857496) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020456222074355730) (lf 1098983321566609416) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549861) (lf 7674692286165279014920) (lf 16980549861) (lf 16980549861))) (node (node (lf 82209907429036952849072136) (lf 927848736896958504) (lf 936856481880997956) (lf 82209907429036952849072136)) (node (lf 11437512781245968597014) (lf 8265123215508996046876) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 745557) (lf 111063492804644) (lf 745557) (lf 745557)) (node (lf 140754468946108) (lf 936825693676175372) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10537361547) (lf 1008923977362178134) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 8855256906177794457646) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 12818677816) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 7453367392674450538516) (lf 3293461) (lf 3293461))) (node (node (lf 352291) (lf 1080963973643681808) (lf 352291) (lf 352291)) (node (lf 614413) (lf 981902372551442504) (lf 614413) (lf 614413)) (node (lf 16040943823) (lf 630578718380752904) (lf 16040943823) (lf 16040943823)) (node (lf 3293511) (lf 1044946171204288548) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 1098969576329019430) (lf 1106053)) (node (lf 100616656707719) (lf 1135020364117164048) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967751) (lf 8855419056655101018196) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663541480) (lf 8559955857719852957704) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033271307) (lf 107214866432016) (lf 909834881834975288) (lf 5033271307)) (node (lf 11142328842871013425166) (lf 1117009263874179096) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14295916741) (lf 945860934504169484) (lf 14295916741) (lf 14295916741)) (node (lf 9150697582724241866934) (lf 8560226073697495678984) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46730922074131) (lf 107214598111286) (lf 1044946171472969802) (lf 46730922074131)) (node (lf 32439015923739) (lf 9150404808059149271080) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 105014501408806) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 936825695555420172) (lf 2023615) (lf 2023615))) (node (node (lf 88521223348365) (lf 116553869885456) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 9298113871936450363438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 107764958199876) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 9003056024455457079316) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 882808885621522480) (lf 2483101701)) (node (lf 26940786663433) (lf 783712100156669976) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434569) (lf 107764958093380) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662515) (lf 7305658325498614562824) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946296333) (lf 107214597963800) (lf 1044949469739221048) (lf 1946296333)) (node (lf 7583703057) (lf 7895963154052764991516) (lf 7583703057) (lf 7583703057)) (node (lf 16577650887) (lf 105013293023252) (lf 16577650887) (lf 16577650887)) (node (lf 17249018089) (lf 7674512144379207122956) (lf 17249018089) (lf 17249018089))) (node (node (lf 1237015) (lf 113262784528456) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 1134999473396187176) (lf 4094124061) (lf 4094124061)) (node (lf 106994141370981130044981282) (lf 111063492804656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 1098959680723779604) (lf 17249050849) (lf 17249050849))) (node (node (lf 778263) (lf 1116978477548142608) (lf 778263) (lf 778263)) (node (lf 57729796874309) (lf 8855392018564662329398) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425576) (lf 945866985240674378) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309875) (lf 7248150564) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 1098987168514752560) (lf 2617319431)) (node (lf 128104447402121) (lf 1008898681950502936) (lf 128104447402121) (lf 128104447402121)) (node (lf 131956429430990) (lf 860290892048072712) (lf 131956429430990) (lf 131956429430990)) (node (lf 13724936103172250566740) (lf 9002812823478508863496) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9346855575561) (lf 927848736091652124) (lf 1098981670956924988) (lf 9346855575561)) (node (lf 16443220117) (lf 9150404801462079504412) (lf 16443220117) (lf 16443220117)) (node (lf 138003407855819) (lf 105014500835364) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 76969572433932) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330320810210796666888) (lf 1008919579315667022) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8657543217) (lf 9298122875837170237480) (lf 8657543217) (lf 8657543217)) (node (lf 7315726437) (lf 1044940128856637490) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 936830091722686484) (lf 3326217) (lf 3326217))) (node (node (lf 270365) (lf 95662343831568) (lf 270365) (lf 270365)) (node (lf 981897982089117834) (lf 9298276008120105762874) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389501029) (lf 115455969452114) (lf 8389501029) (lf 8389501029)) (node (lf 3506497) (lf 891820483057057828) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541666164743) (lf 3375485) (lf 9002902918560800620594) (lf 22541666164743)) (node (lf 15771984011) (lf 1008906378532012056) (lf 15771984011) (lf 15771984011)) (node (lf 120410953375891) (lf 105012755988492) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 7674728314962298044424) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 1008913530189774888) (lf 1044942872938086468) (lf 1812111379)) (node (lf 855784546461073558) (lf 9298167905236374257692) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 745501) (lf 115455096930340) (lf 745501) (lf 745501)) (node (lf 1056879) (lf 8560136003903971360780) (lf 1056879) (lf 1056879))) (node (node (lf 14698111123) (lf 1008926176385433690) (lf 14698111123) (lf 14698111123)) (node (lf 5704851525) (lf 7822257252446690033710) (lf 5704851525) (lf 5704851525)) (node (lf 7986815079) (lf 891817742196850748) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 882786898073387028) (lf 3490073) (lf 3490073))) (node (node (lf 1466531) (lf 954865381221548048) (lf 1466531) (lf 1466531)) (node (lf 5436383245) (lf 1080983764853276744) (lf 5436383245) (lf 5436383245)) (node (lf 16040714415) (lf 7674476113383164837896) (lf 16040714415) (lf 16040714415)) (node (lf 3162443) (lf 1044949469739221028) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 882798992701292586) (lf 1597573)) (node (lf 127005875298439) (lf 1080980466318344208) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405532717199) (lf 9298239993616737894484) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663492304) (lf 74770012209160) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 5033517067) (lf 116561319460880) (lf 107759387836472) (lf 5033517067)) (node (lf 1071961176664260774) (lf 1080983764853276696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319253) (lf 105012756578316) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306077753) (lf 945830695786921992) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981046451145187346) (lf 981891933365026870) (lf 945870278205522000) (lf 10182981046451145187346)) (node (lf 11585104750433446215706) (lf 8043618178033072422952) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1827031) (lf 882810541734133802) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 9002956940865608237068) (lf 2105473) (lf 2105473))) (node (node (lf 6936696433977169445004) (lf 136347495104528) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127007486173319) (lf 8855446057362144362542) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807751488355205487820840) (lf 1098986069003329604) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227943) (lf 1044926379994693668) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 891820483057057840) (lf 4630618117)) (node (lf 57727112241161) (lf 981870486713761816) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223433) (lf 860268901815189512) (lf 6510223433) (lf 6510223433)) (node (lf 16846315699) (lf 765686710691774472) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771370446980) (lf 116561319460888) (lf 1098993765584617528) (lf 85771370446980)) (node (lf 11289920813158002606098) (lf 9150341751067296202780) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711868629) (lf 891817739512496148) (lf 16711868629) (lf 16711868629)) (node (lf 8389615723) (lf 9002677717688710758412) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838921751) (lf 119859854393416) (lf 5838921751) (lf 5838921751)) (node (lf 1548475) (lf 9150512894450206359592) (lf 1548475) (lf 1548475)) (node (lf 1876163) (lf 12818677808) (lf 1876163) (lf 1876163)) (node (lf 1157563659344281824) (lf 7231889370199221420052) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1319055) (lf 837761893560287248) (lf 1319055) (lf 1319055)) (node (lf 12101532530700077023300) (lf 9298140897932261146678) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315742795) (lf 111057922941002) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 103358120001572) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 1044949469739221040) (lf 9597689991)) (node (lf 127554691580040) (lf 819750793317302296) (lf 127554691580040) (lf 127554691580040)) (node (lf 16107962577) (lf 1004411577682149384) (lf 16107962577) (lf 16107962577)) (node (lf 16980549875) (lf 909801896486043656) (lf 16980549875) (lf 16980549875))) (node (node (lf 44531361882121) (lf 1008913529384468508) (lf 8560181070686570725444) (lf 44531361882121)) (node (lf 16376021140) (lf 927827290380369948) (lf 16376021140) (lf 16376021140)) (node (lf 1126021967331868874) (lf 97862910623780) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389566573) (lf 1044912086343614476) (lf 8389566573) (lf 8389566573))) (node (node (lf 10330428900450345582600) (lf 963886881576763476) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1441222253529661472) (lf 8855446054063609479208) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7852630117) (lf 105015977410616) (lf 7852630117) (lf 7852630117)) (node (lf 3440913) (lf 1098959680723943444) (lf 3440913) (lf 3440913))) (node (node (lf 6509830169) (lf 981880382318559248) (lf 6509830169) (lf 6509830169)) (node (lf 5436432453) (lf 1080977167783411784) (lf 5436432453) (lf 5436432453)) (node (lf 7584210991) (lf 1099005865245966440) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 1044942872669356068) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 936846586276347954) (lf 40134926016521)) (node (lf 12617859212) (lf 1116994970222805016) (lf 12617859212) (lf 12617859212)) (node (lf 8929206034056095482002) (lf 860285394758287372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896983) (lf 9002893888271801679880) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570453523) (lf 1135014319756378152) (lf 7748569368537659473990) (lf 5570453523)) (node (lf 3825655849) (lf 783718698971414568) (lf 3825655849) (lf 3825655849)) (node (lf 6510256157) (lf 7248535588) (lf 6510256157) (lf 6510256157)) (node (lf 974959) (lf 8560172032700990390284) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 1080987068958376032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 116561454579844) (lf 9297996778346138517550) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040927463) (lf 1098983325056270396) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 891794097328144404) (lf 3440925) (lf 3440925))) (node (node (lf 10773348921001831055364) (lf 116553870278672) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 892997) (lf 1117015860944044104) (lf 892997) (lf 892997)) (node (lf 62129722695761) (lf 9002641686692668473352) (lf 62129722695761) (lf 62129722695761)) (node (lf 3440975) (lf 127550597431332) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 103358120001584) (lf 1597575)) (node (lf 8486322021408760414342) (lf 1008926169741606928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125265038) (lf 8855446081551400173658) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679251) (lf 909801896485879816) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 123158389325840) (lf 945864778902454328) (lf 13624254603)) (node (lf 3288719401) (lf 1135039055815114776) (lf 3288719401) (lf 3288719401)) (node (lf 134704470204565) (lf 1098955282677751820) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164280) (lf 1098953083654602760) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537312403) (lf 107214866546746) (lf 1098992666073202768) (lf 10537312403)) (node (lf 102816351084699) (lf 9297996775047603634216) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821457) (lf 105014769844266) (lf 17248821457) (lf 17248821457)) (node (lf 8658034801) (lf 81367081975828) (lf 8658034801) (lf 8658034801))) (node (node (lf 846763051944411276) (lf 819740897712504848) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575395639430) (lf 9298239972726016966702) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 945864786217418822) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244331) (lf 3758489636) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3309933) (lf 1044942872669356080) (lf 9463472261)) (node (lf 31338833158153) (lf 1134992876326060056) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510223377) (lf 860278797419986952) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867123) (lf 909801896485978120) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301739535) (lf 123158389325848) (lf 7453367414664683094076) (lf 5301739535)) (node (lf 16308953267) (lf 7895990175650529263644) (lf 16308953267) (lf 16308953267)) (node (lf 16644751572) (lf 936830092729516052) (lf 16644751572) (lf 16644751572)) (node (lf 8255135803) (lf 882782497342259212) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 131948912115779) (lf 14429642887) (lf 14429642887)) (node (lf 16980091067) (lf 8265096200508301541416) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 105015306289202) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 936830091722620948) (lf 3260675) (lf 3260675))) (node (node (lf 1564827) (lf 963862685005709328) (lf 1564827) (lf 1564827)) (node (lf 7181295691) (lf 9298276005921082507318) (lf 7181295691) (lf 7181295691)) (node (lf 7181262891) (lf 945870277333106768) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 114354578456612) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 1098993765584617520) (lf 11208351879)) (node (lf 32438747488267) (lf 981880382318559256) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438020456222141603906) (lf 1044940126038065160) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980582645) (lf 74774038904840) (lf 16980582645) (lf 16980582645))) (node (node (lf 82208726765350394861289480) (lf 878297596123529256) (lf 8560199085085080240196) (lf 82208726765350394861289480)) (node (lf 31339772796967) (lf 1080949679992668188) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 107764957872164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 846753699786588172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959644179) (lf 1080980471888609364) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 9298239969427482083368) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 114355585286200) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 7674692292762348781588) (lf 3178773) (lf 3178773))) (node (node (lf 15100813469) (lf 1135002771930857488) (lf 15100813469) (lf 15100813469)) (node (lf 614469) (lf 981901273039798344) (lf 614469) (lf 614469)) (node (lf 16175194347) (lf 5460866824533992112136) (lf 16175194347) (lf 16175194347)) (node (lf 3162439) (lf 1044943972181000228) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869319544422404) (lf 3539327) (lf 9003056040948131495986) (lf 79791760605869319544422404)) (node (lf 12617859212) (lf 119852807815192) (lf 12617859212) (lf 12617859212)) (node (lf 5704933397) (lf 882782499154460684) (lf 5704933397) (lf 5704933397)) (node (lf 16712130791) (lf 8560181037701221892104) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 954870335063883822) (lf 8560235114981610897478) (lf 14161191059)) (node (lf 66524279136297) (lf 8855220874082240544808) (lf 66524279136297) (lf 66524279136297)) (node (lf 1024085) (lf 860285396503117862) (lf 1024085) (lf 1024085)) (node (lf 2105591) (lf 8560181039900245147660) (lf 2105591) (lf 2105591))) (node (node (lf 2214830101) (lf 1135039060579942512) (lf 2214830101) (lf 2214830101)) (node (lf 1630279) (lf 1080959575597318190) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 909834883244310596) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 9002920916466635718676) (lf 3440927) (lf 3440927))) (node (node (lf 56628540203047) (lf 131948912115728) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688330010636) (lf 1135043453861691464) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 111225898279995991999184976) (lf 6567707497755597504520) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3162451) (lf 882796790993518630) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155655) (lf 3342675) (lf 7674728331454972461094) (lf 155655)) (node (lf 100617059377319) (lf 1008919572671741968) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 9150666037728258162766) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192074449) (lf 7453151213295266594824) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11275411590) (lf 107213658325008) (lf 103361341259832) (lf 11275411590)) (node (lf 25841409253391) (lf 1080977167783411736) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704818709) (lf 1004413776973873164) (lf 5704818709) (lf 5704818709)) (node (lf 16577781975) (lf 909801898767892488) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 1116999921649516590) (lf 936859780415881290) (lf 14161436819)) (node (lf 66524279021593) (lf 7822239234749645635624) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 945860936248999974) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 9002920912068589207564) (lf 2056431) (lf 2056431))) (node (node (lf 86322065875085) (lf 100059182202896) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 8265096203806836424750) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908841) (lf 945863680263340100) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 945837292856688660) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3162467) (lf 127550328602672) (lf 1089541)) (node (lf 22542605918217) (lf 1135039055815114768) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965263) (lf 9298276029010826690656) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 747672308155727880) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 107212852920344) (lf 111057922768952) (lf 13624500363)) (node (lf 3288670225) (lf 756690504137375772) (lf 3288670225) (lf 3288670225)) (node (lf 14430134471) (lf 860280997248581652) (lf 14430134471) (lf 14430134471)) (node (lf 141303956283625) (lf 7231790286609372577804) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14295474325) (lf 1008913531397734458) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150620029082) (lf 1008898681950765096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 107764957872176) (lf 876647) (lf 876647)) (node (lf 1056865) (lf 945837291111481364) (lf 1056865) (lf 1056865))) (node (node (lf 221207) (lf 981870486713761808) (lf 221207) (lf 221207)) (node (lf 57729796874311) (lf 1080963973643829302) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803241) (lf 1098987173548294214) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244337) (lf 114354578391076) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 945864778902454320) (lf 13221666949)) (node (lf 57727649128457) (lf 927833887449874456) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192721) (lf 801715506838388744) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936103172250681428) (lf 1098953083654111240) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892706439) (lf 878301993364799516) (lf 909830486070214716) (lf 13892706439)) (node (lf 12685041813) (lf 819740898920677404) (lf 12685041813) (lf 12685041813)) (node (lf 50033349713947) (lf 105013293449236) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 76973061996556) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143619751945) (lf 954876383787122766) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564855) (lf 8265105207707556298792) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 909832140035276850) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 882786895388934164) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627507527822) (lf 1134999473395925008) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 9298113878533520130106) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 1044950575089516626) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 909830483788398628) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 882803390747803698) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 837769590141796376) (lf 15772016811) (lf 15772016811)) (node (lf 120410953392339) (lf 1098953083654496264) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549845) (lf 846751503984590856) (lf 16980549845) (lf 16980549845))) (node (node (lf 82209907429036952849055752) (lf 954870334661230632) (lf 9002947964452679057476) (lf 82209907429036952849055752)) (node (lf 100617327796375) (lf 9150566931048665137180) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389353557) (lf 111057050353700) (lf 8389353557) (lf 8389353557)) (node (lf 139105000128700) (lf 945832893065134092) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12550643867) (lf 1080981571400237142) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 9150404811357684154414) (lf 1663171) (lf 1663171)) (node (lf 134155989721284) (lf 7248535608) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326229) (lf 7674728321559367811092) (lf 3326229) (lf 3326229))) (node (node (lf 417827) (lf 1116992771199516688) (lf 417827) (lf 417827)) (node (lf 7315480589) (lf 1080981565829988424) (lf 7315480589) (lf 7315480589)) (node (lf 16040943791) (lf 7231754255613330292744) (lf 16040943791) (lf 16040943791)) (node (lf 3342663) (lf 111057922768932) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 882798990016774186) (lf 1138821)) (node (lf 127005875314855) (lf 963886874261880848) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858267791) (lf 9298140914424935563348) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507124957392) (lf 666607518889443336) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 2885804043) (lf 4832124944) (lf 936856480001851448) (lf 2885804043)) (node (lf 96218744414351) (lf 1135023662652096536) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416787) (lf 945832893937762316) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 936823496532164616) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496389) (lf 927848737836482614) (lf 9003056054142271029322) (lf 15944596496389)) (node (lf 67623924949035) (lf 9297978760649094119464) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 91266713640998) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 9002947933666353479692) (lf 1958111) (lf 1958111))) (node (node (lf 103914654638229) (lf 119852807421968) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217821735768159698950) (lf 8855401021365870575662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642281) (lf 107759388057668) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 1098959680724369428) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 909830483788398640) (lf 4630585349)) (node (lf 57727649128487) (lf 819740897712504856) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523123217) (lf 134153237332063) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880275) (lf 7674593206973476683784) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 107214866432024) (lf 114356457701432) (lf 9887580933094851559428)) (node (lf 11216124826914795094032) (lf 8043537106642709839900) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430036119) (lf 860290892853379092) (lf 14430036119) (lf 14430036119)) (node (lf 1153058410315284712) (lf 7748299120674179547148) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3691192343) (lf 116559171977288) (lf 3691192343) (lf 3691192343)) (node (lf 8389107771) (lf 7822347321140702724136) (lf 8389107771) (lf 8389107771)) (node (lf 1892581) (lf 115461539381296) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 7231871355800711905300) (lf 17249018097) (lf 17249018097))) (node (node (lf 10551960966120767406094) (lf 1134992876326060048) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 44535120437257) (lf 9150539923744552026166) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664621465768) (lf 945866978798223434) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3326259) (lf 134148203610148) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 936859778536783920) (lf 4764803079)) (node (lf 11342758024) (lf 1080956277062172696) (lf 11342758024) (lf 11342758024)) (node (lf 15034097870) (lf 882810539452432392) (lf 15034097870) (lf 15034097870)) (node (lf 139104933028083) (lf 846751500763332616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 26939175854089) (lf 954870333855924252) (lf 7453376426261984362564) (lf 26939175854089)) (node (lf 12617924756) (lf 837755297430192156) (lf 12617924756) (lf 12617924756)) (node (lf 120410684874907) (lf 105014769303588) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 882782497342357516) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598996) (lf 1080977173353726030) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1441184869865881632) (lf 8265123222106065813544) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 7852597349) (lf 1044932977064927282) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 945837291111645204) (lf 3178765) (lf 3178765))) (node (node (lf 6509830173) (lf 927837185984806928) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576127045770) (lf 954876376337989704) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314408036) (lf 1098993770618060882) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 909834881834975268) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13745036271621) (lf 3391869) (lf 909824988512075826) (lf 13745036271621)) (node (lf 102816082649227) (lf 1080963973643681816) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 76972189581324) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147495) (lf 7748515291257270468616) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 1080971124227833896) (lf 9003056050843736145988) (lf 3422724115)) (node (lf 1107989974220161190) (lf 9150666010240467468316) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389353501) (lf 127556167467044) (lf 8389353501) (lf 8389353501)) (node (lf 1056863) (lf 7305793435686459179020) (lf 1056863) (lf 1056863))) (node (node (lf 12550627467) (lf 1080983770423492698) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 8264979110216524578862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 945860937725395004) (lf 7047274567) (lf 7047274567)) (node (lf 3522841) (lf 9002893894868871446548) (lf 3522841) (lf 3522841))) (node (node (lf 1315073083908046852) (lf 1080966172666970128) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 893009) (lf 1117012562409111624) (lf 893009) (lf 893009)) (node (lf 8855513644349823500462) (lf 7748263089678137262088) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3244363) (lf 114356457701412) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3342685) (lf 1098971775352274986) (lf 1138823)) (node (lf 6715398561535624495238) (lf 1117009263874179088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297862) (lf 8265123247394833252438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 74770549080072) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 117660831105040) (lf 1098986069003108408) (lf 9597722763)) (node (lf 1071961176664260750) (lf 1135026961187029016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416773) (lf 76973062479884) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259515496) (lf 9002956938666584981512) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182981044251920580612) (lf 1008913531129298998) (lf 9002956978249003581520) (lf 10182981044251920580612)) (node (lf 103916399648939) (lf 8264979106917989695528) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 882798991828877354) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 1044912086612508684) (lf 8658067577) (lf 8658067577))) (node (node (lf 720662262378037388) (lf 138546786795536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035945575865442498) (lf 9150593962542034059310) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108807456308923179341512744) (lf 909835989198389318) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326247) (lf 91266713174052) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 909834881834975280) (lf 2483200005)) (node (lf 31339370061861) (lf 1008892084880637976) (lf 31339370061861) (lf 31339370061861)) (node (lf 7583965257) (lf 666607518017028104) (lf 7583965257) (lf 7583965257)) (node (lf 16309182643) (lf 74770549178376) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 117658683621400) (lf 1099005860212703288) (lf 1171471)) (node (lf 11289920815357025861650) (lf 9297915703657241051164) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711950551) (lf 891794096455729172) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 747674506507878412) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 123156241842248) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 9298086847040151207976) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 7248535600) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 9002776801278559600660) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 92363808899088) (lf 1564833) (lf 1564833)) (node (lf 12101532530700077023240) (lf 9150593966940080570422) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7315742763) (lf 122609103372362) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 107756703383588) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 114356457701424) (lf 10134560903)) (node (lf 127554691580040) (lf 837765192095219736) (lf 127554691580040) (lf 127554691580040)) (node (lf 1728595) (lf 909832137216704520) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 936823494652919816) (lf 16443662549) (lf 16443662549))) (node (node (lf 44533509398541) (lf 1080971123422527516) (lf 891820485607211076) (lf 44533509398541)) (node (lf 134153036513428) (lf 954848888547246108) (lf 134153036513428) (lf 134153036513428)) (node (lf 999919527894007962) (lf 12818251812) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366077) (lf 76973062094860) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269787) (lf 981901280086278228) (lf 1269787) (lf 1269787)) (node (lf 1441222253261226016) (lf 9150593959243499175976) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7315693637) (lf 107764957872184) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 7231970434992514236436) (lf 3457297) (lf 3457297))) (node (node (lf 270353) (lf 1008901980485435408) (lf 270353) (lf 270353)) (node (lf 663627) (lf 1117005965339246664) (lf 663627) (lf 663627)) (node (lf 7449960527) (lf 1099005860212703327) (lf 7449960527) (lf 7449960527)) (node (lf 3260741) (lf 107759387836452) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 9002947954557074407474) (lf 40134926082057)) (node (lf 1540266) (lf 1135009369000722456) (lf 1540266) (lf 1540266)) (node (lf 1744981) (lf 105012756152332) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 7453376393276635529224) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 878301994572759086) (lf 8560226107782356140102) (lf 10134659219)) (node (lf 3825655833) (lf 7822203205952626606120) (lf 3825655833) (lf 3825655833)) (node (lf 1024097) (lf 134153237332004) (lf 1024097) (lf 1024097)) (node (lf 974943) (lf 882782500026875916) (lf 974943) (lf 974943))) (node (node (lf 1286173) (lf 1117015865977405536) (lf 1286173) (lf 1286173)) (node (lf 125357547602052) (lf 954858784151896110) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577798375) (lf 891820491177246788) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 9002902902068126203924) (lf 3490077) (lf 3490077))) (node (node (lf 1315106069256880132) (lf 117653516124176) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 565261) (lf 1135030259721961544) (lf 565261) (lf 565261)) (node (lf 62129722695729) (lf 666607514057605128) (lf 62129722695729) (lf 62129722695729)) (node (lf 3457359) (lf 1099005860212703268) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 107756703383600) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1135026961187029008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 9150593986731289870426) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 936823494652755976) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 131954482479120) (lf 1044943972181000248) (lf 11476787339)) (node (lf 62125695688745) (lf 1135043453861691416) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098995421161226388) (lf 105013292859412) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259417144) (lf 666609713080860684) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 117108525670547) (lf 927848738104918074) (lf 1044950569519480914) (lf 117108525670547)) (node (lf 138001260109995) (lf 927833887450136616) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101206689) (lf 1098983323848310826) (lf 15101206689) (lf 15101206689)) (node (lf 8658034785) (lf 846758097832935444) (lf 8658034785) (lf 8658034785))) (node (node (lf 846764701413179532) (lf 837755296490422288) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8486466157489704943750) (lf 9298276001523035996206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 945864779774967878) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309867) (lf 103358119936036) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 107759387836464) (lf 10000343173)) (node (lf 57728185999397) (lf 783718697226534936) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583965201) (lf 747672311309844488) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 936823494652854280) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301985295) (lf 131954482479128) (lf 7674728343549600366652) (lf 5301985295)) (node (lf 12550824083) (lf 8264925057125391384604) (lf 12550824083) (lf 12550824083)) (node (lf 16644833494) (lf 945860935041040404) (lf 16644833494) (lf 16644833494)) (node (lf 16980599027) (lf 909804095509135372) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 131954482479176) (lf 14429905047) (lf 14429905047)) (node (lf 1548445) (lf 8855392010868080934952) (lf 1548445) (lf 1548445)) (node (lf 1892515) (lf 860290894866645042) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 81371108605972) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 981877083783626768) (lf 1826971) (lf 1826971)) (node (lf 7181393995) (lf 1008908577555415098) (lf 7181393995) (lf 7181393995)) (node (lf 16040943819) (lf 1044949469739343952) (lf 16040943819) (lf 16040943819)) (node (lf 3440955) (lf 127550328602660) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 127550597431344) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 1008901980485435416) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102157552558725185994768402) (lf 1044909887320743944) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114405) (lf 1098953083654176776) (lf 16712114405) (lf 16712114405))) (node (node (lf 82209907356971112272592904) (lf 878301994170105896) (lf 909834884116725828) (lf 82209907356971112272592904)) (node (lf 30239992635415) (lf 1116978477548503068) (lf 30239992635415) (lf 30239992635415)) (node (lf 794715) (lf 107758515421220) (lf 794715) (lf 794715)) (node (lf 140754468946164) (lf 882782497342423052) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3959644171) (lf 1117009268907638868) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 9298275998224501112872) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 115461539381304) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 8560136008302017871892) (lf 3195157) (lf 3195157))) (node (node (lf 15033704604) (lf 100060390408208) (lf 15033704604) (lf 15033704604)) (node (lf 7315480645) (lf 1008922871206674504) (lf 7315480645) (lf 7315480645)) (node (lf 16175194343) (lf 630578717038575624) (lf 16175194343) (lf 16175194343)) (node (lf 3211591) (lf 108858899480612) (lf 3211591) (lf 3211591)))) (node (node (node (lf 92368171745412) (lf 136352529055779) (lf 1098976173398786098) (lf 92368171745412)) (node (lf 1540236) (lf 123151745351704) (lf 1540236) (lf 1540236)) (node (lf 64327135158341) (lf 1004410478438940684) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 891787500258377736) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 963877534318641198) (lf 945864780647383110) (lf 12013723795)) (node (lf 66524279136281) (lf 9150368779262130241576) (lf 66524279136281) (lf 66524279136281)) (node (lf 696349) (lf 105014500982822) (lf 696349) (lf 696349)) (node (lf 2105583) (lf 7674755338759085572108) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 1135043458626453624) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834058006599) (lf 1116988373153153070) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 1004413780731969604) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 7748569341049868779540) (lf 3473695) (lf 3473695))) (node (node (lf 88858040197222780681601030) (lf 136347495497744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 8855392031758801862734) (lf 1695823) (lf 1695823)) (node (lf 111225344864161882050265136) (lf 666607515399782408) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3195219) (lf 1044926379994775590) (lf 3195219) (lf 3195219)))))))
set_option maxRecDepth 524288 in
private def p32474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135628984d486eb0d8c1ba437386c60dca1e9c36707a50f361b383cc87970d9c1e544198a2e106220bc517082d107628b841c85df0d1c17742f3868e0bca237c36908dd0c8e1a28322843b07a410e421983d2086210fc1e9043d11d61b48474842f07a410b439d86ca0e72258c51509610bb61a382ec85e30d1c17842c583da0b12138c1eb04e10e6e1b2839a872f0d941cb439986ca0e621e7c367079d0f461b383d088e70da423944dd8a26137226cc51309b1135e28984d689b7144c26d513f86ce44fa290c5110a410e7e1b2839ea3cf0da48f35171868e45c290dc04522a91276023849ca37703bc15a91bb023148660a79217903a1dae430876a852f085c10e857f052d485636a8fae8ef71dec0d7521380720dba3cfc1190f3e0dba3ccc8610f31203e411880e8f6721843d952118bc61832907c263064548360388e36a41719241b787d910a948263b28854a40f0174900821aa40b160c2bd86ae873f01942c2839ea40707b436286bf0589480606280c100490dbe1ad836ea3ff14f400e821aa3b7476c52291fd85ee2c0a8edc30123b511c61b48470864b1b141924f279e4e3f4c23e8f208a37142428d437980820de28fdc57b0b5947e62ef85dd0a9147de40e885f90c2217a8fac303060a0be452051e986060c1445444718c6e11c2538d1e914e147b68f688d8a3e705940588194a3e31cac3704471820e11c28f7ca8300e227fa479c8f3060223028f6c32d125547ae1b385c70a910c9e1a28326a3d30c0417b8b0c94e329c417a8a5080ff005400e807ea3cf144c28a846ea3cb160c2bf8712a3c7098c19242b583ce0ad28f0c36901fa11c28efc6c5064d3c9e24384791e4d47761b48470a3b70bd45344837906e1d2e40c874aa3b3239418088b2a3af0d942bc839a8fdb07a42bd82188f431fb43d051d581760a32194c3450651474e1a286c506510a661a48298a3a315442cc45eb852a179e2f585e70a9147360f2808b04c1472e8e591cd07ba3bda8e7c3b10aa20dba8e6c3e323973c141fa8ef0a3932dfc15089fea38f471c71b80d51d99471e06b80db1bc947160f2809504c11f6640c87d8a28703c401b848322d620ae8b381168ecb20643b2479f8fb61d9e3e187668f3b0fd41fb8df28f2b14e429d86d08eaf14c429986d08cef16148a14133888e076439185090baa02ec185881b103e21d442387790f4221cc3ab884523860a3407180e50c02180c12d8571009a022c01485b70a9a09843cf879d103221643a0882b0f2a002c2968205026619dc0d786f902ae1ac419451c38baa0a9405d828aa3831c6c1a946e981621ba402e8024a37f15540169174a37b15642db81e5011607dc12f879b0f0946ee3d4875ca37346943948712a36f025412f51b584ca099c1e847a990d21ea28d9d1b30aba156487851b39fae15547ec51b1820e11d23a3c7470fa946be04e83cca35b05a40b283cca357145409c802502c6071a8d4c7c5234f21d43d0477390e21dca8d2c6c10d7e152210dc1e90435468e04e83cea28707a48a151a1a0ae0f7c827519ba34243948cd90daa34346841f083df1e19468688383f91dfd467e2e183cf0796008436385489d0739b474783df1d05467636186e4a3370f9c1ef8ef2853f175414f86028837145c064841aa33302741e8446b8d8e11ac26c519786861b9a8cad19521ca0fdc786519587ea0fec77951938f9a20864118820a323076c1ab518f868a1b342ee871286ef011c1bb419f8cb61b8a0cec19d0362067a8c6c48b01de04620fac55303e9462e113918983e6461e03d886b8f0e1d1e4358746a30b178c308518383c21e140fa51818e561b7a8bfc80910ea1da28bec7390fa545ee11d81f2a2f314d4297839aa2ef1b54244864a83ef078401981f6a2eb07840fb483b90b220ea8b9c6d70c951cfe39f88530c9545c6345813f05e145be011800f06ed45b624180f1023145ae2ae81f6a2d304648b3c78b0ec720fc3b15165826219c40a991638d3e45863b6882310c9457e2f08610a2bb178c14c4089825e19cc172869f0f6221d442d408781120034043515b8d4a1ab4389461586ce456a307c60f0dfe18528adc5c7014e0f3a07cc0f901ee071a20dc5ed083545661a48296a257145c2f6841e8dd3061c0c680b1038e03dc89546e78dce1bec374512b83d202d40128187031a44aa3cbc51708351d163a287968fcb20643f247ed90ea21023eec8690fd91ce639c87dca2af1f744348832893b0d8c24e479b90d21e6a401c73f100520d62b7838a8e771cec41a47df8e761f7a3d5c36309320dd23c9c79310d61eaa24ec565093945561b1856306ed127624e837885270d241495153893245461b18378a29f3af42b18ec48f2321a43c8514d86c60dda8a5c81f2293211c3ab4139827204f40125147827604dc012514581760a84072514380ca08728a0c1b30372066a89fc16502d20f4289ed13d214e0fe4846513d87ce0f8484a513b83d2007429e821ea273121423c90b483e707840f951378e061bec0b38326a25f44bc48282a1113d44d615182ad139544c68988a0722672fcc21e89fc940f10d421c8423140d44c621b843b084e2f4a897c2a3055a2222896c05d225701840e3512985460ab44ed437b808a0dea893d127225200a40168e9ea253449c6fb80331bb9449e0158031006e377a892c1db06a5) (ReplayFast.packedGroup 6 0x4c66338869aa62704bc9894101820a04040e3531788ce12fa574c4f709f2137c574531589ee13e451e53138e3e49de0ea9276a6230d140b381c6980f4c446038bf908662f5a603c42f088a301a988ca25141610b44ff530f8df61842986c07325814c2e2f680c908394c263de87c6a60f1eec18a52b7884a10f421a89f2a387075c8e18725234e1f141ab45b1905a4ada2d7c5af0a5e16c28e9c16723a5211e2f6920b01920a64423820904160e7420f5305826a19e40d787b505c54c0e062821105314ae695c80e2a31b1424098918d0a354c060268204a5db17b497652ff80e6054a97ec2a50c012bae27b850315d54bee38286850d16478426c52f9807e020297bc13705d94bd63fb881ea5e711d424f52f1a4020a62977c36906ce135a976c0c9053149fe0b381988feb49fc3fa52eba4420392974c6fb0dfe4b9e26d92e583761e5a971c26522b14b863dd8743062604b415882f0a5bf06ec26d52db840e0a54149870b25b54b7614c92db83820bca96cc15d06254b5e131920b8192482a96ac06903f2161c12b52d38e121b92968c1dd25114b3e38d926506ad4a9e1a292a6a59b00fc8c58024a59701041ba52c98ed61f241ab51a1a34240e2963d29508054b1605e80e2a4df49bc1b752418e5a4902961c72b230949463839250a3a7098c8e9528b82b24a2a0b2c16302ca0092945c33125154b060978152a57f05a40cd52bd8c56478295dc1c705ce0a6a95cd1490efd4ade4208600a56b164403a91b6a42f146c90b8154a5671bf438286e4a5631cb436286e4a55f3b3c1ee8ed0a55b1a0c38952ab87764aa62ed8402a54f1b2419386318c621c4a952c59925471cec3c3528f82ce4a3a950c05b01014a7e1fb83e5206d4a762e28270a5371b3419452998f0a45d28bbc0bb0baa45da94bc3330e360d5294ad22101c54a4e05d82a101c54a4613186fb0dfe0ca40dd9250853f207c42291491036469c15580bb0baa0a7c8ea823501c904ce1528132a51f098c946d2510e0e0ca2945c6b906294a263998520a50f15948a8528583b61c9c28d528390a61f1a940c20705e607048ae527f9016129293ec07301c949ee05b81a90c0949e60ec807324ef146c90b8152a4eb01141ba527380d207e4129527183e649be3c787daa4db01cc073926ba296146a934d1a70ea5499e1a99265a452054a931d14705e5498605f8404a4bf1b3c26e525d8222053a92dc1350949496605e84050756180a92bc2a10176494a92ac0430169494e1aa923701c549461319158a49f48ac300524d82c21af418a524b84e209e2924c25b04f1491e02c821aa48b15ec10d52438262054a920c1dd0a4148fe2bc84168ddb16141ce4605862a096c8ac45ff8c0a1bb42ff523d839a48e291ad23524771f34410851aa4731c941aa52378eb21f3291ac72706a948ce2b085aca4632114301522f87d63b3a916c6c309b548ae3e7884aa4531db43e6522786fe0eda912d18b0105488e4108848a4431fcc3a9520f8bc64562905c5ed22b1481e259839ca3eb176c14651e98af216b28f1c0a904f1473e2b18372a36f03943ad8602a36b200c3eb519f8262053a8c6c7431035462e02a8057038d45ee0d78830a2ef038c300875b8eb6212a8b9c55b241545ae05e80e4a28b178430951439f42156c7d74a718bc60a52099c34502651ba602186e8852f07a414b45eb869217aa479c02d231521f60f4920690f715548bb48798aba45ca044c2ff011121de1a2920e90eb00bc8e74871a3d223ca437c34923c521a68fa8a7090c307848a148598b7a46da423c367236920d61ae8834904700dc8b541f583c207d240cc367233d1fe601c918c833f1ca40cf43c58aa645ea0f7c1e103dd09860f2826084bf079412f435f86be0f123e8c1d722890e1e1ae8386871b0d741c6420583c60812100c1e30401080e0f1820283ff078c0ff41f183c207c215bc1e7056d11861b0846087130d741c4438b86ba0e2a1c7c35d071d11761b0845c88cb0d84232445f86c2117a201c50f08051df63e8877c8f9f1f443e747b78fa21eda3b7c7d10edd1d6e3e8875a835f208c0d7477790461dda3e1c8230ff11d6641187588edb208c3b6400b8f86002a3c7c7c30f1d1d363e1874c8f5f1f0c3d7474190321d023a8c8190ea1201640c8804908b211c42247f7908e1fda405c86110151fae43087ea90a721c443747bd90e21ef2416c87510591d0e43a8742901321d440447f390ea1fca3ddc8750f751ec643a87b0907f20fc42947b9907e1ee240ac85910291fee42c87fa8fdf21643f747a790b21e9a413c869104d1cde43487368ffb21a43fe46f990fa1be2439c8770df120c643d86f8905f21e437c482d90e61be2296c82d0a5920a6414852c904f209c2964783906214b23c0c82f0a5906be3c081ae8eff1dfc0d7477d8f0606ba3bcc77d035d1d0e3bc81ae80171d0c00547418e82002a39ec73d00151cde39b800a8947143425144a58a1a1292202c50f0809118e1b08462864b0d14192437986c60de21bdc36306f547ae0f591eaa3bf0d148ef51918e4e46428e2c5bd238946b61b391aca35f0d9c8d751b18c6e46c28ccc367233107de2ac81f6a3470d9c8d1437786c60dda235c51308d545761a4915ca43f01148a651538ac6454a3d5c0470f550a561a4829485370d2414d441f8a2e107a90ec36706f5)) (q (ReplayFast.packedGroup 6 0x32461a283471b1233bc6ea8dd11a9a00ec9c8862d058a0b2c6e3801101d2007c661848122ea1e343b2811907f205dc05a8c908c4318846178d889a5b026c1384d1987fe0e2a617c3f51ba118861a383490c4249c46178d2d1b26313c6c6936100b208846938d57043e17dc29785390a7607c43c287890f0e1ea441d873b0b2a1a3c6cb8477091e126c6c28cb10c4a03d401b8d1905fe0ad26cbcd8d0cd61b4c6cb85cf0b6e3452696cd09068e0d2401d83f518c237646d1936100b20e8c110821f0a5e14ec0fa878d0f0e1f6439d836f26f211dc3478d2d0cd5365e1a2834904e20d0404d827e9a5b1c2438183410dc9314e01d8c2f1a12315c6cb9361074608846964c2f9a120d1c1a485690ade087c02c8c528c43188412092708c43342461786211aee4b1e1fa8da28c431884938ccdd1b030fd46794c2d8a72087a310c56f0756013c1ae8d090e2207140169271185a36340fa86210f0a1e343c38d150e721d2c39d9383106a01ec2cb841f0be210cc2288d80a57b00b46885271805a0d7495e927110e94af601692bd0be70fac1fc83df03ea15bc1d5804f0f0a1e343c387390e961cec41a807d00f6165c0e880bd0bee17cc96352bd88ee15bc1d5804f27261ce41c684a1090e11e466392bd1b954e4e016878503e94e0e1a283492663171c05382709a5b07cc3c38d2d0e76354e2fb8596985f0d141a48d931b4e30bc67b8dd906b600ec1d886211a3e0fe41ef8c9b1b7202749c14d118fb6188e3c781f48c4315bc02781e70b6e07cc3c2878d0f0e1ce4413874b0e7620d41c686250c46188403e85970b32174c99a871d101e20c2620c02d03e92f4e61e8d0917a6152c2b1856506920d1c29782190442087c02c83450a62005c138853300320b14620804b001a0dd49988d531b4634441e883e31b2d4cc66778dd51a9a123424c8dc72726330a6a9c345069209c46a98ccf1a3e347424c802d2746329c0fa936910f5354e2b7835d03ca354c67b8cf3274612642db8827274a327a6a9c1e5075615bc1ae802d274e354c6ec848d0b6e373c0f9862526614e9e0f2856f06ba4e8c0fa87850e72209c41a85bd0b6e0ffc1e78db2a74b213443d53a38c3e18742468d4a988331946308c5318ba30e46208c450b6e0d742b781e10c3e209c9d0c78503e14e7e2db8826a73b14e41e74bd3987a0dcc5e9914ca72b200c3f152a58aa64a940fa53818a1e02fc0d7537f85f2261a68cc0ef26fd2f4e6848345068e0d24006800f0022009c0238041008a085c10f82210a7214ec2bd82c517a634629b7c1f3256f1e343b2938097a70d141a382c5069209c468883d107ca2f4a6a3c7850f1a1cdc3b280ab023134661a2834904e232446408c3118da4adc1d5804f079e07d41ff87850e7220d265cc8050f192f4e65c8d971a32315c6728d4706ba0794045804f01de2f4c9a852b7992231a46408c75190a30c46368c7106ba079c077804f012a07d45e9c7410f19281e95b8a0717a610a44fd4d118e1206f4686c48d09b134261a383491a031614032821e994700dc0a4937e987b34346808c3d0f56328a683c0811a0b005c05a4cff894e0e7267ec65d098133362038614870f15bc1c34c3d99fa11dc67f8d110916120c6808d07199a1e1439c93951a124dbc29983752596004461e8d0523b94dbe67e8cff26de34429cdc4a7272f016c1ce4cff99fa11dc2438d0119f715941b94ccd999a00dc8ba854b0abe34049b38cfa99fb33340f08cff1a22208c67f8cfd1a2133fe9cb8ccd006e4e6c61e8cfb0f1a1d9408b814919fd33ee61e8ccd19f64d429cdd3711a0234361fa8d0ca7331ed43b6814e8c8b1e2c41f8644a71318ac3354cfd8f1620fc67e887b1a1933f630f938919f94e5e07880ef1a0e4e4467e539588ee122c8e78d00a727187c01b91750f0a1ea407782b50f1620fc24188610c96192438b8088a7230d141a3938f820e18dc162538d8ac64d9a9c5c56306f54e261a283470c2e187416281071a0d454e0239152a70f20ec2e75385822e482432453838b8e09c29c0c18102314dfe08b916703e9149e29385949a0b12842538d0526fb0eac2b7804f07194dee01b811722ce07ca9bcc3a30ade47429bbc4a723c14dd625393738af20e729b8c565092e0de29b7c47709160dcc680536da2ea4dae3249369907e1e2a9b3c04122994d9630f864899f708e467d53638fa2452c99b5361868e0d249afc059042d4bf62ea92fca6bb1ae4416535b8f621f129acc72503ae0ab492953578f9e1be29aac1eb03d20a529a9c72f0b4e1832318c6350c614b8e012920125c54d4601b81eea69f159490f534da2b20a64133820b0a914d2e2ea8445054a180a954c0bf25514d2637e870b0c194d1e338813109494d16016823d0aba4d0e03e886b90d607ca9a0c1730d9e136290bc1d500e6110c90b533fa46e0d5a99ec15926771ae418953398e4e4cde0ec84430a354cd6098867109454cce2818ab0a6631e3c3c15049a0920e9481e532f856218ec16b532da0be3a6411c8ff4a65708f47d553298abe0dba993d32726523efc11c9026a653091c1208f9ca64f38dc72d823b1c2d4c9640e881f10be211434f86f50bf91ede28d93210f6e2092991d147004a0aec178531385fe4c4a990c2ff025e19cc172530782b20cc435c9306a63f16345af531d827e12c298dc1d502a5) (ReplayFast.packedGroup 6 0x165401d835b015e15c4114939103ea1e143c687650fb2315c245887506de0eb41d183bf190231646ce8c89807a4a82640c7fd01e218748b684ed08c50efe3fe80af03c632346188c89190203c430e805b104e118423184a1077e0e642038c8498af00ec057822903ea1e343ec835b0b0e4e440fc8345068e315c6468c9b090218b443a82c51862004400c8d1e98af00ec057822903ea1e343ec876506b64e446d18d1b270636b4240887518ad36b66d683df1b95315e1a283470692026c1388541058a00640088587015e07e462b8d1f84a2021268dd391068a0d1c68d8d1f01e21204316811927820b126d1c03b015e08a40fa878d0eca368c9dc8487278703a408c93c182ee4eb26d1c78d0eca02bc2b88345068e03c4240811902ee368c16293ad8022007c05a4da38c2e18b41ad80af03c61e1441385b71bb11656057822903e21e1c39d8d8d1b4602bc2b882290b2a4eb46c982c91ad6355c1a58d26a76334549d7c2831a4d4eb634a8d56a74f1e1c39d878d0e9601ec03e85970b320a9405d81d1025e0bfc2fa867301c60b8c3d987549b030eac6a64d6d80f620dc2cb4d3d8bf6165a638cc7127063212695c56f0b2d342602c92f8988b18ac8ee4c3d8ac2125c8a84bd381e21d468b6864b09de118a2f9cd69059634f2057cc3d068e0d245e985f30fda09349d680af188a1d44684803b005e30e2684cd810abe0d1c1a4857b043e012c3f68221049a34240f9878d0e9635b46958c431a720e9403e86ab1b4f0bdc1828ba89adb157c1a383490fda08840f9878d0fb21d2c1a383490af6087c00b804b001a1fb41108d091b4e4e9c9d793b100fa064c1d28d6ca74f0d1c1a487ed049a4e9a62bd38318ae0f7c6304da7868e0d243f6824d1b4e4e9e63282cd068e0d243f6824d069631326d3c347069215ec10f8019009600343f682211a124e9c6d383a500f60dbc0698477193604ac0c982d108f24ee29d3cd09274e0e941668d6d869635b29d3c347069215ec10f804b0fda088403d834706920bdc15083050d562d9a3a8cc45015e4eb46938d93059a1d42627c54104e1311605793ad068e0d242bd821f0032005c025800d0fda08841268c4519ba313c69393a7277f15646c653bd8d5616a29d3ccdd1962052401681f30f1a1d943a5807901a631ec05a8177067e044c16792c781e24ee2622c34706921fb412681b70af6087c00c8017009600341108d09037a4b1c2af803b188a30d465a8ca9074a07cc3c6874b00f6034c9d380b5276b0cfc0cc4c458076157c0f9878d0eca1d2c24393b5022e046c07780f102ee4ee49d88c44a76b05249da53b9868a0d1c9c882c50c5a373a9d8c0b5275d4b1e1a383490fda09341108d0919c230e464f83a5005e05246a687490ec6334c243811699a703bc0788cd3272233aa057d3ad068e0d242bd821f002e012c00687ed0442093468480af258e156c9d88ce11872327c1d2802f0292122c6a687478e8e0dba9d8c55b0c7600ec0f9878d0fb24ec49da8149196a0e941b7847f277232fa9ddc68f0c914ee69c882d4a763156c01d81f30f1a1d2c3b293b9186a122c08d93b102ee02d29dcc07d275e0e9405a8cb502ee122c08d52c799ba313c6938cb10aba00b40a481f30f1a1d943a5807901a631ec05a817710c2044c6c280ef27223502057d3ad068e0d242bd821f0fda088412692c719ba349c00b800d015e02d40c98751869635aa057c55d189e00b40f9878b107e1e343a88d270032003463d80d327724eec05781770a0604ac32584910c3a36129ddc08b011a34549c18d7aa773006400681b7037a11dc095833f03354b1e1a383490af6087c00b804b001a1fb4110824d1a1212142ad93b5005e4b1c1b793b30fb61e3c9dc81f319a2034c63653b9816a064c0f993b799b60d2c66852c7874a4b1a9dac3f518c14ece017836f0e8e01ea9d8cc3107f231829d7c07d00f20e9469580d319014eb66ab93ab87ea35929d4c48f23b91f8e39f87e2a74f31a46cb8c80a74b12146ec4d898e9635322f9cbd30be636242a9855119b936266c4855f19dd17ce5e985f318794e8e3d98778901b00f404047f78fee20329c9c8570f1e07c29bcc345068e4d8607d82c4a57b04c498c8dd1a2c2053a6bbc4a10979346601d8d1903e53536027807c9a8b319434a8c48985f00dc0a4823d26851d3e3a780ae892b18ac07e849523b917ce2f98d09185e35dc6c48cdd1b1a15bc6a28c4f075609040168dd103e535166848d770ade4d841108d271aae17dc34a8c9183e24a8c2ca4c2f8be634249638c2f07ea33cc01d8c9118c24d841108d6503e61a5468cc7870e764de2648c03b0746090495e848506dd314e68c83ce8c4349bc0f945f39a120d141a383490c4232446298d451a9a006402c82c50a7618b410c8d931b4e319467b8dd9044200bc2f94d4d9a8a0d1c1a48217043e08842b48d4d19ba36340f88dd18f0e1cec2cb8da38bee349a6cbc04f029201f26a6c345068e0d2410f853b058a03ec10b822127220fd46798dcb198e00ec0fa848124dd35166848347069235046a28cd31aa200ec6a68217044207d4110856f0f0e1cec2cb85f71a41353601d8059188a09042f94c53868a0d1c1a48c531b26350431682c50592007c00c821f0a72330e138827698a734241d183b119c235146d38da307be0b24629938304ed))) (q (q (ReplayFast.packedGroup 6 0x201c6154c698c3a03c40f0882318b31e143c587fd107e30ae230864909422e8634784bc907b3e2c7c68f291d6218740fb878b107e20f2564c7050dfa1e4e33286e08e831a2c98e45238a6214bc203839b04d3005c1e7425d806600b46f3420184d205bc19141ff844607ca028d271077e014410081ff05ae09742af803b08ee148c6578c9f01de1e143c687fd0eca046423b848f0f2635ba291c03b0abe45d43c6876504ba336c23b80ef1b4509762af803b195634fc8ba878d0eca060c5d041ff8402014493883bf05aa157c01d852304e6097465581ff194d0976564874104b92e8623b811901e2123c6a54ac98abe373a3a0c0ef007611dc05787850f1a1e443d487fd0eca046456482dd044a1d0415a4ac988ee123c6af879389da32fa3a0c6250a5202bc102804d02ee123c6dc8c588a4702bc63a8c6918ee03bc16e822503e61e143d482b50c4a123c646428790b61a7a12ec3f51aa108060289271077e02bc6a08c7b196209740578d45006e08046b581ef01de11dc6d64201806e03bc05782870401014693883bf015e326c0288d4118f632c4139803701de34543a08523275e0802296c7a90f09148e6a280ae840314b43c281f30a4a148c15a8793040114b63c887a90a591d061df8d4104ba02ba143c2732761097616e8d5680a3326c93883bf195a31a41df8c7518e203bc615855f00760d6c2438c77015e078c1a2834706920b741128ba116c607cc1868283050e097419f83410f1a1d045648bb100a20734663d2970e861f12656ccd3090e336a0ffc55f007602bc8ba8cad198e32a43c282dd044a16dc141879b0f2207fc12f4cd399a609cc1fa8d1c99b70fd46634cd387ea35440578347069234d41418b6305ba359265fc0f5197d333e2af803b22e932fe3128462993f02bc0f982231a4931c66388c9587be325264dc3bf059d31e616e830898e71c8434d835718db1f3c43347af856e1ebc3c14c5d8e420d5a618c0fd0255290629885410cd5190e26284628b2b0524520452d840214a415a43bf877e14b467b82c9276e335a296c3bf19ba14b46679383186114b61df8cf3077e4e44675861d0b2a31b466e864326f2327c1a28347058a03a400c852d10f530c667283df19e514b623f861d06b602bc0f1884d107e1e6c3fe846108c61284261852d2332339461888588a5b02bc0f185b30a7214b41ce857319c1190e3218cf28f031cdc3ae46438a82347c667939119d611fc30e80af0b6e190c0048cd3193e0b1c66d86d70c9621343cd8c3104bd190e2a08d1f199e16dc299853b272233ac23f861d0f02327c1638cdb0dae317432147818a824e44675847f0c3a1e0442a883d8daa192a3c0c61d18e5190e1ad80af03c620f442a87810b9e190c2b885f10d1e16a46774c7389023176402846309860f7c8cc8ce498630a0c66845f38f22080a2cac3bf19ba155c67943bf877e157c9df43bfa72202bc1a28347077e17cc689803b0b2a323463480f10902317464d862d058a31dc0088019044a07cc3c68765022e05240408c3098bb344c2f983bf0b2a31a49c88c8d0076346c057822318e516569c880af197e16546e38c5d18f2088c6984c798076346a62ed3911b8e1204078803b015e0d141a38dd50c5a0b146b08011003208940f9878d0eca045c0a4808118b916562ca868f1aea31e49c88dcb1b3a00ec1a2834703e61e343b28117023205dc9d68db9058a18b463281491ad135d601d9391068a0d1c2458d7503e61e343c58765107e192430b93c3058935d601d80af03c6088c6ba88229b9f00ec63c81f29b9712043558dce8b2b121c6e5863b0b2a45de19f82d88b2b02bc0fc8345068e16526e5cc79007602bc0fc8345068e36740f9878d0eca04640bb8595a75a0b1429d85330b2a36e601e8d0698f331e40574dad8f1a1d946d1c183023132fe6568cbf05b20d141a3862d058a004400f80b5036e06f40cc4cbfa7220b240578225197e00ec665847f0c3a07cc3c2878b0f361e4441f8649195202bc11280af04e6329c66382830b6e097c17c81ff800a07fa6cec0e9258d346e68d81f29b0b0ebc9d94d759a3634ba689c5f318f6344c6584d458446349a68dc61d090603c43a8c7850f1a1e2c3fe8765107e1d42689cd271a2634541398d6b0696355a689c0af1a4e088c01b93911b0a07cc3c5883f0f1a1d943c287fd01e2096c68984830c3a1d42689cd93196b0b2413b45f3a6f2150416385f318f6347c13b45f3815e00ec2f988570f1e07cc63cc223044a348a2f9c2c726f2185c16593910be6323464d8c7908fe21e464a45f3858e4de42a0861705964e441588cb51a36347c2f9864b1a8a1b646894d45815e0d1c1a48d451aaa34941418a5585f20c1452a4d458c2e1b6432545f38be635d41a58d389a3f0d141a48d2c9a374e441658cb526f2150430b8709037a192426c919907ba36e265ac48508f2373a2cac24f0b590efe9c882b1015e08a42b8859500760efc16593790c2e07d43c2878d0f161e1c3c8874b107e1cec65a8d1b009a0ec403d8205040601f48e88597087e4e9c15281d10e3a45da68dcc5918ca351423f8648996b161c05781f9190309440434c5780b64be261ac6950c910efe2ca9391077e32fc634847900760d6c057822918ae30d4688887498af00f401d80af045207d43c687d906de0e8c9508cb4877f) (ReplayFast.packedGroup 6 0x21ae87b886b1cda0e9c73850f7a2d239f487b8e78a2d321ac73450f79cfa0ecc86850d59fda0ea47ee4e799cf2438a73ec3af1cf9080e2b882029cfb0ec41d290f69cf30ecc1d490d490d721ac74683a31cf121ae1d683a11cf901e64358078a29f02bc1138223188522e60e9814e916f22dc45c8548a17b07340eb81d313013fde1fa83e321793ca62e980bd0f9a1f2c3ac87c3108a49640724ea98bca1522744c0bd0866174c202462d8c5a19aa71ac6ff0e0e1b7a302c15703761812712c2f905ee2a62703c71f263137f601b88029bf3187c15a4ddd8746484a321c0f10c85375601b916903e520e631188388e931d243b181169b9f4c64404885a8fcb1f943c64d978056365a6e5c56506f5371e8b38d749b5b09042a98ca3000e30ba6d1c4830c9136760c186d9100535de9b481f29aeb00dc08b4d6f847e07ca310c03b0c4135ae3a687e69abf01349a14d3d8aa608ec69e4d5383ca15349cf4c2b891e30aa479c04d11e50f1601983c49a9715c402682350405351e1b0847f10e916662a883b104821662677c69710be20ba401c61d19de45b239ec8030e7935168fb869e9a7f187c3254379891a0de268fc54108e9347660a82a31719346e05385c707a5344e42f869e99b70ab466d4cf7a5061b72679c11719df48243254ceb824e0662672c20f0a9133861a186e499b71c942e981d7086632c6658835699a7488c3014cb1a4621f2a655c399072e0034297914c993f0a0c1014c2b8c56479a43cc369236121ce33881310e420c141ab87c90ed6202c42f8153100b12941d5869e8ddb1b3c0b983288cdf4a7c95745d983d209421c2c0650dd90c4e19c91de81e704049d440ab848e354a036c00b00da02ac0798041008e37dc078861d08ee009c00783e51c3a0f442618c9f08c503ce013806d01e607844118cab0f1907de029820281e703cc036855d0156187400584770082011c013800f22ea1e143fe846309860f442628e0681e701b400584770c3a15740138047008203c48ba878b107e192c36a8e0e815701b40058041008e03cc05580f107ca381a055c00b00da03cc30e84770082011c013800d015637dc70381e10aba023494c85390b660d843fe88270e6e11842508385100902ae036800b008202ac18981f7185607dc2ae804101560c4c2d9861d08ee009c1b088070f0611842ec83851a8e208a2ecc00d0a7212841ce80f300820f9473b41f7808203cc0fb431383c2388a055c0f3008202ac0f081f6815715542d9861d06c20c4c0558826862703cc0208785104607de1f28e1c8157009c07985390c3a11dc020800d06c21ff423084a1073a02ac39b8385196239da055c08d1c3a02ac0fb40f38082334c66d82b1004e011c02084770b8e16cc30e836103c21574670917501e203cc3c2878b186e383c6fc879b104e20fc43c91bd239a192c32485d90d721c5c33788730f7a0c4a66dc041008e336c67080f501e237f2670c4770aba003401380410c3a171c8ba81e10b660d843c288270ffa14e423084a1073a0fec71a8e7f01160e1439b4cdb8082334e1fd8e2280db010401380471c2203c4712800b08ee01b474e41f7a2d207da658c4830c3a03c40c084c522da118c656c7fd0eb920161ce8e048f5b20143d64c69a72a1172005c00b06e50ef636184d486e3171c1e8400b808a01040238027001e00341b5856506e2158c005847d0779149e29385ce988309e413f833504e10ef61de847b1f190ef61de847b1c210ef6298854b0a5e0ef46208c6908f63cb47be8241079e07cc1ff87850e72329c7bb840707e63e12638c4c10cfe12ea634cf8f1e563dec30e824110aa0f441e787850f1a130c1ff87390ffa1d2c6538f75073a101c2508f8308ca0ecc06a800700f531061f3847b1f1d21561208c40877b11ec75a400b8a62152c2978027001e00341b0800b10aa31a41de8eb31d3e3ad40f0861d18e21e1439c87fd195a3aac2da88270ade3aa41ce84a1098a1172656c3d1079e130c1ff845d194e12841ce8ea898e309040fa43bd8a62152c297836107f63e3c795861d03c209046388f75230615bc39c8827194e0ef41ff83cf1ef531c6120861d073a12840fa83e50f0a3dec3fe83d109861172634c54b1c1e37dc7088ddd0c3a07dc3c5883f0c921a546ff48558a62152c013800f01e231c430e885518d2388c6ef8cad0ffa21347118caf8c3a21ea656c46309860f4462cc3e71c3921562a58c590a962152653c56f0756013c1c548558c3a32ac42a8ca699571d9464d4c8d8c921a3c6464ca78c921a3c6468c9f900e1d9c64dc18122d9323630e80f11aee118262cc61d01e232341208c5903e53236646861d10ae192434a8eba991b03c43b3811702923aea63bc571260131c66388c771be931ee2b783ab0b3131de0788ec90482328c7754c718a960fec7fc8e9d048203c4013936e907b0f9c74443c18e364c241a9400b8a9620f400591231fee3c64078802700db4adc0fb400b8a62152c2978027001e00340368ff51d323c5c0f08c710c3a03c4013800f001a118423184a109860e741e89101221a013c046800a80db187407885310a9614bc1fd914f1be201b40058c7508c6130c1e883c11e0531d60f08c71900e30ae3c7882280db03c40278efd073a128423088070ece1e3c08b806d03e5002e0f0861d01e20d8439b800b109a)) (q (ReplayFast.packedGroup 6 0x528e1828bd6a9430d0432a91f0a93f12fc350c70b09621a841b491f8a93b005c138549b83d609e2a4cc7210e4a2fe22f7c7110e0e1c3c37f928328c614c42f75497929a108c49c50a587be4292a45c7110e0e1c3c37f948aa92b16fc1e754938e0e1bfc37254918132025c0e3548f887a10944dc548d80be0e6aa0bc67106fe505c252548ba3ca087aa44c2b90626521e0dc82f0a90b16fc8d1548388ae4d02a40c01f0255201618288048e8b1d1442b547f901e1f32a3ec63f1ba149760e4925c8d431a84258547b866e210e1608842a8f30bfc8fb54778cce1b826a2d4370ce23512a3ac70b21ee45c409f91b128a612c2a39c7070e160af431c849105a94bd63e187cc885710ac1bf92f50a3551c62ba85aaa5eb4bd4930546f83b210c428d545f839a0ccc8e08c6d28bd0a1e3908286900b04c433881d30e420ccc8e092670f92202c42f88049ba304bc3398dd0a7d70bc4177813b04354b5640593348ef34fac3bc51f783aa50dc8fb871f25a951b610f824ea8d7194c36f45fd8b9610dc2fe546982ce0cdca33c2b9064d51960f481ed05dd518e2ba85a89d5317a475444cb8996100aa1dc1d1287551861608326a8bf1c5c31f869aa8bb458445c545b82ce0c4a143c287283551561039454a8b3010c0955457840e095aa2ac2bd05dd514e0f683690c6e152296ac7b726264b549ca4fdd857a0bc27eacfdd074a3f52143c67110120a1a350c46909811a7635086eb0d395146338869ea56f4adc1219326a1e739dc87983b1219d513e0b48472a89b50e4307544b8196071aa24c1b909611fd609a87f4a88f07e41285125860a44923fac37f0cf21fd2a1fc4bf287e1302a22d0ad21360e8c847544381e23752a20c48d096150fe2338740a87b198c71a543b80e650a26e8cdd10d3550e62f0844ea86f1c7c28d5435803e00640655433857226d2a18c2b922e150be38f8b5a9ad735ac03d542d858a0b522fec58d0bf950ae2598b408feb1fd42024bb9860a0bdc5dc54298262506c8bfd17f02a5509e1038250a83704c4a0d542585720c4a746ce8d048e08ec70f5423825e4962a10c2b124b13a367f682391d19507e1ee8e84a83b48a445c541b86fe19c425247b783aa1edaa0cc7230a35505e0d5840481131634044541587620eac7e654138ade4a9241bc04f106e34aa9f8d3f11d1d504607c8140a81f19cc17f869ea81b19a42b3540b8e36499a93bc72724ed502608181c6a80f45840a9513da27a3ba476f83df1dc5501674c8e8507ce37c298bd3170981500e2b9838ea80300b442a83ab009e461a9ffc15322c21a6a9fec13f05e54e869d081f6a7f712341ba40898e3a02229fcc03b03e54e863c893a08be717cc3c253f7803202029fac63f0d4143e67479119075643e29f9ce9921da0e948805387a70e1e229f8d0e5074a43e29f7c1d90a36452c06f41f78ae607da9f6d08f1cae0e9484d479387ea43720d0c1cd066647020aac7070dfe1e4a0a8c155034205429f5c7b324b14fa61cd80c505254f9e25084bea7cb2e9c17b8a80a7c70c5c16a4f95848a08ac7ca53e18e42499a9efc06104394f769ee8e5b045e38a29eec247045a4012709c2430456384a933c1d324cd4f6e0208080a7b3015c25847818f023f5c1f68ec69f9f3f3c7f383dd1fad4f5e032821aa2c719cc8b1930ca6b71c840e9935aa7ab074c68952279c3e489c7e853d39d023a6c1d18e74a7a3018c257839ca79f17dc87253cd8e3e4f2e0ea851aa7873edc9e18e16a78f4f2c2fc93c6a7973fd42fd8feea7930f9c20153c78bee3fb29b7c00f26dd489e1d28fda8fd30dfc91384a510121fa29e2c2c722e14d6e990935b06a54f0e1d28fb8a77f1bfc385865f0b4a1aba6c2c0db1b094ee60158e18a74f1c7c9d34d1386a6344c3e4512583a6449290cd2190a354ede1bf84a4a763076c89253af87560ec486b51258e4e48ec8924837906e01ea786cf0d01a63a3a9d4c10108e94e9e6a2851aa73f081c17953958ce61a7a7e7c3f507c63f3a9c1c05b23ad4de68fb851a9087059c19345fd8e3a19cc2fe869f10be210a9bbc2910bdd1e061f583f31d7904663c08118a6df005c040534d8812468a99ec05b07353ca615285968dd307a43744c2b888a3ca2401c483100503ce61580f2a5c74d54971532b8bce4d32982c50d26094c3e383930ea31b07548c6526d83a249b2929c1d724a530d62a78c349b3b11f46ce40ab8a9a02aa651c249194534662a88d18a61b0744986525783ae495a93cc44324f14c7601981f2a60300dc0f9464388fa190a6eec5511bb9470e15691c2a55702fc955528f86764a3a949c1d725254a661269298a1ef04ec87b4c77846a31da12ec03b04b90cc6198933ca57f12449bb51d3867a474a94bc1cd252d21d60ee92be86b70d6c43a485983ca2162411c1e1104544963939124a58f10a405e81d7238248dc06f4dfd890637f295bd327046e091471052af81164a7e2db825e9adf154401d8d6ea533158435591faa50715d42bb871298f3089463c52598ce60b8a918c33b0ddb098c37652238136025c8ac520982d213628f3c70b0e0e18e48fc51df8a7a14d42d451cda39a0ecc1d38e7aa39b43f41d48e92a37b018c1cc51b18afa0e6a8c1c05f038d45a621a8439086e288287bc20d05e539f69938e7984860924995486ba1ee21ac73e83ab1cf1) (q (ReplayFast.packedGroup 6 0x3912669c72319a5531e77483db214d51062609441097d3896a2283ad074e422a566c2ff1ba128be5178acc8d3b1c8434e8356945f0c145174ba38b1a180a48dce2517460c1453648ad915a246aa5ec72506ad22b618288ac8c031c9430054b583a6053291dd23b2321529e07d812aa9430e9477e523583b61c9c91a4fdd8cba1aba378c6f106293396a32813f27fa3f74672549f858e012251bc1db03a6073451b547584c60cf413b4acd959a0bdc51d4bcd84c60cd413b4bb78682524a5d1ce25176d29d653a82f71745246e48d88c095a72f34197833315a52f36579832d179917f62fe82d8a86f2a7c17b8bbca80f0d0c8ce53799cbe034c7754e078e3e4de470353f58e221c3c2e08271297a027c0e35319855a50da8e5c9e313551a868e583e507f60fdc86f469d98da1a72142cee501a6395a00dc01b29364fd400d82852632177c2ee854904fe1a8414285dd066a006c13c827126de005ca45824e8d430af48b886a0a7eb008c13f8279066a52ba98cd4c704fe0cd42ee860704b209e49b78270a31b056c8c6530780a60812939d33104f105460398150a49304c4a039318850b0a1400d94be9a8b049c0ce4285803653144c282851a8a2e6c00d82ad286e15d40e8830505422b045b8833323821f143dd92488fd301cc222858d0ce204c43f44285803653144c28d4529b2074c5cd87210aea267c93989ab13b227bc18291c126120a12939cb9b060a49ca142c1590d721744385833125160ac4142917105e2535c096850d0ce245ea939c01b0aea074c13c899f04b649ca924d249251549ce15191c1226a4c1c4cd4d459a8a0cac4c281d31736279487bc67305fe344c2c3812f05fe49ca6a2c01b04fd27966a289e480374fd400d90f6a107420484383df210543de05880b321ee0074a3a5487913a0a84481546b807a02d2607c50309da13fc607543da87a51ac8fc499f865e0ccc4cf5475901a0962a39c37d0e8149ce9ad927327c150b6156942ca8db1c1c37f9476a86f0a845ce542d85422e229fac01b27e9500e50a82a313a14fd66dc8258a6ff0764a1b516183b6146a87bc5d90e1652c412c825100b2522a6a2c2ad29b9347638394a128e647e25c7c71f1a89278e151899a935b041c23949879cbe0e9484b48a1a1ce43ec1d28e90910352342584843a9a209da2fec335285915d6383870b066a0a1e15c9487064d006e385801b0b461784143857528ca4dfc35091f929c2538c15088ab11f623fc182943a8aeb006c2ee85a30aea17f22f7c67305f2344a143c01b0bba168c2ba85870e0e17bc14388831102210c8fc8981217a52844cb833311424dfc35048a193ce534c4c34287803617bc2f085a30aea161c38588a128ca4dfc35091f9060a0a1a350c6a1097922862ee85fd8e0e228442185fc9143007489d880d049d17f66828db928d917be2ee85a30aea1c1c45188a123f2210ca5089ad0a0628a200dc01b0aea161c3858b9b130a52b42d494730bde532c2fe90f7101a0c140398e5f055a0a8439089e3173a2e3c31f84b3171117f618294cb055a0a84390916316c917be2ba85a9295a52ac2f789851736006c2c385fd060a51cc2f2872103a653644f194d5096645c415c8d2d04ee0cac19f94b90f92217c9fa8d1d1349278e33881310d3e4584a0145fd97362614a3989e309660c1489485d10bfa5362a39c34102a917f62fe8a1506da18fc84b45fd854617f44e449e397362614182872113c65354432867102621db4a01c1d31a2622e4195810b05b147de02994028d43195ca39401b80361a849bf84be8d431a845cd830513091a8600d80a9097e4dfc5cd898514421a848fb537f8aea168c2ee85e128e947de00d84bf22e20ae451085ef225217946968277065645a49d8401b80362e6c4c28305144226145cd80a923ee1a869f794ca803712fc2ba85a30bc24dfc127936f007a4cf4040801d00361a829bfc5e103d2529ca5a949ea3ef2e6c4c28a21225245a48fb89e5a9b627924f3c9e7060a4dfa4f3c99505ee279aa71c2a1120d0a1e44b8893114622441438882a9c30a8447c54df83621482a6ec2a116c9536e15189c880cf0e4c03353ef8e3e01cc221927903564fba421c33f108609daa6cc9dd0546289a421c1eb1a5a210c2a454cb855a532a894d12913f9535e5c794d5a9b2274a510d4d514412e3e1508b8ea9ab0ab4a6b4b8f855a2e3a510d4d5144153661518a1aa9af0a845ca5129854627325cdd4d722520a845cd54d7a25228924c2d4d7055a0a8c4c249e38d3e4e5433889e2a9af264c1508a60a9ab0a8c4eb54d38ce6344aa68c09b0169008600980210169533e5bd82a113f5533615e86389a0b003468254cb85422df2a35c7070dfe51aaa4bc33f04e91096a4b8425086a24b2a64c3a31a55531e2d1860e945f0be45174a6785f2299a456c2f9115953161a0827ea9870cac13f491b85ee246a350c1390d41080619a82b90401530632a82bd05a1338638386ff19c152fe19f827ea60f4c1c3e254bd814652baa5dc13f097d52e63908352959f0cbc5674d138e42344a055c56f015552de0279189805a4622537c2f914dd4f5639093d4a30f00b48c381eea96b0184a4554b397f20c1454054b1a1ee4c8aa57c5c104e152b62b09462a957158ca3154a98afa0e5a68ec4ff0a063472a53c0652361529653f830517e9) (ReplayFast.packedGroup 6 0x9841f78dd319ea0e9c1d98da518c64e6c020805b1b9a4b2c23b84992b3a33240428807006e08843114c5b891a316a130d59b2b42158c1308d370842183c2fa95a69a6f09842b184211a6e183c2fd95a78a1a14245f38bf3096649d2ad2c019025509861308cf507e631ba130c26107de325a130c26107e634daad1c41329195686acd856307de374a130c50f0a1217ec1e280d704c1566e1f4959aab3f03bc16e8df8ab3b142c286861d08b932b6656916cab370fbc6c75599890631d4ac55597813a0092acac09b0049564e1f78ddaab23025c04e8796870f143c2868386ab1f08fc98051b5a36a562aac6c47706e9562e285850d01e2117aac4c0fd00491fee39c937c8893013c1c4426188921fec3c4415d8f360244130815d0e6d561e31282b483ff157c0ff55858fce1e3c42a477981da03ac0778778ab070d1c3408712aa930a9c392954886e3029c1b8458580ca1612ac0c5a10b361522a0ac7330bc214840da841ca25b44b410f4fd5ab0250547ea45858b0a0e6aac0ce211c320e8c70d557f8a7214c42d6536d8aba4db2abecaa700e228caabdcf6d07ba3deaabcc017018208748ae46338c2a55e41e7462f8c6618bc38946838d061c4c31984b0aaf303048ac5577a3ae15e4a46806522b955d62bd821caae718a43138712aae30dcc2b19210aadf047c0929200aadb04740919200a4771cbc8c251f5817e47d233ec72503b6110491d467b8cfa19ec2a4556b888a1c943e8875b269555a61ab81ab0f921dac97f556783ae0bdc964930caacb17548ea5229860248a2ab0c1d72ac146de0eb80bd0e4a174c21991b6aac7075c03882a72ac34cfc072555f855a52f298dc44b0bc21ccc309522980e20a9c98d92292321557609886710e420d5c3e4876b1016217c45c933509061a6a97fc1d125fd556e91494bcaaa71c8caa955598b4e0962aabc7290dbd555637a8602aaa70764223851aa7030c148c844c98bb6142c3e487cd0f8a202c9c0882d0992128aaa4c5d501764ad2a8bc56322a12bf6aa48afd0542270aa01d42d28053ffea8b8fff047e08cc7c855518b021c4aaa7d2830b51532ea9d85aea253532c8944987930e428aaa6c3a52081552e81486d52055552615682a31361551e1c282990bda52a2aa2c9c5055a2d6a802c223046e4012a83c1d72a0d550e0eb83548f43175414687a117471c745d15541a67e038a089c03703e6459c089553f83ae1a72a9ed039090e3cf2a9dc24f0af616a2a9cc53b0b5154de0eb80df246e0d4aa9ac53b291954ce2199358aa2f409ca8b8f9c80bf0e7402f8796aa63011c1ba552f8b860f2aa96c7070df61832a95cd2d04ed54a632e952786821b9a661c017198554960ed923aaa4716842cd91a4aa4316742d191a4a49f1c949278350aa3f169ca8ec72f0c25046e2af848101e24dea08ac11b00060452a8dc5790b5535b602785f70a9a091c2b783ab1ad9546655082a31565419607880ef20c92a961978aa4aa1b0c0417a8a6c95e30cbc57854edaa1a53b2a3dc48b24dd51165fb833315b53896a228e2521260e8484f4dfd8aba37f29bbc5c126ed51563429454a8470bfca1152618bb6498298ec55926394ff6364947aa7af1a2c9fe534d8b0a4f5a3d7c5bf2699079e0f387aea56b111495a52bb86924aea9ecc05b27b1334e66994189fff3ffc1128faaa36310348d8551784523fea8cdc30106062a32771c3f307b23b8a782d19b1de33c141f583f307b23bc2772d5171dca0fac1f98ede9dcb3b941fc908eaa2f42bc84a83ed1dd1437e1ec908c8f330fa41eb90368497092c3cc87c89e0b3c141ed83ed21bd3c1677b83d51e095456594843b164d544e25881b909b12aee5b6832d157547361f883f7207143d687a8f41090a3cea87ac489090e4102745d1cd222643d41d58e8a95330c0c54c55118e3a4af2a87c15b02b22c522bfc57f0431543614e82a91729542e59583051489180630094bcaa130ae419253778afe4ddaa7dce37204e08d47fd500b9c8a09047d64e339c66402c7fa82271d3138cea7d8e23045238caa7dc24129f5541e3009238aa0b409c80f83b11c6d37a66f483a31be1540e1d883a5220521ce0e988728c0348ac3004e97890a11e474b55019d72060478e4ecb9d8a089c76554ff890a45ca6f0cde1045237c275bcec5046a3adaa7ec1eb04ed49be667855f007649baa7dcf97046a3fd2713c23d1c4d529e16c94a705a153e62ae9060a9e7154c8914e31a9e608fc1128e30a9e753cc72d54f78482089c80254f58afe086aa79c2291c514a962b88229254930c62488c30a287450c2ae855f208142d6a79848b090242d2a79d09709064242705d4f31c06382c23f8e10a9e753cc24584811d2d53ce73a84831cdd53c6721823f1c2953be30e864aa9ab535481c94ef1c715356a6a94ef074238eaa6ad4d51c7d53be1d483af206953b65aa82a315f553aea7582a9053a2412a75c8ef0546237267ec66719f940f681e8e3f20aa0ec481c503da07a0eb41d98e38a07b390c1d7903ca83f0e4c25f4e71a83e39c2824d0491c8638ec1d18e38a09341241d583b1206953a633294e882ab1c1c37f86e102aa53a632a91f8a9cf2ac41968b16a9cb423c72b83b1215926b631b89aca9c700dc70154dd8ab207caa6dc557236553561d29044a9a7407c81083a51c6d534681f904b074a))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc5af55bd854e289a919c26324652f2e19f819c95e356f452746398df618e2568caf115a20ccc5e54af1865a2bc2adfd2ed292a56faae1c9ab05422b02ae0c33f05ad45fe33c813122fe496aadfc615052956f61538992ab77260c1568a4ea79f18ac23945f98bf217ec9e745f9a1c617e48765545aa8a0aa41538a24ab7328541538b3eab6f4bb430a559583d6016c1b2803d2b2956d614185b70406001412f55b3853a0a9c4e84c698a8231a2ad8c2a9053a0a9c4ec462d8c5a0b3a599c42916650ade30f82b6ab5b40147c9822f1f7d401611d9004ab43178c00d559b85f226caacbc27f013609da310c55f0c410e7e9a68677241645c41cf5589826245fc9a3400b80160dd23fbc671026210cc2e980bd08061fdc2514c6984ce17aa379cc6926f900a601486f2ab0f101c2c2558586e2482c1e6555d8142102c1e655558a7614cc2d454ef8b8e09e2a41c21d0fda01748ac45238a46101c8a6800d001e4e741cd5461880e0e6aa2ec7fd08c536266c4878ca8235614653540987fe329aa00d483094548de91b80e0a74704bc9d19422a7370cb491e524b801e00f492552c185ee4b029c2c24128014bae15482ad138d4ba624e8936a55b145495652c98a7614cc2d6525f8c620b12919c33504e9487630e80f127090c6618c82c4a3d30cd43764a9b97722a6a073c03f2b11038607081a301cd478e38e87c90f96217c42295550d3d1df6097877c987302bc61c822d19a13fee0dc83269d13075c15680bd25d63a22713c6c928c137e611282271c6d364e7138ffa9b1b26b43a04d7b83a64b226bbc3f107de3bda6b6c0f52b0d14b607a852d2b0d355e0e9955c83f70a740fd4d418b3e16942a44d278e0a0c9a68ad411038d33762af855321250fb61f683f91fdd31b61808a9a984714e429885a8983f0d2439985e30e2530761a381372812306634082f097cb0aec1764bc98ac647a25d9c72102625174a284a91a3f21832507c44b25a124de5488d8d19ba15645078277176601441df8d411a2a16dc6938937015e355c16e81f10f0a0b343cd87a91b26097c0048df89767283c8f14a95880e4e0a548cd27015e088c66e4a0f9b1a0d241a2933107c635ea4acc5710b2d24de05782831a29219e1b583e923292176355923290b7074c0eb899083f70bd40fd8ffa8def079404587368de7034c6b646ef8aba35dca7746c78e1e1c04306469981e2120c30e84628be7011405a45e98aa6090442a92a318f5141e2f981f2882b554c8c9955e882705a40ee819888230b248b841a58af20e5a0b8d5b5034905b60b8816c84c300f4acb41ad8d5613020d2ca0704c23064acd8411034a108497482610aca48741f7939a834b10540d281ad082612cc5484413882206b439684150d1e104c13095b30cd506b6284850b082a06941828a92834b142c28485e917d617a420a84110a16142436381a518421cac2838c1c834b105437b88670f9e216c3d885e908221bec28581a5035a142434c94b88d8f105437b85e90822098431d86f30a1606b437785092b421cac3638c208def098431d86f70dde1a6a363c6fb10b621743d888530dba1a661958333065e2b945e4913728d20ac492c8bb28bd31044285850d0e662f9420887330a1617a45f685e908221cb439984150d1e104c1308699096619aa34cc2610c761bdc28581a5035a1bbc2b2856118da01a49ff8a948bd3104439684150d1e104c130863b0dee1bbc259869b0cd6219c2b087cf034a1bbc28383570bf6374a283c2610c761bdc0d286ef0bea17e434c4415882a1044130850b0a121aa460f441588221cc428587331845104e13095b10cae0982208d5b50a16142421084112b5a2faa208ca0f0842104449b84a724bd104650795b5082206ec20a84130e0a12a426c4411878e283cada82610a1210842f484110c521b1c1b395b704c110462838261141e104421085e9078e0d9c4ac95b78a9256ce2b2959a92b356d4ad985092b6e2562208c62b09b206e40de84112ae556de50785070842119c26c81b9037a104438984ad083920ae9a8803701de20aaadaca0f096656d2507d5b30a1a283c1308c19892e566a5f2cbe518312a46285850d060a2a425f2c43717c9517e17c945eab5705cc3678326ab2715e49cb4c6dab6e564c6c5469986ae31b434c4413838a070428384210e2656e41b283910826142436395ab0b7956e625884cd082d56de1d683b318a156d6ad88260ab67098423b95b199f6566a611cc2317dd56be2b0866a8bd317a41c8841c984710dc61155ad886e457c60e55ab84c21594ad58db507aa363aad5c3d907d635f20b6c16d0049458e17f9162ab53105c20c870b25cb070425852df8376137292fc41708321c1c96f493789aa135c38392e4913705cc92f46c7926e10e444d45bd8d8e1b2c2a442618b7a56b4ad595ad0b7a09841f895a8ab5b0fa41f783f1192e486c6c755ab87d2362aad4d21f1925569e0239150941f2f6c21c8a0eab4310dc60e44118e1610442585593875e317aa40c00f290116f61f785bc8c47011404e80b48b7b16f413095930c46569cad088070f1e215467a55a788ee12248a880471991568613095932b3a37342469151008a4e6e1f88c968b7b0fa46c740958a1e142c04a85bd06bd34de1408d008c47453490f936706e630cc0368c5a84c3564c297959b0ac6) (ReplayFast.packedGroup 6 0x1d0c05b8401083e247c19688cc910b056c442486591aa22740ad89030e851db63f4829f11561da43b5876d0f922194404933508b64d1c33886d308ee1814390830506ae1a6c34f82470a9e0eac325884f0e7634ac156889091570a7c098866706c60da418288b90216127a442c15702c2232418994250562508c46347e38a9e1f8c41a47e9853e1c661b183690cce577a35bc5d50ba622ac9ff88b28c0b07240e8888488570cd415c82ce8807176c21542ab85564ad214fd5ff0c0a100c46a829f0efe25b214fd5ff0806130c14f469783f247d2201c6050d2e230c00e8363002a0d9c8ef80810e32100c45388cb110a235c2c680731ce1100e25986050d2e230c35b836306d21dfc093849f080623440e8934a8e3312cc34b860511861adc1b1836911822364451812703a2100c24f46b78e321c5c4bd44038efe100c1b28367174606ec35b85d1083e253c4598893129224b44a8858d00e60c148b246b78efe1adc45784030c761fa493f90f319de241444f858d1121241605d890527fe253c4598949125a0ab44394905920a163447c527f9146254405d95ee8fd31dfc35b8ba302ae22bc3f4833f033a02a487988c1128225a4451897b026201cc222874321fb1d4c06f50f3803a005404091df0a8e14d42a1853d06ce19c445b889712ce24cc7499602974707749da492b866e49fa457c50d0a16258a35bc6b10d721adcafa9469115e24d444c896f12e224542c691628fd31dfc20181dd06ca0d9c41687c510824ed40ab81bb02ce45ec26393ff083210848978355065e24744958ba31251131e45981311291100e00e80150102477c28787e91162250449f8933112224d409887170ce2174c21980bd03a21adc418917b101e1f0c99a84c708051fa61b2836921e63a4c1bf87e92c0a581c039889f21fa228ab03c36506d2230445f90fd8b1a131487e560586ca0da42628e7a8fd322644b788bb0fd225c2749c5470a6a150c29e8369116e25a444b896712c601cc2c68e92a1e7151c29a85430a7a0d9c879837f116e25a444b89672c0701cc2c68e84a1e70d8c1b2836721e5230e46188850efe4d2e27588989187230c453877f11a313ac45d48c3abd2007400a8081118623343bf84eb1295230e46188cb0efe13ac49a48c386c60d941b3807311860dfc73483dd1ced230e25988d10efe13ac4b146978c0a00741b1801506ca0d9c1b488c312fe236c3bf812712e6127c31d84b3128a25ac34b897d2bd2254c452808106fe01cc431c3bb1ced1a5e338871d0b1a1a5c4328863101e2114a0d895327fe24249a588a48c0b05dc01180150c09240e05e80bb120522be1b38369115d0b4e15c82d2ac030d941b4890f0e822522af2c36506d257929f3c51927cd0ade3399423056e1a6aaffc4f72bfe1dfc26f8972abff13dc27c88da91ff0d941b488f70e8223faafec36506d223a43a088deabf71c9c38d8978abf3407c81183df205157de38d9560abeb1ae435b8924abe71c941518602920725349ff8902a7f3248c44d8962837f06fc38948718f0621c29b5c55f27f131e69fc847f26d51e0e34082ee87871434285846487071a3c63c43818c3a15740f08037104603c43c2878f0ffa1184231838107061e0c1e18736853f25e4275896c826704cc223829eabe323a41bf88e49ff70ae417782ed0e0a3fea3fdc7fb0fa54ece2ad93b2abdf4ffc4834cb18e4a224c44185d303a632c2983c573260d3ffe103824e9f2b3e547ff52e5a5ca107aaf6c6670dcd57ae1b283671ba157a61b283670bc2112c20b42758152096c13a48af9176226c4574ecb86ce0da448e889b12693ade75b82411d9557964458741112d578e448801d06c600541b28453010221aa302c0b50c0957864ba84e312dd0ef61b383690779577e093849eaa670ae41684e93898a3a4a9ffc5ed06ca0d9c064841ea72b06e40d9819891bb2374153829d1111237644382a111b9433e1b283670bc2107a6e8c5e1082d24863bf8a0f06c60d941b3892106da139444c894b0d7a1b9c959863b1ba2258c1bf90cf07c6435a6e8c1d706ca0da425b8741096222ec4b88915115a04b403987210ce64ffa490c4e512691dfe0b492ee8d7b13f42728972869b233c1a6860586c60d9c350434d9ba20d344ad81692bc50d366e880a902ce24840dd88950c0a10841a695e111691816aef836506ce4904968841912c225744a3832f2a650d360ab81d702ce24840dd95df02d2255c285877f229206bc43287c101521af495c9293055a0a9c47e895d11ce45742f18733040e1814908935312220d2c1a68587272a257aaefc36506ce02ec05e95de9ba34bbc4ab8dd109d625826e8c8b52bca256c0ee8199021657a437381d306ca0da46e855e98e42257caf3c65d0dcd57861b28369025e04c4af0512b819244aaaf2d2ef2bc7137c4ab52bd857230626e8c63b0cba257c1828dd1257a5786488874112a9577e4a3912b11f95776297853b0b362a42902c68105de48149f555db82c604740cc55d9a4ea54c40cb55d78cee4bb2aeac32f0d7218129f1d3e305b14c2698481a0aba713ec5535515a2d25452ae8c713099a573e3178472ab9b0a8457a55cb85422beaad6cf850902445a802c3f907c236ca18dc5c5063609c27cad0051f2a56b2ae4c4f709e22d0aae3c4fb1331512ea48944aab770aa4add55c59636)) (q (ReplayFast.packedGroup 6 0x178c227951e8617222c0e98725055a10cc185891728de207c8a487e901c90c2e4458433004612dc48987e91d120dfc48642898512008c1b38365257a0704185857511250c2e144836906ce226c44c828900460c04443830b0972139444a430b80460ae43c182070d0252241b283690e82074c1b3889b061657ec212890112da132c2018eca884b008c3409489114a138444e428980460d941b4874106020d9c44d828907fe109495e82b903721e0c10388eb11d201fc27188ed0972238c47395f100e6116473d44e386d20d9c44d88eb09c6231419b8876884b0a241b483650e82008c340871906020bdc18582b9084a52243c181f90dd623fc265896b0f461c6c3d2882128de259425c84e712a91bae01182b90f0607e4340948903a60da41b3889b0dd657ec3be946f1036469c3d1890109c224223d1c2a123e91df6011868129124af4096836906ce226c1b28741115e25b4a4389790efa2354215812709ce256a375c02306d20d9c44d801d002a0d9425c86eb120223f422c808111f201cc1bf8e7a8dd7008c34084b905721e0c0fc92bd025a52241b483671136007400a82a123ea1e8c8d3880b0f8a1bacaa1832b05a21aac3b6c08104b11bae375871b094625cc22c896085131c64180876d00460d941b392bd038215d401182b90f0607e495e81b9025a1a04a44836906ce226c1b28741115e074c47d894b12a60a843be88cd066e0c8c12d82890f4610ac3b5810b029a01cc496477d82b6331a3b6c02327fe1df238cc30105ee008c38c93ff0eda02f4487877d91ca081c15c87828edb1db417b888a8edb0bdc180871906d2008c15c8783040e0d9c44d88eb0d02522427588f48e33008c35e86810eda522438c476d816e0d941b380bb017a15d447d4719914a1af405b836506ce13dc44487190aeb15d420f471980460da41b3889b017e25344a584b909ce251a35ec8f70176222a35ac68105e51ace22183128d631d0c3b881848a2b07e47fd44cb86ce0da49fc4425a3fe238415c887088031ad43598828869b19cc17c869a82670d941b489230e82242a011c133069a008c20088cf0efe13ac4ab440189fa008a1ddc1d11599008e1a6802311b604cc4b0877f0d790d3609980230a0613fc4b042b7a092238a0e2cff7218e0f748614023877a008c2768023026613941a68343119d055e18281d32abd008e01181c512de04cc4ab815706c60d9c8ef893506da16341f190dc838b25bc099895702ae0d8c8ef893506da16348764023838a04cc4ab802306c600541b386a1016a0d0c490429fa2ae31ea0e2c1330981055e099895f038a25fc0ab89710efe140446c41c5877a25c40abc13309ca257a099c15711460a7c1de8971056e07141dd89770e4e10044a8946f0266241c8e984e311b110060ab83bb12ee1c9c46088a303a24ffc48381330a36554c21084008267055c45183bb12ee1c9c14f82b7038a1b1419588c103a221fc1ac813312f6199c8f843bb853e0adc0e286c506561cb4a3b42b782ae230445181d1077625449ff890705420adc4bb95e912f6250491c844500e61f343ac87d0856f055c1dd927f12a2228c15b8421088e1006af5897a8777055c45180bd077625dc21882b68777055c45188c1053e0ef44b8801d002a0d941b384b312d22504040807306fe581473b42b782ae230414f83bd12e20d941b48727276222b43a0871912d2463446c41c582ae0a7c38c91ec82bf1cac5db860c82af0eec200829f0d62132c0ab84250eda10849e6881d10be1ecc41281d50e560d941b487410e3e142436984770fd204bc17f87b70f62078c026802b089e508ca0782ff0a2a0d6486785e1105e02dc0e287130cda1df434d87790c3e153c325884d0f521cdc0af82b68fd32434039888a8edb0a7c1dd840106ca0da4358874102ae10941de842126261fa2212c29f077a0eec416840082af0a7c26583650d620d9c1b495a90e561d041dd84010e3e055c1de84250eda161c41693cd103a206c42f87f3281e245448792ab230a23fa3b6c60f09970d941b486b10e820eec200829f077a0d9c8ef876d2b52132a416c4df11751fa626f891489971c7c284801d06c600541b2808122621fa4af1886b10360764458893f126a243449687f3025e19cc2e980bd0e86132c416482f86ca0d9c1b487050e0e4b923f4d3cd26fe220a3d8c1d524311db61dd84548d6312fc1ddc157053e0ef42a3801d0a6a150c1b1853d002a0d9c2598963126622dc35895e9112e02044a48073077639ac1fa8e868d63150c29e81570a6a151c25988b71266259c2c686b1003a005404046b1853e12cc49991df077a0d9c44b8e9300e63a12200c157053e10044b246058cce4602200c8bd06ca0da43a0891705fe04bc1de896d113a07442008769261a24e2200c89d1206142c3d8874310ca49640b082b128b6249a189c43d11210726ad0860c82af055c3f488a7053e0ef427688ba82af1fa414f83bd06c60da409886670802234c0e481570ed2127c0858305029d055e14f83bd0fd2100446981c9026214343d888090c0a1d0c0ab8159124a5094189891505620bfc92c4605853e100405b8667077a0d941b389352836252c71a841e88030a7c33381310fd219c4286836506ce4f9c3b686050e420c149f081532b120cac3b4876b0f622194396946d0dc61ac4362882f110a) (ReplayFast.packedGroup 6 0x556c45c431380fe04cc33e83130a690ef62ad836e86b30d64265436786ce0c4c49c436780fe1104222889c86b304cc1b18769074a423a146c7230f61020e1d5908a80ff020c03f8359051a24fc128845922750a360418359004601fc1b38251051a44ea1b3c13306ca0d8c1ac8e2508420d9c4ba845327fe0e06897853486cf0d9c011801d002a12e4040895d08f20c2a1b3c13306ca0d8c011808321160d64849856f04421a3c7db8cdd19210d66011808302660d8c2d386ab127e19e484b8719077a3d1c1b1813306d242441b3908d06ca422c1ac83811f6d0ef601180830b4e1c644ae84b912ea049c46b95e109f60ef44be471986c6008c09983690cf24244355847b212d19e601186ab02660da489c86788d7b04cc1b18365130e11fc18546798046020c2d3807f12321aac099868f06ca0d9c1b4895d096a12e44b38975117e19e409a81d50d7a4264851909d24b618742ad88110c921dbc426814f0ffa190a35ec07f0046020c2d38919096a259c09a88bf097225d449f8133074a0e8493b46b78266008c347836306ca409c80f90211a323e7229ec1331c6d020e2718015003a020c099836306ce394472a83df1cb9132e099836306ca39442658e528a6b04cc04244e389c622a435e88b089c7138c448807111c5138e03b8073110d0216393952480ff138c03f88ef117e04cc00e853506c614f400a8365127e02142d580770d66394203fc4e300460d941b487410d6e1ad48ff93ff00fd1ade0e090cf06ca0da43a0807f80fe04cc1b2876d0d6e22a444388e32be21c6235bc13306ca0a9c44b888311261adc448476d80fe04cc1b1836529a638dc44888e300e222c235bc0770d6d1da6099836306ca422c1d7909a8e3301cc72944e389c6007400a889f0102138c45f836506d21d044b3813102661c644ba872724f224fa38cc8bf0266008c1b184b9127e2574185807308f2394235bc37f1ca5138e00e80150102138a359ce530746396a2a3c13306ca150e1d283b1213d132e1d08e56861704cc1b1836506d2427484883a51cb104ce265830b004600741b1801506ca1acc09985a701024122099c01d002a0204265830b06c60d94a6a80230a8e1aac2c38133117e1adc39284cb0842180c2a188490e3220848b088bc8e33132c099802306c612e445a84790dd711ec82046b3826622a41858015003a021435986bd80ea220a359c36306ca0c2c26594d106ce38f41ef8e388aeb1a04144454789960c2c1b183652091150e265830b06c60d941b48e41208e0e9481d44e18b0e4122265c4cb09c204cc15388a889c3008c09984e10b4e007400a876c89c3220c15688be899704cc44144598046100e39785a724210c2e09988b0856f07e4127428d8e5e4842144c7291fb9052e6fc8d92826704cc0a58301110e01cc471414b829604cc00e8015010214d41b1853d06ca0a242d594eb06020ada144c133029647fc00e80150102008c1b2836905ee0c0446e88df11c638ec3a086b52be20704867414b8266007400a80810512008c2a3854306ca4ffc17b81d30602476446f88e12bfa221c471850f017a10bc1bf813100e6315474488ef0e5e178cac18e3b0696398c19f8341118a1b4447a8159035e1f04aea92ee8267007400a80810512052c17b81331ffe1fa2099c1d327fe007400a808100460d941b4828d0806579422c81332c021d0425b84b5017a10bc48b8911061613d406f88c7015252fa22cd3ff0046244c4a486812502259c15691b70b0e515a201c28d27fe008c201888d1216247c3409281085e0dfc744892888070a340e993ff003a0054040836306ca0d9c201890f111602f4217837f061639a473b83e101bd100e00e801501023ffa146c1d327fe008c1b28369123a2434448892d0e821a04940850f017a24cc270893f02621d0c156843308b1052e00e801501020a241b2836908061d040a5828d123a224447c893309c2074405d850d02621d0c3b48753029a132c49c86b329c20392265c10b00460d8c1b484b91262382c088865d119625143bf84e712690a360a5801d002a020426580230d56088414680230d1e0d8c1b48e411c72391c70a91430c3a31e2265c01d002a02041b18365051a4122152c7d124d24752146c02304b2169c897414b8296222403988f88297132c00e801501020a94271912f00e6138c44f81f902961754144888d00460d8c1b28367209253542c386ad0d561084af988411096469c3e791f5051a48e444980b706560cbc20f88a50e0e1b8a271d55900450a9626581f9028a052c1b2836908061d04144891d112224cc05d850d054a24fc27081af0f4a5384011828d0ba24d4a152c0bb054a175414687a5035e13860b08159126a1dfc46544cb803a0054040824e88b31d4c07244038512007400a808100460d8c1b282f712161fa4445890d11ee1af418587d10842111443585a712310c2e0e980230ea6452440f9339122e12dc489850d02621d0c0b08159122a1dfc463428986ce0da444d82f706021c6414488df122a222c18588f70806245c39387e9121a1acc9b14425a2961f42201c2f70512008c25b89130fd2222c38c830111be0da41b3889b122a0c2c47b82a1003a005404084b912221164720430b8046007400a836506ce4ffc487830b096e1fa4489890d01020dfc431430b80464ffc487830b1232))) (q (q (ReplayFast.packedGroup 6 0x4b7c20f426f84de05bc946494580c201740e34941837646b489f85e5083924fe1d882410c4124e60188c9a926b123496549338ab6484a3eac3bd0faa1cec8e8852922e524c60c381c6925b24b47c484851ed124b623c847b1edd24a605181c6855702f42e982aa924f0f3c1e685c309b1249614894ae924719ac49086270c52181c3048712924354e433546cf8ab207c21ebc3d70d9d15f61eb857c86c70f5c1b1491f87ae512a48ec3d72ba124661eb95ce922f0f5c68a491587ae456a489c3d724bd24461eb8c1c8d070f5c341490f87ae553a486c3d7292118be1eb862e92170f5cab9490987ae44b2483c3d7244924161eb958292070f5c941463187ae18c2480c3d7262104061eb810091170f5c44548ff87ae4aea47ec3d7254d23ee1eb918a91f30f5c8f246e987ae1ba2443c3d7110d23de1eb918e81f30f5c07c471387ae1c4a0e3c3d7038d23d673c92b729e119d61eb862f2751128e1eb86cf0735116e22d8675094523be29d85330b5523b63c3873b1a5523ae01682271abd23a630e8d5291cf267c50048e5805a08f437747b185fe0bf46a6470f845a3612380c57b0b551b1e68f83d28a8b157469f45178b1a164455a4513959e2b82288c1310f610f5e1eb85130a2e23941e543d78a8a144428b844d07ad151638787010c1a1b1c28b85130a8a0f2c473921b11d236da363c5170a2615141e583e307ba1b1c473921b1b21151638088e511ce15144748db707ba3642474c3f507c635fa1ebc3d707de0f8c6d543d79b6e0f5c6e145458a6215142a0921b1161239e4738c9907ca36da473c3fb07c6321a472c5310a26145c8d783cd22de23946c883fb18fd23961fa83f71931238e1ba8373001a45e245dc1d11175238605e85db05420a2a46fc23f047a501246ec1d321ed236e395861091b30ccc1978a3091af179c45b48d58cbe19442a448d38e56226c30848d185420a9c57d429fa6fa092414f48cf82924872466c48d239d232e1fd903e8d9f018c8c1417382e61b3c19a9466919305cc367934108e20c9a463c3d10b861b920a9c1ab02a523161a095ec86730ce41358ac90a910b4e19b82d29187157411f93931869118e0788462918316f41908174917f183445ec70b0dfe1aba45dc0bd026201cc1b490fc833b0d0c0ce457d8afa554200ac0152bb922de00a92f0916b005463440e7802a039a459c0151a81098600a82608b7b00542de48b1802a2a420b6c01502d922be00a956e82cb00540b248ad802a5482455c0152a4519ee00a867a91530054ab648a7802a498a452c0152b01228e00a94e882ab00540aa489f802a339244ec0152879226e00a8d1c91330054a584897802a3aa244ac01523cd224e00a92e291230054995488d802a4c8a2f3c0150bcd222e00a92cc90fb005443e4889802a47e22f5c0150bd51ba600a86e8910f00548dc4885802a46aa441c015234921fe00a91468273005409c4025802a00922a4c0150a9121c6098927690cb0a4413c4863a1aa388242dc1ed03d21e0a424c58f23c5079e077861f03cd21063838612837f06f40df430d83ae0c32271c3ef09c510ce38d8432905f108443346df844637e220ac6c30dbd076e0ed841483ff00ec0ff482d83ae552229ec53d1c6120a60348e7c9043453c61c431982060c6240dc5532b1d202624b8cfa8fd3076c42d47d183ae557a3e0c511183d04de09b8be48f6f112ca0a47a5867254223d1c17119791e660b88d828eff05c46df477d82e235223b7c1711ab91db60b88ce88ed305c4645471982e2370235ec1711b791ade0b88dc48d5305c46cd469b802a0084900467d860a4f5233cc30527c103ce31580f28a8f110c936453d847a53da29ac2f726b50c3e0a58f911f3a08c470a430d85420d5a0a7d3cd05fe053c40e42e18e5a467216fc30d061e0b7c170917a89c70f8c1fd8efe89c302f4ab044cb9d6e37846ef44c783820a6a219c32f2a851096180956280431094010949a885b1cac8ce4425867e53f2202c34105a10c960f681eb06720c921c0c727054e55821b4c37f0fe6202420286f5276d0d9e2129338829f19cc097876b0f66217c0a794230d36042c9974365894e0e121b1c6a30d521c4a1acc09d24a90c4e3cc91a08617005436486cd2b0104cead88afc80ff56e415682a91375008eadd8af0803b10fc213898a802b0c4c03f85f10266008c00e801506ca0d64156912f0552227444893ff110e12dc4498897010209641bf86ab0616394a1acc07f0e4a04cc1ac93ff06c622444968433017a336c45895630b0e1ada1b1c35927fe01fc392831302660d8c44e894d03ae30acaaf436386b24ffc03f8133003a0d8c00a836501020d9c449842d09c232c21b3c023096e01fc392813303ae557c3e48c2b0ed6131c97f88b286b301fc392831302660d641b38939113a240cab0807311790d6603f8133004600741b1801506d212dc25c80810a7a0d64355830b116224cc498889103a604c485a941d2abd0c2e09980230d1e0d8c1b2830b130e18741c0908b1f7200bc35e936c8703187409980230d1e0d8c1d28fb7005a11ec9b6435989c6007400a80810266008c347836306ca09540fc83590a8e3f5484985e921150d6603f8133116223e444881d30baa47548d4955e862714641b3807f0be2007400a831307020ab49ff889108a602041ac445983a6) (ReplayFast.packedGroup 6 0x17aa365d14b218d09be2f286ca8183030413751b980764ca247cc1f911f146de2c18712a3570bfca3e41e58e3a4c920aec1e502b946a61569506854b0a84152488da8ca22328d2c48f2711429698a84f909ee0c0455b43d587aa0fac85243d5a14e0f5485742c382d60b0a8d0c12724a94676ad9919c86cf110c1b3519d93760a8457b4953854e254a6b6c2d506320b623d6ccbf0f5a35b28b9c2f128ca21fa54cca9922e5392e72581e905d9464e13c918304e1463e2e2827899cb11f467290eaa31b473476b922f1da5455e8ab9024a317395c11c8fbca2b7456c1f483ef2129460e13c831704fd45ee30a8278a2f32d041828a4895330c0454c517396ae0c1452650ad847642b2453d465114d230e30e88c2a2df2ff41828a84a2c3486c12c515ba15e0fd48475157a0520fac80f514f860a0be453945d98b4e17647424329868209ea161d4fd05860ca2081c103038d3e267c48a48a29702bc112822b19a1451e18082f514d5450e6a08278a18f431c057513b8e5e1aba7dfce5107f2397268acfbf1a292c769ee94fa954b2c745524d199a32294a58ec333065a2c72552caa5156d44be15f8322a25b2fdc56d9309225933de38d8cf7238144b656d928b177d44061a090fda9fa22b47144dc5815237145db42c384d60b0c19350f98a8217142bb87129c4f389c99850f7865a2f0a0afc3410cba057c45591f0a1e743cc6f583df1be543ce1fc83e11d0d437605182708203040448c50d5915a1c4a869c2bd1111433e15e87828d0f1a1c38940158e5e00527c9c14b1f3a385c1168f929c531cac37246df8bc615fa0a5c14b0dbe08e411b8e28a18f348c1118cd6a18b18ac16b50bb86664ec285ac12f2815428608e8123004942761d38e809f9b0ea47e6509b9cde35b4724509987f63baa835c1f9043223e605788f8a0cf0c041818a82a08f0eac70f4ff7965a574c5934fdd82da135a7eac4df09f22aba7dfc4f726652b5e27d8ad69f23293417b8b0a9f130bdc5834f7581f204aa7b9c4f909e22aaa7b5cb4f09da2ac247ac8f5264d355e1828d569dff242c3354eef826219e2771ca2b14a613bc5254079805a01e2770d4e51dc20ecc1d790929dc339441d68e5a9d9714bc29d866a9d6f0ecc70d4e99874e0ea47104e7fa1f23a6488083b31cfd3a661d383a91d31233e01588ce9d533b8ca634e93a46a2c9a744c085164d3a1639780152692183435785dd11a939f62b2914c9cf748d45ac497787ae25dc0e34e798762391273bcb2d09ee2c9a2bbc5770d1938f61d28e3c947b236451e4e279c4e47aa738ce151f460e947d04e699f563e8c1d18fa09b4f369c54182f914d118d631a82d09ccb00e478e4e6392d20bc272cd4a314f139562ac94f894fb2a1451984ef14f9392e63482f09c7704bc9cc93209c6327fc29a89de9c17382c1d78e0b075243647b1848321a538964cc8073154d38364e28073165537e613982949963242c6584dc39b86093a34fc71d0d3d37a6725906b074a419a6f0c55b0abe536c7fc4dc7813a107a6e2d21b00a1370e2bd89088237052408d4dc18522093a6dfcf75074a383a6dec68b1131336e36486cd116523de1a2871311ee336a6dbc1210049366e3828d9a9b57425472e83a52141366e2e48c689b274e3c24f4d918e5618326c2c62f23b922fe39788be90831bec4204d8387ae0e726bfc67328bd357e2a981129abb23543574d5380ba0872677ccef1bd20ec4a504d49a7622c9a6a0c6150d41347e4c182f713653476a1884be9a330bdc5874d15956e13e45ac41cf839e072c4e04cef9dde3bd41d58de699d3121c2448fd899cb121c4964cdd931a0bdc4f04cdb8d921522343d2ad0d0e1522663c9a5142613ec50c4c7198e2127c25484be997b1ccc2604cb18c5e127a64dc6cd0a9132663178c9182024772645ca8b05ee2eb2643c4870912425a63fcc7f1ed638341d28f7298ff31fc1d883a31c0931fe70183ab1ec531e672b90ad0756426a634c6890d0a152262ac5c30e25245e25a89169873235416a4c359f6e3efc1d18fb8985718d4368497b92f630ac73183a11cc130ae1d483af2175307e976844e983b22b43724be59bca3b7c1d28ee08197027c0654bb9a7ae12fa5b3cb6705ee298a5dbc7030e2218325d2d3f3275e39cc1d18e7e974718547824b7f95e21c141444afd8d021aba0cad4fd037606d4454819482ab53f439581550c192bc632e8acf8e521b82566c51f11f52b2610e816510fe071a54dc4b507092a467118fef07663fd2537c1b5033129b6256871294631c1437d86ae906f0eac41b497f921618c416b497d8282071a161c2c30a9125ee8628e65074a42fa33dc67b110d25e60158d9c92ef12bc1cc497580824a824b9ca59060a2dfa4b8c0fb00490f4e2de83d292df371c9a8496d82da13624b5c5bd09a92596010887f05e625944b4c6fd0e1618424b2c96500ae02024b3cbb914de2a6a4b2c6b505e615dc2d44963853a275a4b0c4b509621bf4382870b0e1a1844487495f8aba4c024aec6d50ddd256e9a0933092af0be45d2495585422be24a9c9cd053a26da1e9c5c307a5134626881be8497092c1ab49518b7a136a190c32104e1253e2d6957f12060d14138494d868a0c2c38941fb94da29340fd8a5e82df05bc0b5802492971784a384949888602124a3d3cd23264e02365c3c70d96)) (q (ReplayFast.packedGroup 6 0x1ad40e083470b3606cc0dc93d71b061cbc34087830b42008415e88a5111216fc93f8610827b17bc2d3813d06921c2449b88210d56054419581fb23b63e4468f827b253646040398c6505ea1b54630427b888648d20fdc8210692348c6248953075e4af474441519042169c0a891db1a3e1c241a2834915e20bd462680732536451c692415190421c241a48d23189235a46aa89532302359436b89c700e6294a09ec5ef03f6181c48a8151027a0cfc46980210c0e2454352894d0d56307c13c82d50b8a077c86e8271002e027c13d48d38e5e0084318918f114905462f785a10042166c0fd86070b4e1a94443842102a20bd409e832b067e37e40a58f9109f62a844cc82a1246905462f781fb01521684010859b0c0e169c48a85bd0d4a221c4a686ab08421cbc09e832b067e28dc0a586631a92234c16a810b02a2245c5158ab10e4e485a48bd50f030905463ba876b02a24c12469d3ad122504f62f781fb0d4a00843038915129a1aac31a4067827a019a13dc917290107ee2f785a10e5e0084308915f247622240fd8f0504f608c619a9272845753541188243045638bc1d08e2c84f709ec99882c11a3507ee01085ef0b4e1cbc308915f0b42222491d85dd11a63a0419f832b029607ec8528f9083f729dc72b8e891fee01cc0fd4e818d5654ac160833505a131366268c650dae31825dcc3a11d0123fe3c186b50c6206e40d981c1114a171447f46358c6a38aa2f7c24f0bde2ee44344dc7812e371a7dfce3f1f4e415449f9038829f07540a74a69814e477a2f7c5ef04ae2c743078421097e29a422793d70bc24bb430689530e563efc1958e89253601cc85a4fbf889e4bb413b908d26260dc27c9c19324a93a269d889c094d3541474446639382571c4e345efa64629a425f93d70656161c7c9824f0bde471c1428d49089e4bb4988929b0cc601cc7df4a69a6460cac2c380a904e63e4c1278a71098212fc23b93d714d217bc21c9157089e4c949885157a2ae4af472b45ef8fd217ba992d29b0b924fbcae545ef938a17bc4d9532384fe093c9914067818e019a991d15b2afe113c976908d04ee02741e89313a62e256a988d4d3080e57e2643cc871e8e12147aa4fbf9f7e2f92986c9ff060a2622041d09301063942050c0a107a14c2621c8435138122be0da88af032d4b8e21e8084a14f4b8c774c3f707ea3ba2846d0a707ea4232853d09507ba429a982ca53145613ec52646878b8e029c1e98686a5e350344584663a27a333413c46538ca6198c2a452ef816602c4453508d87c64232972c90d01694b8e84a83fb1dbd4b7e010888323014a9e94d898292a7254c95352cda5360c142e452bd80e64a6a534d2a714d1466e5928aa709de2cb28bcd19b22f14aee317846e95a7242cad7499586020c0c4ca430795a60c1c46c52b584da02d2956c26b0a9138ae168936105b108c6118822b048638aa118ce3904623ff2953d5cd136d4a6e1508a3ea51b047437445c985422bfa136c09d04da1722917c2370486387a523ce5101a63b7a218c5e3116d07ee0fd8983148e28fc21882a12049437e006839c966702ec982405f80be069253bd48f1666270251ed38703e50f561ea909521be423a46cc8d9147a0cb453b4d19803248ba17ac2f51a3141461ee9050a507171436845818b0a1602940d59b138949fe20f844ea4ef4c2c898526daaea052a70ace1524de38e2080c101038d384e20e80c724890c3e7d38e3f047a40920a5c30f1f26052c7094285a38e0a1481251bd98d20bca2c0d3d7072e46f42c082f2a4d325ac0ba429b8bda0a6a92fc9b7087a2c9a5d4d25f14890bee17d830717510a6e064829aa4c7260c18289c4a4bf2c0c17f8b2aa4b74a6c2a44ce58af6520a534cce5203d0bf653482fd15054966389857d0d1948be00b81751289489663482ee8c9b4fac3f640f981f25162323c64d0a4a191a90ec1d32979486602793b29b6f04a46db5195928a49126bbc6d51cb920be8ca882f1aed280e305914529291e06213843f14050fb63c083eca42713e4a7652018d6a3e228ffc1910316071a6cdc70b1b351e7e01c879e8207009407fc0ff020533963108f9c925b24b42448ce49d9f1c3438186ae879716fc1e5410189a2040262ac5bf07a1232e62a88cb1d9d31561fa83f71dad0fb67e883ed1d8116fe2df8c54a3cf52548f34d0d86ea34341e851f9848a08dc7f650ada15a3ef2827c419082e4c2c0da81c127e93b469768c4087b7413c76883db1dad3b461f983d91da1413e769904f07ce415a1edc3db20a147d627c8ae0a3e3101c9ce933ca3db47b413c42f586020bd453951eda6162e8a8efd5bf23bd479e40c8712a3cb575c98551aba3560aa4a8c431d863a313e62782c4a297099c8a551d38d022232636cc6d23a6293a636c30318d916ae29c85310b5513ce27a84f315c1346e68d9330a3bf0dc4ad593309a3756ac68d4b05948e0bdc58251d9865e2c5a8a3ca43065e294a85ad3b116162d6485a8a4c9f13451c7c44b11810a5112577cb11065e2d0a28bc51715de164c55951d3860a2d6a833d0672a1547369818892a357546414e8ac0a297084c2a444e18e3613824a6c72f12991c3e026870e919f120c46748bb885e22ea863c71723550d36390834c916f4d5445b48b58a6222d25d9c3051765227e345889e9123008444845eb8042) (q (ReplayFast.packedGroup 6 0x2d542e58b5884d709ac13b46758cea50d423a50f987d240fa1e6c4cf07991d7e3ef875e9cd739cc1f18e6aa1ef39cc73583e71bcd42b610392eca103249c26b4edd890a11e482e4295a41e354c14a4c038a1214342878c02861f0c3c6aed22f2315309e61391f92159309e82a8fa7047e40924d4c9a909ee26ba47cc8f9043d0b0e00f82c304e1269e27389a695d308544464ae58a7e2ba457684eb15c903760eb933f01b91e5610c857f0f2a46da579cd5d143a13ac5114aeb95d62bcc27c8c26823f047c3744d5d89ee137c50f4c69a1020fdc76e40cb851e032a564ce011ebe090478f462d8c5a0b624f8c0f108fa375203ec74b000e01f2463c85b118d0ce60f58338845f08bcada42ef85de489a130cd0504c114fe27c89f0863b028c18e40158a7e005245ac021116925c60f68970924707a456445c18b8243e2463c6811ab923062b089228bcf0274463433981462302192c3250671131e15e8c6905e6179c26350ef89223592092c125023e009286ed139212d433e10393d68a7714ec34293eaa18b4c0c108870b114d1ba60fc80af0dd13ed651f830515fd3a0e7da926f210127c62818e82933f267c4f8832d135d4136826848908f63dfa85ac4ed16a5085e33b912b042d105e20d934d082d373e5028873131530166e7843f085230126e7ca1b084e2812252c6710262373c2524e57a2d2395a827d2eb2b7a2d72826cf8508fa445a740c2091d01224e1048892a087224c10f5035831e062447d47358a3a1cd280ed3f5083d3ff600893f694134f6425e44dd886e108c21c8a08820312ac254810082db05b426e4ff784ca0a4a130c021275a09827e6d04d2a9a391a7c4c5eb1a01313625f931718993dae98c94d88bd7482c2f54ee5aa8e031406483988bd717ac2c2852f27d13b867be83e11d693a5e25992f29d1b0cb45e24e8389da3082537d331209d250620e894114dd1a6eadb933085271a6c1494e818522224a72bd133087e10ec4fd4e4f8bd64d3271ecab5015a2712718ce31131138be54582ad131938b661482ad14511bae375903a8833106415382a913f9386e9058371225538165f082ad13e937de01780391bed19ee0f5820b052219ea6fccb5916be251c529410383f202bc0f5828f041209940814d83816202cc0124d7f83f202bc9464419936e0ab459444178832105c06394f49ad3034c7644d65894e11c22f5d20b0b0a17aca9a82929aab3a347d39055048238fa289c513066643da10bd34d042e15fc02e841e84bb09742ae917526d215126a4cfd51ed5347e2ea924e9a370744a884cef886e10e44e146458aba19148ba4c65a3c6487237dc6fb29bd3186500843f17f53136a2484d6983f51fc9a34bafa63e2d72473c4ff09fa2ada46cc8d9154a01dc03888e6974b3a5c737847b1ce928ee51d94bc963b29ec590807113e92c168ec8b58960705a426b4af5801a569253bc0ad01c128ee91585fe806b00d47604a37935a43142394a11860628ea501c5c323451e763ce8e7307f6379a4abd3d32a0643641d590ee92ab0084742492985422a8226ec5bd09b923fe4ab8bf491fb228c8c0489b91361832469d01d1c9e034c76e43a191fa4ab41d044a3881e128a467cd0526e520867fe930720691ace44186e081870f5c0e384a3018600922a1cb2b16062cb45538d7f164110c604f8928874323f492d42ef85de3f3470c42ef87420ebc70d42698d2a153c467422b974a0fec677413d872e0e6429c8268826f04dc12b813700423a1409b9349027a08ac399802110d229dc17782bd25e10ee64d28a1109de2862115c137027a1ccc11584b707723b84041844b295218321dcd0a7027a04dc12b8733242202a458e89b7148a2bd40e880bb086210842258b1f211a0ee44a99295255110c621883d4845704dc09e822b1dc2020c22590a7211a468c8d785390b860e5c1cd84a724123412115c13704ae04f43999211045610842258953211a2c741dc89b716562c7c57a92a90e42075c97a83568863027450140838106150c359422b8c1e04de09e8733004210c42d3859b0b42217425b84b90d4a2084115844b0c0e25541a38783120a221c2de88ff2a5e234c2388137034a2c149779459125a467451b4b05a5de29f4180919a92ab1a940108f8923b60db449b888709fa0bd2115c821027a10c42d384b70b421ccc010923b0c22457c44494a9228602a486791db29aa08ac9538d1f160a22ec4aa48ff804223fa410c4310d4a04f425c84b70b361684410844b0c0e429c09e87330152423404e91a3103246bc8f38541037e13648f0805090432ebc7724431886220841278a76932b265493148219042429a60ec02118392086218824f14ee04f44108baf827a1ccc30885dd22be468c1ea4a7790d24f5c25e491d85ee2eba48bc8ad23011ad6254891c88631ad4218813d0896450a218c24f122e1ad409e844b029655fc4349067234604dc2c08a3714ee29c4131843104e657b40e280b3154929de9669262946f53441f190371c7a410a48bc6b5027a093c410c44b2afe1b5e8d1908c8d6b093c09e86b50e66457c8a146b5827a052c259957f0e6618448af91852952468c1ea906724c610e4a6a92bd1d0517be1d08e04827b04f42f784438e5e5134306431f8db61b6485c427b950a0bdc5d541fb938e0cbc4da4151863e4a0a09ec5ef027a) (ReplayFast.packedGroup 6 0x2ba18fc31f21121b548434c25985a09c25dacc2505fe2ed235dc49925950ace35d82b325b13ece4068c8180b232027b2cffd101a1304a2c805700aa07744984f45a95a158431588889e5338446708f769dbb137c2758b589c2f3b94985474f8c42385c7dc92191f851bde37b874e9db70af429d4e4b8b8a4f4444385bd02a2392a437d25110dd368e30e8da296ff1c9417c867326ae1f42359c6b316fd39364fa843d17bd352e2ce82589a7b26cc2bd814a9267122c499411b847a046a66dc561277920e60228c3c8fef16bc8fd813687b31574016823d03e508be12086ee81af31ec6958ca726fa1fdc6a640059f66035c8018ecd20fa08a483f86cf000a41dc766907d01ae41fc80d90030f0a1e6c3c8822f07b240446a590708a0f20e469e428381b6336a111c2252601001680d80d720063ecc111907f0ab200143c281ff260241a43d58f44800b3b7483882831f6641fc2ac80d72006088c3cd87910ffa07dc8368523199a101c8349011007616dc957825f1db6001400491af0a0e130c09e852909421194253907a850741fc14183fb1db5352e53483350d350a0e06b90030506404476e907104e629a2479c57103fe1e1c39d87850f22157c11183b11a963ca44794c91807e30c206bcecd20fa406c06b85f720fd035e83f8f651f663b3483e80d720da23b4726804100b2020206bcf6501ae0f8c83840d780ca324480d852320ee035c06d8edb1c9a01140404f659f66406c766907d0476154c834936b0f0e1cec1ef94c920e241b41f5958720ed324683f8c911c9a01641fd880d1db53b761f1907e992301a46488ecd04b132467d98ecd20fa406c9c2906d10aa1e243d3823b269a0a04648907e9d9b3b3476d83fb20fd3b3683f921b07ea41a2744c24d010d23b62a9824110aa0eac4764e078aa623b49804ce18aa609041d5804f2439336e1d49188992b0e148b88f888947459c08a41918322128c8ff4c85994e17c4536c3ff08a126d615692370fa12506977914105e5235ea2190908fd30d0c46b86e68d6753f4394859f0b4a1aca071c7e901c5235e0518cfc8cb325048d1464f868e41ac09b43959f760f7c7e0419da3f6058e043813681471cb41ca80210146465c35586590c9e22c2051d24102c626d428f872d068633840cc92b3014609da0b1c395004249044da851f0e5a0d0c0ce80b3242206643738c1d0ac22174964857b02c6235a51ec5591479220e2b191fa872b26d41ca819c8bcf0dcc1ba852f21bd0e569208a6d004226d428f872d232e501c1a18ce10166066437285e70376059420f83950cca220a632d57b07ea0f8c7b24a6d88a24902483c03d120d0a6e895829b0bda29b41c24b8f8956071a375cedd0dd526d61a1827f0686490428f95db024e048ca9494fd030e02c46bf9275004a46ac4458137097a019e03384508e8316043a049b38442021c47a49b18ac21c4c4568efe91d30d8447449218896457a47ec2ad088a1ed2463c24d25d9226e156918b0fa121c666d88c6906f04c497f47f583a619c41828c728f870c1463247b583a201cc39083052ad255821b4c0bd22d60da43a947238c021f343ac87c32792038a220c4410e4650ba220cb550e3a2d5a146c4410519113625c844c8c930d1c43445dfa00a325464245118aba157c84b41f18aba07c43c5883f0c924d9430e9072864f40a476683e7204507ee87283e321b504d62b08920817f02fc09a89c4817f02fc30784210d1e260c193860d0e5626544e093cd103a1ecc7448663065607ec89b82b10572508c4d94327817e513209ac443017f1ccc306952d017e26f409a89c7096613f44dd4135804223f205fc021017e271c395889a817f02fc30784210da604d43068511130502fe3979211136218342f089b9017e17742e880150c1e10844db87f5118e26ca09ac5d1138e183ca968327026a177c4cc4327938a17844dc85d110e104d64e286710e2e14343da88310d7226d40b389c528d20cdc4d99281064e04d4a1045df938a19c438d85e3136217844dc85df0ba214349a48b8f106e20c494086b928664faa5c7c5e11372174430788718842203c3e19417136d20de307842103421f343e1926106fe26da288c1d30be21c54399872f138227144ca92850a222e3c7038871103a00ac2a7880b106e4d1a913c57928c128265048080a43b00b49a148c18d56230290bcad915c1484e52c82a11311053e38f814e9dab3ae46f182411da9085e33b82170d6a12c28fcc3331401478e19a910384f24cc435050b5a16a2ada31cc6fd0c7139e673c903e95b3140c2758ad8a13b170c26691989d373a6c1d9909c9d37440c1d48e9aa1f73a4488d83ab21f52fbe56f8bef09de2ff277dc3ab1df532ae7d38e3f20aa4e1482248e391c612cc65550f7896626b2060c0c1004932462fb82ae895712ac64841518c62054438950f38d8a1cb4370457d8afa0e72190d0f321ed028e05181bf0b8a0c828f0c517154e2b7c2c78adca3bf43c474e83a5220936366c691709b87370c12c51b397fa0be45d54de19bc246ca8ecc1e900ca00928e3d23515b546de7728e1a9ee30e947b851ab8e064b4a876cdab0daa261a3a3c02f0e8d3bd68768ef507ea3c5a876c3fb07ee43b2363c105014a133c363519b8aba46228c7d2132355462e2c691e2863b071c07f831ca2af2cb42818aa6a267)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12340208623227e4824a968081159a115260ec3fb07e73b141f983ef1e150fce60e87930a463bf461692cb1be2013c404800b06ea0dcc78c8f11001e00442988533079e47741ff84a118a60fcc4af4c538f0a1e2c39c883f18930e3c294887a985b125c78c8823185a12347884c2d8f1620fc6574c1d8f563ac203ec03712be4dec03e878c97eb08f49bd4079a6f6001c03c479387c61e4a4bec0ef0c3e33ca3c9c79307f63c0a3c9c97d0f252c460938db892fb25f43d58f7892fb3f9493a934f221e123488486d510c613b46fe486398ea1a6242dc65d10c51ec642d87b092431544a6446858d0a533220ac72d08290f36399892082d705ac89740a5814a0f32065c05d019524c60c681c312611a1e58891c6898f07b426341eb83d61a1a33dc3490cf51ad635a8d8492b3070c6e242ff85fe38ea02fc57900bd254e0f5914a921f10fc2148bd48cb7196caab486386821aca3d8c68111310e8689489530bb20e822b8c4fb13410e8689483a10e561ec4150857114011ec689483a10e562e042b8c12309ee533a1d0c123299e0e84150857109f22ae22b8c123299e0e8415087e909ee2e021d0d12912a656843088421074227ac3d885710fd228022b8c123299e472419785708f6344a44a98123299e26843d884fb14011ec61a08c1d02a90e8689489532b4218442108335074226843d8890f02a91ec609194cf239247e42b8d12524250e8619a912912a65684010816707421832091c7b10ae226840518a010246218a2b8c7b105422ae405185708743168c2ce83a08f63256415087b109da2de24acc95909da27e24acc5030bd22802487c33d1839218e27589f88247048c3d8833f10c5048e4a991290246169c464c2591f6609fa091c7b112a6472490981d30246218e28189a08247008420988750216049c09180b113ea12f46de90c713bd1ec615085e90ae315c45c0433b867623222f4c34105c115c6150850315720cfc27584fd16f22ddc0b485708b33140c55c457183ba33aa283c04303264b921f9cdf11daa08e476243eba1ee21e21ddce9b21f50e9e43183a71d323ada1d3d0471fb50e361c6909f0752396a1c6c3a70766394a113c4ad1dc90816a9d825883ff00b401b8e0881c71c843938bf481ab076493580e280a70b549f1938e805300141028f6e800b014c00281ff08aa45a47c24005805200147088f2d044e158c1b9914d001a07fc06a804f1eee15e41ce84b50b51089e01480051c22158c0ff8221044e1c0479840d580520014708921b1d6a03548c38f2c81ab07fc06a84551f09014e0148563229a003c0068f2d24363ad41b980051c2207fc0298f8f071a088498e87850e7212cc25c93730b52308c1f38f770ad23df40278c52871b00a42b1837303fe08d625c85ae80a73e3c0148563229a00341b980531eee15e490340539e5a00a42b1914d0022003c006921b1d6a0dcc0028e1103fe332c1d48f850966147428f84b9121e16bc2d48c23044215ec98e83e71e621e147be879107a2134c1e7930708160b6c4be402983fe332c0148e11046a3ad47c7838d243e1154298851f101a36e447d913f00a50e367c283ef1f1d01ee110808680533d047c680291d6a3e3c2fb824700d207fc1c683ab00f63dda1c6d161165101ee7c783b300f63e14ac3805387c63df2014cf8d1f1e00a47bb83f307ce014c7c241ff83fe3ad411ac3fb1f1d07fe79682051ede08d47be921b03fe38442f88f8d0c1e23b42918f76840b0fd47c741ff840a07fc7b742059f1e08141fd8eb4840b4d9c2988f8f0082001440680171a0a0f8c7be913f2a5a34320ffc36b03fe3ddc02d8205101a3ad2102c3f91f1d07fe7968f6f000a3e342f88f410076154c11d81f525465322029c5231ef900167c7938d1ede00141f58f84800b00149c68f6e800b021c110824d1e5a3d047988f5503fe1e143c88ffd26de08147bb80530ae607dc9838c9f05020b6c16e8f37000a4f8c627420580b62a544068ee080f73cb47988507040a01ec7b785231efa08d61f18f8e840b08d42b8804d005a07d43c28791040a1e343a5873900d23ddc79483ab0bd223b41c693850f62346a03dc2350ae2013401681f50f0a1e4410287870e761e343a585530762166403d895911d61c741dd4507805a3e141d98f31046a15c42838f40976b37b477d8f0a83931ccc0e44a97952e140c27b8ada952f47d45fb4a0994ca0a844cb416d801e02740b64125824a1302178c1c105e2354a14bd20f052e352c10f48f3976a2a5a176c13b05d91c261fa90508dc7437489c847b21210efe1828ab483871b8c05487ab077e070c16846e383261b8c3d58937015e07e41a388f309724eac384886891e7064c386d48124a91b8e3d589370dc60fd469a46e38dc6064c3868349231e064c05781f90e1336e412746e38e06070c38486e30e1a0d2451084f71ed51c3638887030c1a1c3405781f9010e454c09b470d8442486c0549271126e4dac3c5883f03860efc1fa8dd91aa24e942a286d907ba35c46d9864f83260d620e1cc2d0386193c6b08cd7015e312469188f325d1070e1a38a090c9e02bc0fc81c30e1a1924144866105ea13f49004c2d9412021a327ca090e121c0c1a4808722a61aac32785ae941330b4355849b0ac202bc0fc870d0086093c7dc8a090982028c9c44fb980863ff40954c2da88e) (ReplayFast.packedGroup 6 0x274421c8b768d8b274452d81d103921b141a787c90ed62bc45c289d08d8b27443628b85a5c62e1a362c6c50f921dac4e88a5b03922bc65bb8837096e2e12362c32b13a2296c0e881c906ae464438d8b87171a2aec3628af082a7054cab04b83ab4218420e4cb8b13a22ddc52d81c911fa2e220e4c4c117162ddc4e88e13170610bc52d87b5233a326c39995a1060a50ec5c28721004207242c3859d22c62d8c345889f0b021d042df8d8d09a225420aac34121fa0552709ce1309812aee5b68abb065e028c5c64e139c260f345c44e1393a22ddc5c588fd14b525b62818b4288db0094236896c9c23433c25d46558cca1954448467d865619f2700c7130d860f2a6b5cca7009e35aa6fecaab167a42ec5a14df193fa28944c988731435379e71b9027075640826c4c855005a3622358c14502921ac2566c073164d01460288acc8a0f01442834de380a2392a6ecc0511ee90a5e02882969b8b01447b24dc380a240d20c8c051032110c60288430920f014448349b180a226c214dc0510535230602888c08afb01442be40f980a203e210bc051042d12ae02884aa82a301440a84db380a2370a33ac0510ce90c76028831c8f2b01443ca410180a204026c2c05125c91ad602886b49af7014495d4ad380a22b4a061c051018507ae02881ea9ae301448ca4d3980a24962698c0511b0934660288d1898ab014462a40ff80a203fa658c05123fd326602891e68b7f01442df43cb80a20f2a2e0c0510b8131e60288efe92ff01444bf4b8f80a232c24a2c0511289248e028892287af01441eb436380a20d8a48fc051123d2466028891892270144489468380a21a0a486c051121918be028862e92170144485490980a22422481c051120503ce02880f28c630144318488b80a2222a47dc05111f5221e0288886910b0144442471380a21c4a0e3c051038d18b60288c988c530ab42239234871b0e3463c462780a22e3a1bdc33f08250b0e028872b0d86240a09ac2590ac20dec35580510ac2026c7658a412b5e18a43138135026e09cc31680431afe04ac16187c1051e077c07c4d2fa59256ba440c1c1110109c6028843104e134960e8927c95d3074c960472383ae0ab42e980bd0e461f422c1c58315d1245602889149a472034a5f4d219c36113a00fc00f003d334615894229953098c13b46f1860a52e2172c7c90f8a1ecc3dd86f105c9326e2d181c8991b19543328548990b3ecca5f4c4f840e4b6c13288a69127115484246579afe52fa00fc01f1fed0b0644988b684d70cd413f959704d6152432b82c127fa495416b4c4398860d043828e289887014439590d50c190a1e19a8286976f2edc6f183fb1c892ede93a8ac99c72280e1fa8e4492ef37ec24a8e40837f01443d78407027a113c5018977095a14740df413d880e04f249bd331203924761fa83dd220d21be2f0930b1c251b263648f5f123a25647ab46c99e3e24747ab8f610b0e1b247008ac9126e3d745db8ea5263a0f9c3c28f5b0e72148c4378c851eb129b65368ca6976f24dc7ae8f1f0d923804016858715923d8448e8f5703ea1e1439c921f0a620f8c7ad8523234650247ac493787de3d82437c6c91c023c7c48e8f570a4621ba364c27f00a23d8448e8f57126e4d9c1f18f5b0a62161c56642c3a9fa152413886c905852a3609b813294d70e94a5b49598ac6487c13f49379ec20fbc7ae491d87ea3d82437c8ed1eb10a1ea7e86811ff654cc143820f0cbe194464d405f8bc2017c6e847118c3a120c646433d867a43ca381ca190b962852191c263064606ec43746cb80a20114972464984120a4a323d0550ade4112134ce4520be418482d82691e7d177e2ef830505f229aa2efc91d151916562ac855320bd0d26a1c8454868f206c3c5883f0d2a12241a2c6d50c8d095e34a802884671e2c41f8da28387569c29992be836f35ec45c40af8aba01f2028c1b7015e07e412881b7015e07e4127938d00a106de0db83490266256402883450e221c0c1a3860d04f245548a9800f0022313c0e18051092e0b520e1c1b7069208cc09981c300a202bc0fc92cb04a508ce5db81c3a39e01420dec4ef22d906de6918051036e34c40de81b71a62070c69c805122a632a434780af19a21b2c2ae895f0f0a1e2c3d4883f1b4634bc9c8959f1a41070e0db8d310d5606dc6988051037b02bc0fc8649271a093a0dbc0af03f20d140db81bd0b0e08cc12b8d210386165416482511a4a0664552865d0c9116562c382571a42070c65493911a5e34e42a786951b46215c3c7881b19a1070e05781f9059609440e1425780a2095c24e80af05ba08cc2c381f9068e34e4767869504a22c3212bc0af05ba0ac412b859505a9095e65480af0466161c12b4595a6e2014212bc1f9068e095c2ca8c4280a3177c05480508bbf24dc1a2834924e6177a0e1cecf0c9101460e180509ac318ac95f4d51894e06926a5c14900f119362bd864c8a7707a444485e30a761b7a69ac4a71889346e34a824918f5343606991ca82330d840788118817f02fc4e14cf3809e15cc1168c9e975f2ebc5964ceb8c3e46ea665c0311995335e0bf8ed2999700ac01c8de6995f2c8415389f492530a9c4944c75839a317250fd57d134117be2f783af1ee117be2f78e08935f0ee44d784e9143d314e0ff8f250056387a616c4bd22e2369a566d1992596)) (q (ReplayFast.packedGroup 6 0x14a602882cb1a85117e02880e7059612746a140e787ae01446e58cb2800711e4001400780a20b2c3be400380061f4c3ed87390ffa1e3cac586f280070144287850b0a1a039cac583c308be117400180070a4a14a41b7838f074a1f9c3c787dd186e0b2c62347dd8fba014404382cb04424dac66a40e7900e1ffc3c787df01ce1bce57b8c0307ae014437987690d564a64652849b1b891da66628d091a151bce6018389187e1bcc62f83a3070d1bce02885610d5647ec6318c3b044200eca6e40e78ffe1f7c6018389100e1e3c02880e70de6317c61f85610d5647ec63182210aae4c0461d46f381ce1ffc3ef88070f1e1bcc67880870abe088498046f398063a241fa8d0e8d8f0e8c6e946b78a1e142c2868509182e112c60044938b7e0f3a1ebc49307ee0f5a249c0511012124c1eb4625a3d609e2282c16903ba065a249c3fb1b1d0e1e1c3822318bd0f0e31280f507850f5e0288c9707ea0f5a224c80900a10f5e4048c7c81cf0e8c5b68ddc80a3143c28586b70d8e039c028844918d60f5c8e792cb18de324c61988550f0a1ce43fe8ca719060dd41b9800d0a5e0e7434c84a7191d0f5e363805101ce2e1c3638051089231ac35b850b1709014607387690926039c90d850d24ea123402883d70a0a37246e68ced07c621546d78b8b0f09141635b959d100e1e3c2828cf510aa374a282c6b70c3a039c249850b0a1a56641f18cf119ce1bcc2918ce287af0144073849324ea1234224921b0d6e142c2868cc9198a330430e83e30de632ec2918cb680a3039c93a848d08921adc285850900a23324660959d0daa0f8c40083d71975014607392750fca01440739275091a1adc285850919da33d4ace86d507c6200467383d7902a188c0bb850480a3039c93a848d0d6e0f5c0288dcc87af00dc1eb81771b71014624980e724ea123490f853124361adc1f1959900a236ba3f2c0e70d6e142c4318c5a88931eac07342238a1e143422440e789261b1c35b80e704461f9463e8d8f091211ec6598d8719be204c3c291be90271ce4409881787c635f2409c0fd06b22ddc3748d791806340a3f2c223090a1ada111c223195a1f9467c83f5102e1adc285850906b205dc0c98d730db214145b18cce8fcb088c07386b70fba204c49987fd0fca567424983f51b9a2ddc40bc3dd1b69204e11186b70f0a208c67c47e587ea36923eec3f51991088e36386b70a16142463e8d8f0daa0f8c6be82230f0a204c282817706b2319c65942238d8e31f435b8d8f07c635f436a850b0a121f74282817706b232cc1118c9b10ad1f7635b8d8f01ce205c3c78cd284471adc3fe959d1b0e1ce42498d8f07c635f40738cb304462ddc6bc42238a1e14340278c4881cf008436386b70a1614241118c7d1b1e314436a87e507c635f4130817701ce14146598c9b102d039e285850902ee061c0c6850511f6204c3ee87fd012a56740738d868fcb088c62886c718fa1adc244847b19661f946c342238d6e121411147e5a5f232441dec05700aa24c2111ccad0fca0fd463186b707ea0ef46e98e891a1e00f42ad8d672542369460187e70f1e088c67a43bd807a1adc01c83f5077a4a846d247e58fca345c69d803b19f136361cc8cba9a771adc1fa83bd1992318c62b8da49a2f0fd46e947e58fca33e61fa8cf48fcb0fd46648c6325f23a2402d8d0f1b4a333c3f28c0299a746fc66f4933874a0e248be8932995b1b1c1fa8c96993b0fd46314095813a026c04a4c9b8f1e319e4118cde90c7218c61d4b8590c631ba3b4c47724e9124e38c849307ea1e62249c6b70d8e1da402284930f460dd4285876d10c62e12249c4990016124c35e46c78d8e0fec38c4493892654c2601c50f0a1a47da5c6c02119224dbc6e180e697171ce4291937d1b3d1b1e1fd86b707ee363c36384890f563322363c3f71b1e1b1c6d2852307ca36d2363c6c71ba60fdc6c786b70a1e1eac6648cf5006206041eb8dcd091a4b2ca088c628d8f0fdc6c79153199200c40c0915319921adc4668dcd07af32b4ace4399894e101c1cc8c030d8e147c1eb40959a2e02546be4b899b160eac6284b87891a323a5c2c48d0d792dde253813c877b0e8c1de8b6da2fa0e1a5b1c78f102d08fe11f8c3b049233c211fc23f047a317a57bc3a3070d1ade35b8dda8713143c286804f074a0e22578c23903e51ade35b83fb19391ade1fa8d950d6e0f8c6dd46b78d6e486c6eb85231b5233e469d85f711da319c90f853100a12aee175813694e3171448a48b186022a1218ec061041a0c72141c04f0505210642091808b8314c42a085c11161296e26b840b2101274620587af099a114448f8713109629c41038576926f21ac0058e8a910f075caa04853a25624da425c7330c191b164d282a7155507260e480210c06500c7428603039218a68ce85a72805180e4e88a5b03a2072401086c515e20bdc1808b6315ee1a045bb8b890e4a18a42c3859f0b4a214c5c69489110e17446698603170e212c55d87cf2a85214e314858716ee2e244e88a5b0d8a0c0457b81c905ee2d8c578828716da10cc3e588450b9617fa314c1c914b61b1417b8b630aea2e345bb8b890e4a0c0457b89d1050e2db419784330d721f1c42986290c76172c36e462996ee2e240e486c514b60bdc5b1868113a21abc3988629170d2dde0e486c514b60c042ec8af695e3) (ReplayFast.packedGroup 6 0x442a283d1151fde42bc7c190e502363a3a279c0bb01a9133e05d8886899b0084444449384a2096402c88f880030004358448180022dfa16fc00105bd11be00085b088bf00049d1444980021de2216c00126b90f5e00092b88787000497043bd80021dea0d7c001035d0e660008742871f000437c4389800220c21c3c4871e7d0e0e2438f2a86c70d8c7328fa086c700ec01b8f3a86870d0c87c905686870fd41f7903885e325c48b9429f84a2342412c423f80ae4be20c8c28f1245062e4a2821c82e32c745db4139881e071a089ce4d086a10e45094105820a2fdc56d850117bd04162798ad717c5039e2478c4481870bc48ac864c80cf1584485854880a3062c0c840078c12489c2038017034a12b4249400180a20f5c0038561000215e403388390d561e642d486090c0e363c010890b0a920f8c6be85bf095a04f2033c0e7000e000402885610af21aac2d4802107ae0414304860712161524033896b0b7a489c904800d2569019e003800100a215842bc86ab0b522174303860900420f5c28585090d6e12b44d884b319122fac5498a1d00e63272000c001000e36941eb921b07ea35e2003c00107ae01440038067269e35e2033c001000e356c6d081390762338c0338cb7090e36b2033c001000e0144061813906d61aa403483d7092a00841ee8d99013a019a061c001000e368409c8ce30712367a003c23f0efe04e422487990eda154c3b7806902e235541eb8051000e1af46b0835f0f4603a40a493c10225001e06187a3000e4dac65c83c2847f0d0c14f813900d2014428783630706358c6e4823f023611e4662849b07ba36c4203958704aa2cba1c1c36306860a7c09c80690a1e0ec4120838707060e2623c893e870f101cac38255163d0e0e1ee8dae86c70d0c14f813907ae0144287850b0a1a33c467683b1018611e4650804309362f3c4978bdb17ba0e4c2038fdc86870a7c09c80690a1a0d0c6788cd9094e0d941d8824906c50d0e09c806906860d9429e4343853e04e4034850d0686358c253836507620d8e12a8b22868701441a1835f891e34d21a1c29f027203f4083936b06861e2c1d887b9198a353c1b2810502920e0c68543438c42121c1ee8d8c853f04e403480510a1a11246c58cdf1ab2090414f8d87091e129c69a836508e2095468192f71a860b74584429f8892362c09c8cdf0482154c6ac822300a21124659849b1b1604e466f88550f0a1ff41e1845e84470524078847d26f50416028862b091e129c69a839908de0064082922d1d960e7209cc139193a3ecc1eb413980020f5c028813926e232246bc413987ae01449a78c50818712048da835a80c7005c010925500c600640218187031a030a04ac3bd25f1019e07e80430006009409b8066800703f437492548003014409c80950006123c0008223074a32741eb8051007a4dbc1c480b48447088c2248d7d07c6363a000c0950002112414f4001844611241a18d7d0a0e1f9c3f0878f0fde00021a1c09504460e8c3c942238006025409c822306860d7c1d183a518bd0d7e2248b888687014424788c10c560f5c3d7838906824eb423986b505c2182422a429f8d8e363a111c3d70272000c028848f04c20e247d94095812a000e00184491b0e0fd46e640018a1e142c2da835f0002337c1c79174812b112414f8d8f102e0f5c84e8449053e0d0c62882230fc21fbc1eb8d29012a0d8cadf83a086c7014409c83d70f5e0d8c224829f0686314411187391066363c0558d8b0ac20e1c2bd86090b510e1e028813907ae1ebc224829f0686314411187e70e9a123c35a80fd196635641218d96868704e41eb936f007a0144247862b016a0d0c28f880d1ffa513c47d434386860144247850917be13f45fb434387ae00f49b780b50a1614241a180a317d610b422a429f80a2123c09c83d7070e00f49b780b5053e0e263f488c0853f0a7c1c3807b19e24dac31087850e72300c2438768870f0a7c2a88389070e1f9c3c784ce87130144247829f0a521304028848f099a0a7c29493890aa204e422483d70a3a028c64e83890fce1e3c9b58021275a3d1435a8fce8aa3014424784cd053e14a49c4837d0a1e142c28482210aa221742d782c317d61edc5e84551853e317c67882391a6514a602886ab1ac60e1c62f87e70f1e133c1218d32899f4dac678429f853e2bdc39c88330ade1334028848f0c5604e41be83d7007a01ec01084ce853f2bdc3f3878f053e30ec6b78c4a853f2bdc39c87d30fce1e3c1ad8855053e121c650429f95ee1f9c3c788550aa20144247850d0596336414f868f1859133e49091d10be21a3c22a84512712028c44b8dc70169133626680510ac2345a266caf70fce1e3c2668ccf19e9133657b87e70f1e0f7c2668ccf19cd13360288531091e18ac09c83d70f5e46648d184cd099e102c1b186270a3e130209cc4490f32039e1fa871880070f5c00180451cfa0142001c00300a2039c659849b0271039e073800301e2562c3ff87df1806340c2838051253231446c78d590292337c2ac8bf48a0f0f5c2878d8b194e3ecc62840e7800611dc09c847d01cd0e3e2ac8d8e8273000c1eb852907861ffc40087df0fde300c04a8d030272342462841399806340c0f483d70f32010c028850f0a1a013c9be838f1b1615a442e85610d5623042d484c1097a43f428f81390a0d))) (q (q (ReplayFast.packedGroup 6 0x37cc6f78df512ba377a036c06d07f63a5224dc3cf0c0e18248e784772436454c11f91271012168c2ce8221093600142588f1d01a63a7a258c17501a60fec79f41758aba07cc3c5883f004217c475986d5147a15142d981751d41126e40491cf08ee486c8a9823f224e233411085f1093612c42718f1b1e2a15a62ac82232131138e06981811caa510c82e44b19ad23eba24dc22108d2126c078861d09623b1c36a8555100621ec276945d109912c606981811f5a1b542aa880289373ea40698ec288d306f41f580d307f6416a1f5c95f0f1620fc78983db8daa21ec2958a3c837b257c3c687650f0a1ff437781bd0d310f3e8a9921b119a20248aa800f079e4c3c4b48021122e168c2d3859d07d60de43998b8319320f6a1f5d153243623344049155001e0f3c9878969004208fc2d183eb0e661f0430885dd232622521f5ca0722f60f6c2718f0c879f4c3c0108917047e168c2d3859d0bc20f341bc8bcb15d62b9497383c70a920f3c98a830505090f3e342891b05090de65799209062726a4175c4f90a06288a11fc23f12d206b412685a30b4e4dbc7fe82eb007a259418984c1097e1ac424884690bf90c4e2d1936f047e25a42d3859d0e660f345c1938d06261ccc64c42eb8b4e08fc13c89690b460f3c26084bf05d60de41f58f0504f206b412685a30b3a47ac31c91830d350fae23383710d410de61bc93d927b50bae2d382ea879f169c39982eb97064e348c642978962103c440426d80aa32c211fcffd0c0e18240d6824d0b4e08fc644880d00ae09b49eb86830bfa2c446e2426d901a015c01e84bf097a147c6c28b1122ed08fe3038609271a06b412685a30b4e167413c94bf0a1608fc35484be847f09fc19a94bf04f23ff49b7802127ae07ec16a823f171a222c9348a950d0647aa0fdd183122505d6318854882532e0c3089485062502962d185a70b3a09342c280a512d22e0c39984c1097e281c09489610e82220403082970c2a0f546d3834b04e625ea094d317235e03ce48e81fa814b169cad081370b0a000c2d1859d044200842f8860903de0f3c094862f01e602942a441298be208842d385a3026e000cad086090b0a16740f783cf089e147c0108129040e08343a084bd171e1524052896b04da4eb42158175115a15a2136c207016602c413640f38c22113c28f862f01e509b6010820d10fe059448f41758e2609b41758175123d04a62f882210b4e168c12680032b4218242c281290b3a07bc1e7844f004205541f588c10966019c0aa81ef004202944b585c104ee0cfc51784ed0a0623ca1f5c92d093e177a079c5a70b46568400180f302aa469416a81070bf903ce2d1859d0042081c07987130b7a0fac8b8867481e7000c2d180211b3612a417480cb01e60b52052c541089e147c2c28221013a206430a8c99235e126c25480a50d1a251410382eb123d126e261809d09b248240dd8d05016a0a5c01382db0d160ba425e8477093637a43d690e90c4b3a541d290fe8937130c2ac81f30f0a1ea43fe83f52136126c7a18cbf1ed1126e0a4906517e90f3e6d5908d07ea156404e83cf1e8e16cc01b8a3d0da643b427e8503234a235a0f7d5a1089e147c09181ef211a081c10492230c2a32641e791af052e15040dd81c114b612a44e841ef8246081c6d3416d8a0628f2094c6090b4e56842ce80210d4204a4a77806682531a8430485a72b42000c2d1859d05aa18c431241259fbe3f5c1d28e228007454c2d3859d024a000c26084bf214e010c08f81df025234140f74003824a454c1e68431211a02741ac91af235a000c840412582da454c2d385a3049a167409283cd228635fc02183cd0b0a00846188d05275a0d640f7945912d60554103847709360c742b4c5690a0613ac51a830515cd15a6504830514520a845cf431d9ce253447e683f50daa40ec4728e3883df087c2f193ad208504962d385a30b3a008426084bf0922126c0928043023e077c094812103de2254682904283df048402182c72b2e09dc6db8e8100ba0c72094c043041a04fc8b8890d12e104962608491097e008413f8279024a077c9e2812902420cd4740821f266225ac68c416d8b4e168c2ce81ef0ad2010c0b684c1097e047c0108da703be04fc4868dbc82db010c01083cd1b4e083432b815518621d0425e8db702da29f41828bee8ad3169c0f7915304f215a4354c3cd1a8115a613f84bf278a369a0f7c1ef0863454c85341ef83de565c6bf925483df454c7c981c5813a4232092c189031e04944a2843104ca52ec10f41258312063c4a28124835b15a435481ad0b3a088424d848f25324dc401086ab0ac209fc13b959728d64e547fe95950d7a1824303897f04d60b3c8f582c505b607148468c651f9e00dc0f787850f220d2c38488208d7b4b444b084be8d531aa435bd36f067e51aa358d3d910191aa62b493710b931aac2d8c2790b3a1584465882f0d425684304890b23d515a6355856126e206720d6d3710d5615840ce86ab035a1ccc2b485b115a514b629686ce8b631724127938d0b6117262d385610bc629042e485b12916003461e45c9913e12f22d8c5e10d5656844608313290a46322b4c02111461cac87e86ab0ac20d0463c4551855a278a29ec2a70b9114a673081831c05143e174824e8a1b3db41fd8ea685370a6c228450b8a3e077a284c3e507f6) (ReplayFast.packedGroup 6 0x3b47cb412987ea3eb206cc005079a1ccc00385a30b3a0fd47e78fdf01b20e5a076c5a71706001411f85a30b3a07ba06dc6090962138c2a48c710b7d036625691d7002e3262001c003019f0fd40034003819e08840038003090a0fdc31083e90962018e0038005047e168c2ce8eb318ca36fc7c1809d027a101c30480d88007033c0028de1000e08fc2d185a70b3a0884010906100525684001900d00c611dc23c84c122421ccc26840639d3a18841fb870f23be0f7478d911d00c6489c88840cf8442001c9b5878b107e1e343b28005047e16742438621019e0fa41fb83dd01da477c88e8f1b2222101c5bb809d124e06c406d40ed87ba0fa40de80ed20de41d483c8b771bd103b63fc85030a89033e2d185a70b3a033c260873301da008408394530bba05d2076c0070442001424383dd07ee169c06784c1079a1ccc25e8621021608fc2d1859d004201b409486070a3e18c42a480db037a442c04e81eb124e16fc13b868b0631036e8ef9111291a06fa06cc4ad1931033e0858007000a168c2ce822108ee127c310945301b6033c00383e907ba036206dc5a30b3a001424f94530bba18dc083823f0b4e008439984b31d2e16f4389850f0aed03660108917000a08fc2d384bf262e31c42538af327e201cc30485bf1d0d033e003822108ee0014085849f26d61e343b28021122e045406784b308ce14fa067c0050216127c11f85a30b4e167401088790b7a514c2ee84bf0e6609ac389850f271d001e00280cf1196036c003823f000a033c66585a30b4e167411080210be25684350882f0c1203b448b8de10f3a0fec06c8ebd1df24c0424484690daa1e2c12e883f0a1103b600280cf0b91036e0678005047e168c2d3859d004240fc7398ef72b421a84069882f0c1203642d8891681b309e48f5862f05d5033e0038005047e088405483eb02da3f5c73984631bc243c498084890f0a1e343c5879b0eca20fc23e937b00f2045407580ed01b60364067850303060e641de864b21861fc43de827307fa0acc8e2901488fb001c0b68005047e39cc0a4909488c7001411f816d1ce63f5c2d383eb2b42001c1108021212a05242318c4308f9118e23b848f12de03c487443db8042469424787e9275a05d20b6c0070216001411085f102da37841ed8fb7212e321c36a8037260228f43c5852b0e7d0f6e010816d122e08fc002800708c60f6c6748e191fb21b540a48a8e87b705b4003810b006e0f6c27e8005125a168c2ce82210be228f42d9945305a90f6e00385f1044208fc002816d1bc24c043c5883f07b605243c6876508c6008448b85a30b3a14346ba80f121d61b5454743db806e0f6a231c00502da378411f813707d6169cad080070216168c2ce82210be211dc24f8463006e4c043c5883f0a1a0f6e1ed8e748a1b4c043c5883f0f1a1d9401b8149105604542818509947a14ac2d9864b28a63b32231c0050216127c23b8de1047e168c2d3859d1c323f3c7ec83ef0056052436a8fd112fa18247d88b8f28a616fc25482e90aed05b688083eb0b4e56840038005047e168c2ce8021234a11f423b816d0a4a15642e68e191f9e3edc7e983ef005605240788fd10c12019c48585bf022e1d743fe846308c2130c27684df094255748d7834b0aee0f347e28abb19622bb20b6c0050a1205b47db45098b3a169cad080210a12182403385b30b4646940038005047e17c40b68e191fa600ac0a480f1022e1d743b087fd1076173c36d84eb1f8a32fc1648fb08a130fbc002816d1fa111f62d38cbd15a505b6003822126021e343b280370b46169c8d295a1000a08fc2ce80210be20fbc23e90e11cde424430488c10292019c23b81150b6605b223ec00704424c043c287fd006e169cad080050b3a00842f8847d01e214248ad860900ce16cc0b68dd48a1303c423e810b000a08fc11082231baa14a427682c9197e39221f5c007000a08fc2d185a7044217c47d0903f1c7215641f58509234a40ec111901e8a130014003810b06c640fc7d082210be21b4c87e8a3d04e616dc80743eb9f421564085836303e61e2c41f83db2081001e0038005047e0fac7904007800a08fc1f5800689a303f40ba449b8c2a09da003c00509360f34399823f0b4e088479d8e031eda2e0c01685590a1a319400381f30c2a3d8c3c28f350f2233cc0528f2e893700142588f6d000a08fc2588e03005a126c63285a72b42168c2ce8221004217c41f78f670c12113c268854909c72e3c26044d18b660f1c51e86d30db62b9419f8f568963001411f83ea8937001411f8f3b07d7000c09b43cf805a538a1d4d0e721b20ea473a4379816601220dec037037905d635a8d311232254425484d080db3b1c7598f1b224e06f47894005a2a608fc2d1859d044200848aa921b239e2334404912708ee245c1e7806d093605d413c82eb0a1209e4175800507ca0fec045cfe7037a3dea002c361000a03c40c083fb07ca44442919105009e0bac80b808b0ded0bae010861506e20f342de837882eb088411f915322aa486c4668809239e11dc036849b079e181c3048021122e449c2d1859d0be20fac0ba84b11e3505d60ba82eb1d8d0fae7578ec307d63c52258c021122e473c23b921b0b46167411082eb000a15a476442eb8daa15541f181751d3e3afc13c88030c2a0f341754175837a05d2036d12700da)) (q (ReplayFast.packedGroup 6 0x4f442a5849907de143c29195a30a1a32c4311450f83fe0fbc28783e31fc1143e265921f0a5e4f4428784e300a2141e20785068a1f123426581ff068e487c2a5849907c6387479189791f8d14366298f251b3a3f221a3c3ef1fd6148c1f18fe283ff132c90f852f27a211f424c848d08ee0fbc40481ff09c6103c1a380510a0f141c284d3d100a2142c0e3450783621b2a1a3c80909320b620ffc1ff1efe445c8898347215507fe0ff802922363a440788ca3216107fe0ff86d50a0e38241178f808a0f35540de4389901e0e22271c8e3089d132e24683ef099613461f183fb1e02148c78444cb901211f424c847707de30741f183fb09a2138c2658ebf0a463b02265c4cb0379138e78785231e0d134675685231d55132e26582410b0a37b42038dea899f4d9c297939689634c2492f44ad8dfe1e5a23ec5630af24554217800d096a4dca1d9c477091a126423183b3223e448c0de8f8a88d3202488e846908ee123424c9115037a3e0a234c37306ea002c297800d19fe4452231ce951c1e06f474e43b9877226bc28089a6885f16b400185a8833b067453a43fd808a210a00ec01d150e10a44c943eba61629ba1edcfcb037a43221dec6d90d910ea62b194ab247e16a21cbc385049d0e0e01e827e86f309cca4f43699a3208721a4c087195e05c218ec1bb115d0c6652985cb149d039605d80e524424aa2185cead1ece0fe47c142eb86164dc4175430b8c760c2c965848d063211dc9c682eb056626cc18e81bd1f810c764d981bd07f63aea18ccee707f642ca185d21b1f650bae1758e5f21724e347d9909885d73f0c17590b724363bac1fd90b885d70acc12082eb21460eac42a8e070f0a17c439c8a6c85d7148c85483e321710ace1598ea307f63d4a159c2b31e8e0fd47a942b385663d3490d8f5124ea4d3c014848d05d50ace21082b285db15e413642eb8c76161c7a982eb1f6637fa175cf4f00520bac7a4852305d90bae1d5856f009e0bac39c88e9106a3ccc1ff861505db0f8c7a542eb875620cc0558f38803f007cadf42b39ea60fbc7a6426d99b6000c42e425d87520ebc5dc423f867e52fcacb80b31131035606a819104b20644642419d860a299a06ac19100423a1443480d503224d2497794be81ab21a40c8952d28d2183c2108995033a26cc7da80bb067e52fcacb8277015252bc306884b0e2a2a6496680d4833b21a41088021067e09dc13290a1059e0aec6c194be8323000c0c8833f04ba08fc16c8561033909ae181830514a50646175825d0006021c11f81370af61fa413582ed05660844136826506f20642136c72f120a09b498742b38d02000c159864c85db09ac2d08003010e08fc09b802111120af429d42eb8b42000c043823f026e00843f481b304d6306486982b38d021684397857b004224142de930f02a209b602e949684d71684397825d0006021c11f81370af6008410c86df19ca099c19f897f0a9109760018087047e195c09b423fa2a6486c5e54217aa1a3e4210ac20d05d907be52a8b6682db04c40e8807302d907ae0018840837f000c3074175915624520b6c42f06d1059681f815f87c640da09ec8d112c6270203ec54f048201f209cc0871c8504a64d58a2713fa264c4028a1a824b16344db410994e222ca076d0251c7e3cf481c811b20a5036e432801a81b313dc5a7405d8bb2017204acd0500ae09b202ec0211d0a017404a86071b8e486c2d080150e5e008448a86a50b7a001c70d841f037606d44838d71026d01760108e850c0e486c2d0815f002a017404a872f089e245435584b70b7a058c0438d7b01b21c3449680db181e1b1206dc0db163a385206dc31d29a5036619f8d7f05b1017604a866112aa166c2d0921b0c0e4b7c02e84b9089d01760b18dc70b42166c3978021122a1a9425a830b0b7a46dc3ca805d2489033e10891d280bb017410a8007083d02963908886812b01943d58005012a06340c38137070a16142578138812b019400287ab0e1a12d41c2813680cb019439784b9096a0d241c2860d26a6486c0b14065a4ea019400c93ad191246c49a9872f0032025438980210022059400a87e90c1a4f442d093750b7a04dc08481511c9d019603292750e5e00848d880950e26322405280030b3616848eb937327a204dc10b8de31c9d0296397806523621832032d27500b6019409b40958e0a19fc2be406396f6133c4fd40078e2616f462a4005812a36e2001c5a7000a000c2d88063096200140678f2b1f8208fc7118149000e0e0c6fb85a701b2568409b80030b46167411083e91f9e3fbc304958707b63f7c0928ff31a9a03c43a44063800e0fd42d384b101b2568405480030b46167405280631f0e469439583da80c712c4003822108f218841f48062814b08fc00281370962001c1f483dd014a0d942c28507080e4234743811b2215029600383dd07d2088424386210abe169c06c95a1047e001409b80030b46167401093f11b56182403383db0c4a088c0788e871baa029427c850309da0f341e38cfd1841036611f8005026e001c09484b1000e001411f822107ea0d0c38483872b0e5344310400381b2169c0028007000604a4ad085a30b3a00841fa83e91f9e036c7f740d9847e001400380030252378439983cd01b20df41fa83f71f9e3fe471181251d8e1854242802f1f320dbc3e9879119e6) (q (ReplayFast.packedGroup 6 0x9fc13c81230306005425c85bd1a41060e0a3870523f60a640e082f303f60b520a3c915120610ba091c31b122a253a06cc56306e6036425c8454800f1ab43528006821f1c8438d8c2881b3158c9b394ca81a342840cb4051803a4b2c8e7800b10120dd449b8373077600442998e7f23ba11cc3079169096e105401880510c7e10e421b8a2480a310e43814031887210dc513401d892e123400e803100a2281c25984b925a24a2439981b101a203640f5810f0872108c6e78a0a821f281c96880d920ce42f408789f313f227fc4fb89890e423174338813109924b0c4e6410f88522b542768bd081b3036408789f9140213bc4d0410f88522b545e884ef17b1036621c8423141628144c58a0d100a268a068d08109b2003c38391550c150146018848d001617843db841d03760144137846b0c1e06ec26c87050382008400588a528810286500857113f5014600580310bc210746e880a10a7214c42e180510133245421740518c1e00c672b8031097212cc00e800b217a01441ff930b013203446f889a113fe26244fb871d02620c141ab84590f92043c3b5880b10be490c9a394510b1e35aa068c43f16fa2fe45408be715ba52641828357017604c43e681b702f206ba04cc439086e37c2028c4b90966007426e890f13e6109c6f8401d803a00c624c8045179500760288563003a000c0188a071296236c54b8439062500c6028801d000645540098563001612e494487b723f64b240da915d1112048c01888db0846283428189a2803b01448aa800f008a161c246800b1cae12cc25c8c2301320f441d48c07003a301413f86710cf902669a0809880a31234022800b00a24d04068809981b202648bd40d989ae1bec26a40d1891a4d04022800b140e02661f5827880a3183c72b8497096612e4a93860f00a210e421b81291449019682990591f4e06f479e4045813201940228d06818f35fc454829880cb019404cc0451cfa1eac8bb4065a436031c47a8259008a39f431180b501320194425952d1c6a136c06890b480cb031c93a921f0c46011405a8099091a135c24c847701360ff490d88f504b2036473e800b2a4e0cd403287570306147414d81331bce09a40a38c6c830739fc74583a707760e344618792818f011473e921b00161eac93a921f091a14c406381830e0a1c1ca968a3108aa3134311833f0cb1060e26a92090c45031e90d80451cfa458447a80c6828f172c5d7879281b312e493a40d18a0613ac55740c7aa4e022e76e80d916a501b6ae48b5909fa2cf2032c4d700a30144276921680a32b645f8400b92ea002c02681ff00a20194996823b201501960ff804d00da002c028860f08d20964a8a40518c1e3fd47118a911f5a4f1c12382591651002e40481ff009a002c3d583471912487c29793d124ea11dc2a5806500a2022c28384e28117022c01490cd0306031a028c17700a2031c045c0d11f96432c7338241011503460688f8b1e56383c1de802d045d034606889791c45034601b8d9c818f3a747fc912300520904a21406d8016487c29793d10a6249d425988e3073a031c036851f1a0a240402882771dca34b2045c3db0d9101b6471800b243e14bc93a84b3073a031c00b93d10a6201143d580b5196207742098521233212b2032c00b243e152c297927508ee011402687ab068e07fc40491211fe63e1c88f803700ca12cc1c284cf073a40247198e950096005c4af87850f2231dc0369115076630bc0579189254a02d40a380d102ee11246ea406d80160d1c0ff927500ca12cc1c29009009a447c2678e951fe6202489087ab1f0e38cc4af87850f2231dc16d88e3243e14bc1ce80c709724f442998523081a147428f8d391a0a01443738b0312021d5a032c34703fe01b41a381ff00161eac7c38ff3009a447c90f85370a9649d423b804512ea3a54120845d0bc20194ac891450e5e022a032c00b03fe0d1c7f9804d223e49d44ba8e950482117440487ab1f0e487c29b854b0a5e11dc0228523081e0194045801701323f7428486e701622b92045c0b502ee3754074941f004901b672b8455222900c621c83a080170d1c0ff800b0061013623e91ce80633c4c1f891150a460f94885400b868e07fc404800b08ee126423e8031070a133c719912700da022c7958e231ff23e5c30e81e3009a0d847f3852307e23fba1b0c0f106c2023439e86428117002c24c847703fe202401884cf068e11f41c28e3300da449c045846288bb07fc47184e3140e11a2045c00b08fa126423b81ff10120fc41f284690a46022a018c00b08fa126423b834703fe2024250803108c2117478b8df3048201b222ec80903fe002c23b849908fa12840188461224e117426283e50117443488882410115131640481ff001611dc24c84a1006211f4230845d0a460fc488c824108d11176707845d1d3911867638f2b1ff21176078861d08c2201c3b389388063002c250847d093211dc0ff880926ce010402d80870a6e0884262845d1d8e3cac01883f107ca3fbc291808a898b3c6c1f883e5223a148c888445d844206f430e8f8b1d6600cc26587850ffa118422e80e9098a009404580a704f1132e1e28f3e868f129c24685e683ff25d41f781ff24ea002c1b9852f06ea00341ce84a709a107fe1f7880903fe0d1c7f8852307c63fa21a3c48d099607fc1a3921f0a5e) (ReplayFast.packedGroup 6 0xa6412083410c6a2b3a120c26904ba3edc728908b0a22013c9c29189212643b41204299801a004c00790a1008e010c32e82cd133e31a2146cee5096e0a3432e86ab04b2198a146c267094e1b8c03f8cc7049e09642d2867a84df010c13c41c38442070a134d0971f86397c8518511047229aa12ec485134a140c50c42418d1e413c45986170c8a4f0ca7f8fb6846700340f68013001e42846db804304660ab464594c504820bdc56585011775090651c8501153908ce66e823313025314280899684670bdc4ce94c50a0227a20ffc1ed03fe259c15689e683ff010c02390a683db0034009800f214236dc01f8047008604dc0f4827f04f2531419a82c7059a24940ff81c32aea19dc74281ec83ff45c425e88bf002a12ec2d08915079a0f4c35041ed90d2020c2a141e9800609620f0c4d30d4107162e38f04838749b495b41b982660964127857b043d06960a88278806b000c0434033806a00ec0198ef2806b00d47e84109988209e42a085e50211050e14f8086828339741fa8e50821b197435940f189662d32076c99700ee280206bc4210039024e04393db00b2094203ec23312bd01962b0842e80bf017c032807d20b2023612c80030d561584a65407d8686017c11081c51e7a3e9c4af87870e761e1439c855d0912019471f802b01da115c046904501264154078807d0756504c9be8ca71a56186c30c8693266a174c1c44093919a03b2046c00b0685017e076808d119a017c81c80ed08ee023404980d7090a416206bc6ab04da34bc9e782c30b5d024e076805f08ee023400880fd2a2e54f2046c05f02823cf4046809320b2122c0059038812703b41af80111cfa0d0a046c14100be3cf482a8fa70aa607840328d551c7e41141d5804f06ba00ac076845710aa32ac6c487850f1a1e1c0e8810d02861ce43a5873b0e6e035c05c8093011a0f5a0a0d05500be11dc07680651c7e3e9c6aa802d204a06e481c8047038641141d581e90d2a504a078c0651c7e41547d388550f0e1cec3c6874b0f0a1ce42a9802d03c235540768457208a191c655835d075631ec6538d2b104e035c34886930bae16d42dc846e80bf017c79e80f10282011c82a8fa7204a06940f4ce7d20b106962a980ed00ca38fc1ec86950f161e1c41f873b26ca346c80c90ef208905060328fbe81e3017c1178f3c80bf019471f805f0292409202fc0651c7e00ac07680f10ec63e9c0f49059022e03bc80c805f20aa3efc03e848d1aca411202fc14101da019471f802b01e21d8c08b80ef203218dc0f680e900be06941878a48834b3e9c0768065091a40e4a6a830f0c41017e2bc84a72a36152423a81a5078e017a0a0c0651c7e00ac078876303d2045c077901920b203b40ff84a708e212340a041ff9f4e019471f904500fa41542b1903929aa51ea03ec3ab00f907a67d380f10ec6019471f802b022e04540779019061e07fc164903920624d3c66b40f18fae1e2c07680651c7e3e9c0789059091e18ac0f4856510aa41543558c3d0b5e19ac008826d05864f3a0f4c0651c7e40e41ad91b903d24152078cfa70f160194187895e81db03b40789059092e0d0a078c0651c7e03c412e8fa681e33e9c1a1855d00ca38fc016878b107e1e343b287850ffa414c30e80ed08ee12645e98f3c81db414c0328e3f01da416430e8fa7005a15741208f3d01e2120c3a88fa701da41640328e3f04bb0f64812424180ca38fc7d3822f20aa2154117905501da416482980651c7e1e343ec87ab1a8e40e2117d153068503b60768f3d0372127481c40ed80ca38fc7d3802d061e4094085814901da473c82a881b0f1a1d2c6c0800b208907fe1b580650c423efc0f4c2ed29a901961a180412b1a01049fd807b038a4dc403241c5838a12641a141c5837254c481c41b986d60d0a0a0d03907ea415a07cc6950fa903de2bd842e80c30184021843080c3018407b808922a649140f4802504ca071413c4089849a454c0448e5104820fdc6f2408983d206cc0e0806101ee09340ff82210af609b49e89153045e02247db80f90086009404e839481f33edc9e18ebb01a612143a7408983d206cc0e08061049a07fc110857b04da4f448a9822f01f202248cd804f031e422a044c0f903fe018407b8003049a15ec13693d122a600b41208be5011209740dc814105ce081c1688341067e3dac2808d0c837306cc0dc813f096e36cc22a927727d9097623b826d000607040d9955509561b8a044c24d0af64f448a9824117ca07fc11081e90366070403080f7000609b4117810b025a07e412e898d142a0a345099403040e05044f084b70112285a12ed15304da12441fb909121da1bba07cc1e90366070403080f7044209340ff857b04da4f448a9822f01a603e45f2824183d203dc0308043004a02748a9908c81f3034c016818f1dbe010c07c802508ee1244058809d21223f7456c86ee845f3f0c72f9097130e428c288862114d611dc9bc80f981f202c485041ff849a08842bd8f9d04da4f448a9902b203e534c0c7c4850c4106260c4818f038d07ae1828a8a83c700ec6fb4039807200dc9dc41b1a05e40b41ef9032832f14e4298842e8307097445041478e4e151a091c1d50e3e146c40e880b268e1dac338924307564e9a06cc75b1a49013690d856306ee45341b9800f0022004c06c8809009a181c30481470006))))) (q (q (q (ReplayFast.packedGroup 6 0x3bbc36c9248833f01cc9688421096612e4072871703ba02f4a1d8b4502d21ed41508af924622c4c19792672a6e04b4054831d038d037e07889c701be12e452980e504d6067c5ae84b3141e2cb45a6943b166d067e25c80e514a623f459640df81e2271c5ac843d033e2d740f689c703b21c9c28d881f2292294c0548b2d0e4e076403980df0356035493c419fa5d62d6439389c7087a00846fc8e7b03b60cac17a81270cc2351416b80a9057613cc6c180b1052a2c020bdc67103a60c145d98d130247042c195841281e305ec091819f156e13ac0788aae833f05ec091850309da03c45a9417b8246239c4b68aaa81e3048c68a80f1145612e410a8999096603941828aa71c4a21cca1d81d5062624a2078c1230a0634544e380f102f6294c4e384b901ca3bbc0398b2c82f7072c1958aa502f61bb4ad5817316020ac458782f51665048e091831b09fe0c8c6a48b3d0d8627040e78a4d06720caca73817b033e1bb4ad580e515f60ac415c80bb08be2c2a19cca4d13820ce45aa9515055a48f43e68759159a29da19cc6c30c090c8e18d84ff09da0c8a192c66708290c8e2f48b3b164a26fc5258073097212cc0728b451dde0cac19692b116290c6e0918ab1118a2aac27285e9155d07560e880e503aa50a4559844b15510796182828283ab1c742f881d100e6145c8b2412389f23f547b986c31456075432d80e50e3e1814559843b283220743f5885f060a2a9c28b81e50246503c1fa8aad15460ed4233947283cb2acc0728517060a0792189ce17155108562598aac84030b246c9416f866a0ae42158201042a010c0b78d2711190c1e80582470476388a179c95b06e10b362078450858709dc0c98278857f009410488b685471b44389429b9b862bd214cc6951fe101462108050837b11ec0de4295801a4312055c3ab01550a36001886e8507109c391426f801a1922134c439121d043e392810e84bb00b4578403b80760f3a121c1d30de105fe0e0817e84830a8c68f41c38bc60a52080c1010c5900c60188c60832b08e4141417f836612aa0a6c3071549051e24786b48227051c28c8a070842395c0a6817f09e2044a0bfc6c30bc24b9c8c083c70042194c161860e829b10f427b84351401051e21a843d09be27e2072c0e52a8a051c0bf814c828f09045ab814d01462ad40a3832d25622c6a0a6cb2b01ca2d6c1208b5716be070c528814d1389051e195814702ff03945ad824116ae028c55a923d0f9a1d64528817f138a383453b414786562cac0bf80e516b61c945af81c314a2074c1aa87cb108a172c2ff8147138905fe0728b5b165611144e240e5938a090c0bf89c50a7a017c1208b5701ca2ad40518b5f02fe2bfc4e2853d032a571419580bb14a2112c7068b352bee176c4348515054906564e280bb04822d5c0518b5f0e3629440eb83550f9a1d640ca84211a4a2caa0cac24125a22d5a0bfc24116ae039455a80a316be29444e281d70e66065406a808723821f243b58b2b1c1a20dc5a584b3168255c41b6833f1cc10396072817e848710e459540e584ba2cd44e2824302ee38f41208b570e6603949088aff25261d4c3f992ab0bd22d42072c1971656271412e8b35048605dc71e824116ae29440438e0d11762d2c1348607009a03943198e6b06da50aa072c1d715fe14f407283dd1c7109a64e281d725863a3c57f853d07c6039212ec9c5048605dc71e824116ae112c98d92c30b0e2bfc94987550fd61edc528837d165638341db4243938a09045ab8429079a2cd2120c24109f22ad20cac8f106565714191928f057e03146c1819484831fa427b8b5e83872ad40bfc50316bd051e2c681470482028c5d7814d81461c94aa2844500e6559c586817f067e05347fd81c303f22bfc2ea82a4829b074458d84330f921f343b58759029a038408580a9179505fe22281d1035604c46928b4b229250c43e595c52471051e0a384410b1a2d5c99b88250f9e09040e89545129248e43f488691a3a57120a3c4410b1a2d5c99b88250f9e207c8a4881d0ed6111412081d100e64784aa29239028e34940bf81ab296909065278a510b1a2912119ca4f138601cc59441ff8ca2197c44840d9888a50b430180bb01b24bf20f6c33f1a89070e0b382b910ed06e61a094c129121e94344832480c3111444d401da39e007402f404788aa017a01fc0430022011c465402791ce01fa009c19718810046021803f001a003c0098db703da009c03090a1008e004413f82c7059a0d040dc8fff28063dac0e182a1055a140456041c38a02472a0dcd17100fe413c0dc88ef23ba070c1218ba48387140455982ad133106e625d84bd01131cc457e4061808609fc0dc802703da00fc02382c70112106404185af183201843c14089858e45c4006800f002636dc01f824f04b2022460c84bc8373009c01f8047008606e477285eb22e20de413f41b9804e07b401f804304fe0b1c8b883970265009e0f6800d0026003c850803f008600440ff81b9046609bc013828503863b948d884b703be114c06492ed072219dc12c85a50112071c19c89148387010c023803f001a07b40ff81b9246608cc0138a470386004c00790a11b6e090424293790cba0b3435588d304b22a92120ce0507ee2f92013c00d007e07b40ff81b904de099c0e18043246608cc009800f214236dc0238027051a) (ReplayFast.packedGroup 6 0xcbc1728bfe863712dc0d3cbe10352285460987b52806028c60a871b142a074419f8275179a09dc5e2825b065e1ae41a987c90f8a1dac3dd8315249a069c60688b90216104a18cc76b1016217c120c20f2486013c12042e5a5ae2f120d4c1a91429090e27b8c1481c351d474640dd81ba2b8c1218c1109ee0382121c24301ba2b8c50a807106020a9c0eb80a3259e3052121c0dd15c628540388301054e06ac1218c11014630540d495f681bb285405680dc848710f41c040e18fd2305206ec301142a0a9c0eb80dd01c245243e59297069e31d460a832d18262f1432e833c81c3285403882a701c206a621c8be081bb01c418082a718221c9c06e81ab2451043608681b9178904363f48ae3065a04343e287bb04ee096c92684f9181a0b84608410d9516090c60981a9021a01fa0d4ca8b0486304c0e9834f0602043401241a3834606a450a80bb039202f45ff92d7178a4bb40fc920b04b60c6457182db065a322c17291c12972305442d8c12863309d43f48c150e360cbc172835285af1f243d987cd066628540eb82d305ae2eb418981af0262302c86794310d16500c15c8bc4862702ec05e81c9215a2ffa16bc7c90f66511c99042d382b2056c5e28c0d066a05ccad58cd1175907ae0f58c128573075c35c843307861f12145c02106020c140128c13284e4b6ca2a8267116509d60108c8b15160c04182802518261a0411f42418e3651449a387f50ce2153c695856f0c7a20cc39d8739104e100441a85d7071d08ce7f6911b037a444a114cc8904b1089610592ec842f255c2448c7e842b06f4784417b8d821afc4598a3080cf019c353806482cf47ec3f6872f1db61334482409f813e029c20f410982f60e8204ac2632522482c227861280af000c0094055ab260e5a00fca111455004e0438055271a085412692ed00ae007c9b78055096e004a02bc24d25da4dbc00f805500ae12e40094057897a0934976936f00aa00840844055803e4e3401e8e8926de02d40ee880d11f6015c02d8055012a059c13b869b10a6114429080f30dfa1cc413488a713ce0f520e3c1dd227e071a10ac27908a22e8a00fc215007a007c2b08217000a064200fce89003e085401e821784ee0cfc683401f842a115472b938d013609cca35801f032e001421794630af21964079401f810e085404d946b08aa395c139938d0b3e03cc00f85c7227e389a10ac455271a021c1268f0504f22e8c05385c71da105963848164841f074c60f8c5c83b3469c13a828a82272fdc089894683ab1544ae1419fa26a2dc415089ee82f721ac0bd880d190221aa0bdc27904fe0cd41f58ba2827713041b2849e824b3fe409293db02763c6c1fb90f082772034092c04b00b60164882900d0ae604ec014817b024a42e4112938d1bc24c043c2879120c2327c80b819184e60b62092c17b027600a402c900d00b64414891812504524c043c687d9008a43c42438ddc82f701ec78d813b005205ec8788181027600a400691552596049423b848d288644820bdc3f71e3504ee09d86bb21e104ee1fb80051e3504962ac94f2820326cc01240f1a0520fd480f40df860a2fe2068c3f31e2d022e19b8ffb057251a410791370d9a21c2036d48100221ec2012c0f10fd203c4045806d03ba037c0b4802509fa271c52980d1209e021c06a95d9165a0db40398e5081a3294c4e3816903ba5764596808706da0492012c0df01e2022c0368a491376009407280d11642036621c87b481a3022c078806d01be00948bc89bb14922d0c03f919d010e48c43998a0f2ae22bbc5908b2f00e64b1c054879c804b2d0c38d89bb149212dc59c8b21026201cc012807f067603545779266804b077459084b716721cc438d89bb149205a4010816d2ace2cbc5838a0f167e172c06c85ed019204040e38911160604ec1e4802501660342092c0731c71037e04580df168613945a940df89fa13ac59d408b81be13dc0788125011627040bd819f03aa064410a832b03b2351409e805d00bd085652682170e36085210bc131096a2d1a10acb27149a01cc93341d9a4622c120c8c6610e5e085c0c88afc83ab049406f84f71532037c27b8125164e067c078808b1382075405d8afb035602dc59380e5149a01cc33c928f1609075638d89c103da02a44438a4d027a01cc8f48b052a6d067e09284b082f72d5489995151382049c0bd80e50cc2067c15681d72352180458282d3042d067e5aa85d515f6067c8f48b04833f2d5437a89c12a2a05ec0728661149a0ab438d95430f92202c25a8b470262067ca008b16833f27045aa82ad0e36550c3e287bb024e54540f695c101520ac49ac81a9267505ee1568a4d0f6a2c9a092c0df09d603c40cf81d90972039438b81dd024e24ac10a8125163212cc1978b4904663bba092c4b901ca1c5c0ec812703ba24ac10a81d5137e12cc4de812502f5075625c80e50e2e076409381dd1256085425c80e511fa075210ac9831496008c18c91471486293c0eb850506ae1ae421f80a90f8a180412093590f76174493d8a3e83b312e409380e5060a07620cfc0f101be13ac0ea80d5033d07661bd8a4a83ab073c592419f81e2283c25984b901ca1c5c010819f130626e44de81d328360dfc40884a50f9e1b641a9419f81e213ac0cf8a4b039f049c1bd419f941e12cc25c80e50e2e0744039819f1662)) (q (ReplayFast.packedGroup 6 0x2f5405e83a1083205ac0ae8109055a07dc0628bfb0d7205840eb871b06a61f340d380fa82c305ac156815d021207dc0ac816115ba2fcc19f843d1125069e0d78315025e096c96d8ba682c305ac15680c517f60574084815902c22b745f6833f034e104a0d6c16b055a03145fd94bf0359037e9f280df284e515445940c5868209fc3f480c483ef0cbc1968bfb0fd22b720b5c16b04ea07dc2818a0083ef07dc0b580c588320e8410586550cca1974062880d0409082e1a082d90022210a0fbc1f7298a28020fbc16b035b140c13a416b88320e8401081ad02d627aa0d6d233016603020b5c7e9140227f42e5816b034f049c27e8e0482d71fa4500832f0d720cfc07d89fd0e4a05ac20c83a122ee0b3c31d82b10dba33dc43682f70f76277c188825b25b505ae0e980fa8183098c19a816b04de03020aec33519520e82084c2ad178103f60098250819705640d7409580060e842f18d910742178c001884b0742032c2f18003066a0252065c0cb0742000c0df844f25da08246918258819706fc00183a1284e042406588ff236613ec51740cb8742509c210825103f209642898fb3019609e412d912d01fa2eac29a8bfc8213100c1d040fd89f62b7c5639479146503ee54082ad131103e66bf811d1d02525a07bc6fd095234c2070c0e1030503d624580f8805f00bc1b740f384b20402074c2f716d1032e5428a33217629fa05ac307265902ae12c8024811f16342c880e480b7017c2fb852680a71eac00040338ac603da016c07b061d006694e8712801b03a41af4001806600042f582651dca014c00682ed094e438400c91e507260b6c7e890e700be014c0438e6d005a08e42ae81f30f0a1ea402d908f00ce3d9c0d6886080cf00fc4b8405ba1ce187483180f50569006600080331dca129c87085eb04c6099402f8053010e39b400685790b0a55dc1cd900711de006414a822d21ca0b148478fd120c60b742964053a11e000400680550066023c905826504ce106c2f68001001a014c736805f00b63f44172825d0f0a1ff42bc80210942019c87380b523b203a405580fb01fa418c870861f08ca130cac240ab80b600cc047920b000200347e88579004217b4133806721ce014c05540b5800200342bc80210066023c2f6920b04ce019c873805b1fa2014c02f801101573d9c0d6886106ca4382047c001001a00cc16b805b80020034019824f00a7231c9c140338002003402f80330006004c02f800d000200cc00189850002423c02f8033049e34040068021035a00fc02a91711b7a0b1cacb4033810e4d34546400d8c1e017c2fc808f0002438c0558ef30bd6099c772800d04420a04010805f211e433c7e8803304b209441e2805b04161e343c487650f4e0abc4b392f911aa3d9c02980ad21ce45b4870400d801a017a055c05f211e0004047834b217e09cc2f5408f815609fc0478229000102ae05582311e0902ae0478259067e0984079408f80024d34004cf950049000602f80090002438c006c02504763f42000c05f000200240998009010e04dc0048001248a005c00689690c9a423c0558531011e464a055c137001200049228017001a25a432687ed0af6423c01082bd0a92069c047c0d5016900260df800100be042400990e5001200040d190e70daa017c00195271ed5002602f90e31cda43442fc88ed1fa10006000822123da3f4414090d100123ecc172824d2742401a004d0e5211e3f4412c81a321ce017c736830d0f0a1e6c172822105020c4c13990130b6e216412f90db0012193c7b381ad09124dea000cfd1010e39b402f908f046e47b4985828121a243942ac825d0f0a1e1c3c8873b03ee02ac80390e303462f3400082730522032c16882d9063603ec01f88ef239a0b12000c0871cda423c7e891ed00be08dc87290d10ab209743c3873b0156438c01681a321ce0a043c2879b009e02a41ae827720260cac1a0833f0b6e057485e825f011e000436a8a5280030004712431b80be483c1398313869642fa186c25d05cb156487242d78412475a169c42925890ae62f1884a8517478c13f427595ba0ab44d0426d84663e02121c49508e20b420f5c05f009a19ba0ecc0bb061a221c0ec87c4807300e479040c392d2030a0e5c013049d07167b5850303a9068e13686ab0af6068c009824f0b5d068e136857b034506b673681491ecd06a61fa8e5c834f071413c41a3835a202409b410d8c0e00840ba40e1891617ba066c0cd03090376045802501ba2a2a045c0e103d6022c5718a1500422a2c64583130d020a2c143942d178a0cb40ac82b903463052070c0e11826008408681a38e520d0432e817b0dc104360458a8b0346302c5718a15182a06843e4876b106e2f82070ca8b0346302c0458ae30e4203843e487cd0f66217ca28810d0b0e0b5c60a41a381162b8c28181a7182603843e487b30f9a3054086ca8b142a022c57181cb05a60d040868bad025e068c0d741a7834e216c60a41a78da6090c25b8c1081c31c8450a808b15c6072c63a81a106a6500c0708c1481172a2c3f48c150e3628545f081a900e60374012808b18224f2c1b3881d03921dac5748e111759022e06e802517c2285403987e9182a1c6c01081a70636302c09882e501162f14197827524cd0b960988be1142a01cc3f48c150e36075c5d68c8b22fe559c933837f2806) (q (ReplayFast.packedGroup 6 0x419c34584bf089605843908113010e1c14336809505b612f423b815b02ee05ac447898913ee074c09887f5041e31740db863b1aee013c3e487c528d200ac18f880b0f7627ac675832b266a1ae499d8311012204620b5c09503ae31cc31d833f063d058604a80e513fe2ff48f784e117ad056e031906702b62ff42818ade82b742f404a872118e6044c31d954a82ab1a0434587050c0a12f2042c095010a055403181bb20ce04342ba41558e4e13dc089ca0103ae02540318b2d11622a14038808702b606ec0aa872f022610a45ec91450b0e092c0fc84b9239e04da0adc063165a075c04a8421150a22c4038842506ae06ac932415582aa018c833809502b62fdc089808482b7018c59692d10842112c5428425017a2f620aac1d7012a018c83383570f9a1d64570817517b22a5c27f87b72636112c5f18bc90966233c4174113940210f45fb406382aa018c5008113015252fc0568ae0822705542ec8bfd01c6025450081d718ba1f343ac81bf0842000c9a4952d25262e043e081131509018e00193492a5a1c6c28180630e66212c3e085d102b60cac13b9597295e05aca34816082d706fc21085d901c602544d081d91571056e00193492a5a018c3e0931b0a061c6c2ec80e3012a0d443e291a702b652fc13c89a115722b5412d88e082b7000c031884b0bba4d24a9687c1037e4c6c281871b084202a48d1815b067e268492b8ab882b7025402281b080c7140c38d81bf08421764071809502b602a40b58bcd010a0254031416b8a0605ac0fb832f034d07de38d85d901c6000c11085f1012a0d4481981f71f3e1f142a686cf0f0e1cec2cb856d0ad610b40d3c4f7177d05ae0df842102aa17640718095067e1a1a0adc1bf084205542ec80e3012a52fc343412393ea27dc25989fa81bf048c1a0812301be03745fd833f0a022b72091c12317f6056c0518add05c22fb406f84e901b9056e0918bfb2bce037c260412381be13f406e40df812a037c023ce57008d037e4fe84b917f202540918add034e05ac63a87c910be202c3b587c51502073406f8bed02b6526423b84b317ce04c43fa820f2486116ca28839900d602f43f141a782462b7406f84ef17d9048e4fe84b917f22a0404a816b01462fec49d893d024612cc5f3412383a631743e4885f10161dac3e7924300e2090206fc1a701be0c945fd40df834e12cc5f389fd01be12e45408bf90e2e04c404a83050462048c0db423197f21c5c54081d1127624f404a816b2a863bbc3e487cf00e20c620d3c9fd17e610f40d3422da0ce02248ed422981ae4b2a10acba905f60bf20fbc21503ee430210ad0cb008a0fec77641f787ea432a0dac08700063ecc13c8093036a082c9a4952d037e07dc35084bf080e0dc498b951283ef00d40fb420b940e113c0dd41f7888606d60da808700064dbc0fb844b0e6618347d994950d4105860b080032a5a124a0fbc04d0125072ead6847f09163dfa0ddc1bf005a00920dac0350c1d06b600181370fee1fb43979204803f007c18083be8213122c2ad83a50e8e365a02bc057010d014e43381ad1d823c3c0168ef30aba014c784810922a63ab44af81b50f0a1e2c3fe883f0e21014e78781bb00a5042678780539e16014c08441bb919a3bca029c02d00a63ab44af87850ffa06d42ae878b107e1c4478481cb03ee129c0dd41f792be1e2c41f855d08e23b645d093648377161c0298ead1de606d40dd41cb80a6122475641bba5962ed20dac02d1de6123410a41ad90123bca0d3c095008d05d605682d282d7038ca594163a0ce03ee6d3820701c603ea0b0c0032421038e6d3906702c625cc04a8161261a05ac07194a509e648d405494c282d74c340b08da720ce058c4b98003263639642ed825103f2096403482a482c7000ca134161a0ce4c340b0843f2965058621081be82bb060424484a312bd042604a805e81df03bc8dd85250f3d03164f482f7132d01f62ae807c814300441784095818a0254050815d1f2a0e84084915722ba06d40dd802111524ed20aec3a1018a025405088b5010e45740e08021026e052c0268563243626dc52291bd23fa0a12084c3a1018a02842f18095258636440268162814303141d080a102120572050c16102ea031404a816b034e068c26080a1054e13ec0d68aa681431b4c05081ad824e45da0d3c6d3018a02540b0808711ea39da0bac0c5012a06b44fd416b818a0e843979211074203140b085e3012a00840ba815d02d603540d781a7035906be4db8301131106b61538b26834f031404a82a72ba505ae06283a10bc6245401085a10b3616f40b0816b096a46dc227930e82d71cbcab890a700ba46120b0c0c5012a0e842f180210e66058425b84b9069255c415c859b0b42068c48a86a50b7a35ec37185e301aa476c981892d007e520417841618742031404a90670bc60ae40cb8883079a18cc846415d818a025459682a7140104262f18d9101fb068ca9340fb8396509a06fc50315b9031601083a1083205ac0eb82ad02ba04240fb80c517f603f43dd87c5238206bc13380df01f503f60b582ad08320e840b081a7035e370414880fc834f00841d0841902d60ab40d6816102ba04240fb80c517f6069c0d7d2db27c9069e35c825b04e64a2c1888add0562031c167416182d6057408482ad018a2fec35c81f70742058418a825b2416) (ReplayFast.packedGroup 6 0x11409b802708ee02440d084a1005e19dc0159505018f03548528a98805f183c21081a1209200ac10a8189203e40a481390210aae1fec0174027808a069c01381a1018e03c20d3c02701aa03c2013c1a10046009c0488ecb0982178c032884a804f009c06a81a1004e031e8bc84ff003d009e0638189034e4e2c01383cd032e1b5a013c1a10046031c2f192231a0a082c01382732415069e0d080230bc6488c048860f109620a42108dfd24aa17cc64340c78342008c2f180c722ed069662c8dde834306d40f4418b810e0622014c18900ae00a40c48fb3214d00a60c4818b126a00a2016d38d012500a635d9371271a4b2c06b802d0051062e0c487ab05d5062672e818907f637920c4c1a9008a3942068c79301a20f948864151933e10e4289414d8d7249ea0a5c05120790506182820e81ef1c2c07b4125824a3a7200dc01b004504fe1958e2a8247131c091413d83820a5a099c23d044504ae4cb807514a5008601f8020823f13740d380de82270a6c97c40e181c20002033c0150b5d008e00a8067004604cc0d1808712b2065c09b87ed248a54cc6614067804a3e540119597256e0e0c923858326bd008e08980670682140c011406782260cfc0334113854e0a741a08335067e56c41958015133627744e589db060614040e48113096613ec09e411383421f140e6801513b61c844e98671085a174427d89d71096161c689410d8966274a033caa105422662011cb010542271a00ac015004604ca01ac045297d008e0118100804f0b4403382d88047009c01182c704ee009c01182c705960054132826300ce0a544778e2a8047008c01a807f84e6068c16c4035804e32d40138023010e486c9058015006a12dc00a84b900fe033e238892c806b113c8988d5d0049008e00a81a305b20d04827832b22ee48cc01382b1217a008c13c825b004a0aa415389ef0d720c4418083c0804f009c0d182d4804f068c01a802705a209cc19f808724364eb49058011002a1a3c149812b073e11dc25c8c31089a44c404a830f030607c417740358cba1012013d153002a004ca5f8015006a4bb40a58027089a20ba01ac27904ca52fc9198011019e55d4432801515ea00d411a81de806b55d42bd818b1a32078448a40158e5e005408f805d12aa16840868607006a04fc352804d122a044c09b810504f209941338151297e056c00880cf0a160da209fc11f00ba255430381a3006a04342d080150e5e1a940268915035a04140d2411f8e5e06ec8c2915f012a047c14e82a70846273a08fc1bb01820252061d12b0415016e0dd8012805300a413680c30282047a014c029027e3fc47f58fed0a9e368c42788510e7620ec7f786d500f6016a09fc029027e309c119413f80f6154c014904d027e00dc0fa878b107e01f41a291148053413415980291f023dfc4618f248187030c7f6414184da154c09f8695037a42aa09fd11713e206047d98052823f095c15940c385323ef2021ca85165a01c45004003a2a6010c2d086ad0006021c09b86110e0e178c0b34043a2a620bc001808722a604dc0c4811f0af6010c25f81df2342005c486813f0439010e001808722a604dc2bd80430312048443e811f012211dc0d1873309664a248c28385036608640619533035e23640a68140835f25ec8338e828313000c0439153026e068c25e84c1031206bc02192d1294d06be399857b032e000c0c4918504fa086410d9431293906262bd82c722e255d49ef8d5303122bd2061c57b00060b1c1398e63241e15fc061403b851e224201cc1e3007600e20d3c269084e27ca045c08b086e10fc4fa419ba1ea18820ccc45109ba0002060c4b119de108c21c83cd1371008601080c082f700840bd417580420afa0b8c021191905be010816e800f008400340c78042031a0b5c021047d0586010846c82b7008461c4155804236f2091c021244904660108db68227008447b4105804216f2073c021115102f6010888a813300844424081a03e3e8411e8e38807b021c04c84b71ffa039c3518081008200f4398936f0d4216fc62a9341007a09e4925828f03fd0206043808100b202660d1825080c7018c06f409186821b9ca4981a31b21021619f81dd02d202140cc812725f5021619f819b0332576c374894080570214031809503760264347872120ce00ac0da81050896028c2c08113012226dc4c481d318ba1f2442f80952042025471b868f0be23e744d98d3d11da0194a28902b0c7e048a048c7210376112c031868f20ce02540488887015240a41f3917b204502460318095089602f453c8091163d04160318095020900ae0318085012a021c0158105964e04144fd402b8376112c399809900c61a3c8338095010e1c840158e37143e018c04380952052008428184ff07c6044c0b89023113a380204cc08500c606ec010809913fe27ec02e81af0972429c8e78e84813302140318095036a02645938105812229fa04cc099036a06ec22580a3020a12e40318155023200920aaca8509fa29ea08cc09501210416031906702c102660318095010e0264072809115050266015872f01321abc08c86610512041208cc72f0d5e06ec02e8095097233ec4654099837601743978063010e025401085a10b36181c086894d013216f42898a7d01223a4c22583cb03d50246180920c805706ec0aa80630d02)))) (q (q (ReplayFast.packedGroup 6 0x10c458800b012200c471c83f91369026603a80ec80a3024446540358fd206840c9803509660142041d20b018501460ee833f03da049caed80b308260b0442386ff037500d63f481930342014401a809501060264062c68102d5026604c82f7018a0ab405c4083867e12dc7728083007e04740738243058207fc9df83770dc5020e19f827f05b201140d18fb30105026605f82ad132d00d63f48193034200d404c803f023a0b043858021067e313c7158533032a050c0d7409983460a7a01ac035067e026201ac7e900a20cfcae08413006a26b4496405180a2037204cc7e9034207740c9827f016609dc20991f30346026412995db146e0b0438586b10979026605981dd04120a3c04c84bc8377077406185208297017c0a5801d803a0d0a0dac4b300aa06d20ccc5cb0015000e0018198836b000c11a40df8006037a0cfc003033d06ce00181c48363000c26e40dd800603720d7c0030409043e001810e835b000c71741a98006532a094c0030251069e0018bae834b000c0ea41a18006413a0cac0032aa9064e0018f6a831f000c39a418d8006395a0c3c0030e0100c600180308303000c7164173800623ba0b3c0030b55058e001937682bf000ca01415d8006535a0a6c003130904ee0018a20826f000c568413380062e6a095c00322d104960018c06823f000c2d7411b80062982079c003144903c60018a2681c7000c4ec40d780062dc206ac003172903460018ac0818f000c5b240c38006114205fc003153902e60018bba816b000c5ce40af800630a2050c00317210246005807d009a0fbc02f408b8bea002a03ec09301e5019e001845480cb02ec05c929e808f000c023405d804a000c15482a7135501461568a188097000c045402f800626145cd82ff13c900ae1179153105e00dc04a9153034600bc139802b049e0b1c64a402b9bc20bbc02583e907de00aa025c00107ea4fc2017c02f006f000c033402f849e00446bf8842805739cc0ca90d6804f000c08f401f91960d0c0b2809d06b2009cadf8193031a061c161849b14d20bcc20584910c6e189a00bc00b001a057c00688cb0102009c009c24f004900361fa800b802641840058e45001a068c0a140138006002c72280171f5a002c722800d18ae412c04382210d7640fc1d1818e8017002c03480b50155002e0058fad002640fc0d19061205208f40c74013a2a60032005c00b207e1eac006400b80d20daca6888cb001a0dac0058164801b007c79f80131c8a40a40a48fad047a00ac82f859519c2412c0228ed7026605740c0905b20c200346af402b8006004c72290291f5a08f400f8f3f0346158c83094cb0d1e01f4466905a803f000c00f90290026391479f903f29a239e41d7905f00be3eb408d905b06ca35442538047059a093c206851f046a1474316401f9e7e004c722902902923eb411e801f0056417c12c881b19c21e2c82587b9269a19dc16d83090d1e058a015c0131c8a08f479f8149034641849a280af0906012c027905b26ea412a00fcfad1c8a4004475859503463952009c0030026021c1108f3f20be3eb401b8d1126de417c79f801f012640fc1c381651bba47c4825401f80be08a41a140178026417a005c359058633341a14003800600ac00b801f227a01340d093492a5a0c9c01187c10006002c061402b8006007c3508017009a000c00f80d10056068412480248057005c001801f036a0c840269349003e000c0da80170642013401588df003e0694711402b8006007c0da83210342005c0269405101244ec07286951bea20f409240178376000c00f81a1002e105c1058ef11d52202402880d7239e08b200bc1bb003e000c0da8ea9026e202402880d7239e038c45e951c800706d4015805d00ca005c20381a1269a00ac001800b03460f3491d802e802f00ac032828d009a15ec0da85e1003e068400b87ed2af202442d090a7034221a200bc1a100ca00ac146804d0816112c2bd81b50bc2005c9078e1b014e02442d0943e802f00ac032828d009a15ec0da85e1003e06849228017012214c46204091800e1fda015c1b511ea00aa032c01f22f5017609b804d0376035c8e7402f82764c2a00fc1a1010e007a015c1a10049007e00f805d0e5e184400f802b0b42068438385e302ce486c09b402b92aa007a013cd7f06b1007e01781a120ce00ac01381a1008a04dc2bd8065005e024400f8081208240fc07286d504d5007e0158027005e280c06a8091015206841d781bb10d2007c4ca860700ea01cc072812b1dc61c84199929702e6495c92987c514863ed43dd814c805f00ac02280f08057011409b80270af6068401181a30056070c1398263259238aa015c1a10046178c91180270346011409b802b01aa00bc174925505a900be013802b008a065c0d181a10046178c9118137042202840c8920b23463f3c11b80248057062402281370342008c10885e32446009c0d18281012217c48fd80950a9600ac9e189871b5608e412e87890f4e0abc03986d5025500ae01185eb044e09cc05082d8804f011409b8091034217c43078027004600ac905809504e6098c4d980bf005e062404180732b0e451c841402f8342009c01193492a5a1f0404880c680574d24a9681a1004e008c3e0820a804f183c2108045026e068401383cd1096161436f90490055009e25f860f0842) (ReplayFast.packedGroup 6 0x5c0198a9b22a2003c8a981a305aa01140c3857b0036460c05989251229005e02685630066061c8a981a305aa0b6400b801b808a09e200bc1a30af60c5c1f580b302c62452008c01f00fa093c00b8011003603e400d807d003e0964015824f002e00442858021000e113c01780c91bb1008603e801f04b200ac2858017002230c400d8fff0042093c104857b0346454c2c3810b032a549c09f802f2902376425e80b7051e04f413c866d0e0a02a40b0809700e201ac51786e3006101c60ce86e3017101ae85e8fff02b206143ba87710ee6217c1cc87c700d601c40c0808b0d3d01ae85e806b00fd025e0c48ba50bbd01fe28081ac80d705148e0402f802e00440908e810105006e03e801f04b200ac127857b002e00bc10f8657034a01b408c807f003601acacb809d01360b1c04b80c3192a107a03fd5290972064c27d813a80db0044a40806d02aa12f2017c01f00fa093c017865715e900be00f807d049e083412c802b03f2005c0858127217a00bc25c806680fb015c0a1401f820200dc00bc01700fa007a03bc5cb0085005e02b9153002d018e03a807700dd00c61dc82ad01b9001e06184b71dca482c11285ed2256027c12c85a5000d009e2108031096e009a018c0310842052c031807f017602fc97681f92616385c9058267095e4b5c856841b0192028c0e38151087e38c205fc0a30086018c09287810c7e03eca9f869d03a601ba05dc4210966009e70b80268063025421080a3006206c470b84b309fa012a02ec27305620b1c02280bf0176482c9d6833500ba4b6c10082c50bbe150436b405d8146017428181a081770cd405d40bfa75a09cc02282c7014611dc49690f50c6e477425386b7012a085c08f85fd25b606ca05dc0a3033e057c0d2814d0266064c259849f0662057422b92d50f7d02e606e8bc713da0ab4aa540b382f617140828c2a815f35b4484406f815e265c0378981014613e44c840af80de140c4c0406f80de1fa44cb406f80de0cfc27e898d024e104c275898e80df13dc4c8404f83ae0d5c3e4885f10161dac098924328a21fd40a0933508b2013c037858907161d7c8b640a38e5a0d0495886e505c21b9c05188c5015e0ca41b8929d001e4a1c35040af8e5a0d0437286c1256254ac051c341118a1cb405186e70dca1b043328171015e02cc9d6870d059e480c109812281670ca4057c3410dce199439686e52566524c051827f04ca1afc9d69255059e480c4a992dc814f164c01240998d420144203822b0129022e8a7943680ff17ec04540718326060405f80b9179a04dc46e406b840e00cc0cb82791882029c3504043950a01ac021916f116209ec1438b2c80d7010c50081d100fe2fdc06f8095178601ac570916f116209ec289939b165a1f243e687c509721dac8d38be3015e04445f48131013252d2035c07f000a2fda021c0431402037c04a872500620362021ca0100d6037c04a87250fa21f24405885f00e22ff402180b317d21fd40a0933528a2187414187e28167010c5f1807f09662fda021c07117fa025406f80430baa28043e887c5234e47540fc87c910be1ecc8e18725017607444a18d5717d24f5c5d5834d025e508c0fe84810c8206dc16f85bb03cd01c650080df0fa21f243b581d100fe2fdc25b84b917d22f8c062919e808700c406f87251702010c03f8bf7012a01c45fe80b3036e12e45f180c582220312038c0df00fe2fdc04a87c300e203160028ae080e3037c2c58a010fa21f2442f87b30ed62e04035804300e201a4059925d1ffe2eac339834d05c64c8469f8745040502ce096812f02622eac5f4868b273d02be50080df012a4f5c86781f92aca2e0204cc77702b20334065407f8a3202540234035808e00163f48035000a01fc04c8a29015e2ff43928073088a03640578a2917fa1114039830105ee03945de80b3181242b45cf85d52ad60a942c39446816702bc514844500e607440b6916b18361d4c86793d7234e1a5c5cf4099806a03143f4807f060a001408781d306ae02648c587c31092069c01a80910fd2280402f8005021e01fc0e983570f9a1d640ee8051015202c4059929302ca2e043d7833f2bb605d206cc1d306ae1f243b58152818b1fa401840998fd200d403f80f101b2037a03fc0350fd202fc5428997088a017c06180350fd202fc5428997088a001454f858d00fe09ac17c8a73215a299405d956b0f4201a415b407f8fd202fc5428997000a018454f4005897200d43f480e717c601fc048809901da00140628188800b12e4089800504fd03b608e8dfa813300d43f480e7012212e45f180990216047419f80ed04ed03163f480e70132031413d40ed8fd2093ca5f8657026a0642073c0e700ff01a404c833f049e52fc12c82770cae01fa073c099006a039c076818902d612dc09c8e3902ce121c23c897682d712e43f482f7018a2ec20b3ce47090a38e209cc0350121047601e90f481db12e401a87e9005a00f407680dd14321c94ab38bb100ae0222073c4b9006a1fa454780e7259603b601e84b7097243d408982430dd5039e3f484b9151e00d4048836d1c71026639880350fd2021c07380250132062417a868101da02fc4cb87250b2220b40eb8085055604e45328a8902ce05cc90585ed04c60a8a076c7e9010e039c012809906020622073c087006a1fa406f8b2d1402)) (q (ReplayFast.packedGroup 6 0x93c044803d1f12018c2278064807b093c028833f04e6013c025803d007e04646ec403d809a093c2cf800f009201cc0ad4031849a01ac2278a0700b500be004800f005e015c127803d1a6e01fc00884b9096e068c018807c807b015c19f800f097212dc02a807f00fa01b40d18030805f0cfca948083008d003602b800991920cd412c80931f66003412c800900b24be47fe803d005d008601d82bb00f100261288008800f0a040104005800e0012000c0012429022e14080ae807700ec00240899ffe0012042c0011cd1020e14081b281030004a80407f800239c203ec2810c5101ee140827080f30a0461240778bd60012039c103000901c60008c3480df509c002406ba5da0012034c28102bd019600082ee80c7482c002406180023c9a029c0011f5501461048004809f0a3c002404d84ce0012025c265000901160008fa08083000478e403980023e6a01bc0011f3900d60008fae80670004710402d80023ae2013c0011f45007e0008fa4801b000403383ec8003007c0068001004d00a60318024804f004416a401f8022008c000808d05a9000600f8001001e040200fc001001e008c12c40138346007a000c0110026000400682d88027008c12c81a3003e00060088000801b008c01288f51a7a2172000c2c90002000e04a80df008e002c05180768003008c000822111ea009c01b800c800300a4000800d006e0004009800d00060db413980408027004c00180292a4e09cc0008de100460cfc016803303960d9407040338046052c01c81f30f1620fc9d681b30046081c2f585fd0306185c9dd8194805b000c139836d005900060128341067e0cd4000847721ea24b4083863702fe03dc9c7939f006900060018001084206446f080a9006601060418341067e064c0d2815f09f604ec25c805c8067008c01c81f30f1a1d943c2879b00163cec807901f1c72052408b811500f205f40bc80eb00ca0f5a000c341067e0cd400181910026008c000814b005a00cc96d8035832614040d24033a71e3e24705402d8046052c1a0833f086e10e40d8804b0256482c25984b9025204ca014c0230155004e0118012804f008c0408239046e0622001c0230006088447a80371195000e0018027012a066a013c0230f3a3ba46f0804906da01441d883af004e019c061851f0d423bd42058409006e03fc160828a804f014c18580d31a95000e001809500a1000e011804900060144013800100ce147c3508099081600dc07f824f04f23a0414540278046063406080272306440a011c011005a015c7d9827f067e008c0518057006601a401a80290116140c517403580f6009402b94271f660a2a019cffd007a0b6419a802e8063033c16a402f85aa22f439880891225008e017804500f600bc0208e7d00ae011c13c8025004609447fe8e80805f015c033802b9f6620ba010c0210275006613c89250ace0b540fd863112a60ba400c402385b204ec8bb83410043069427d8192800b0084002802f0046297a010c005014600c40158a65004228b40e784eb14b9008600280a302ee0082018c005005e298a015c005006a00ac018806100dd00c60028a58805700bc0f781c9005600142808a2d010a139c52e402b81462994002c02b0146001401a89dd005e01aa015c005005e008c018802b0fd22afa015c02f0046275c01a843f0066055c3e4876b000a00c41a08305027602b405281ab24ba00aa002c02f00460134275807300e2140c002807d096600d447e8305055a1c940e78abd03ca013a03ec03511fa2de2039c503039200d403882ad03a6139c002830511fa18fc639867316c22de40428ab8800b00d403882ad03a600bc002802515862e4c0ee833f02d2104c43a95db016235fc05e8255010a10fc2e5858703de28ea038c1d3005e276c03881c90a02266c03984e713a901ce19f84130216431c04289c880e300bc4ed80711336043440289cc80e3073c27589d480d72e7c47e8b80809b00d401989d711fa2dea019c023172d00c60188b988047008c018402f809a00bc019404d80e201ac02689d680e300d4156804700e212e40e4407189fa01aea94803500d627740c98b990086075c91c84450f9a29943ac807314ee039c562406b8656579c5cc832b2bce010c53280e70656579c02189dd00e600d42228005004a2b14056832d136a01ac14380e8806b00d405a80a301aa00be1a0802e806b140c068803500e2073c27580a080e3072428180d1006a01c4063808509ce0282038c11b01c60bdc06f8073005100d606a86d3006713dc0c984f9006a2b12018c031006501ae0358b7314ae035c4e588fd16d501ae035952916e901ae03584f716dd01ae0518b75009b12e427e81c8806713dc5cf402fabce008e01187e909f22b0a011c7e9005e00cc0118a2d005e00cc011811b029a48d40ed832d14aa06e452b4023a24a0c140ed87e901a20cb40114033887a00ba018c02f09ee02d40c98447128e2992017c4f713ba1fa44cd834109ea00aeaf681c88047035c0028025066a09fc0b780c7029e046a002c2210009007e00882d8800b021c012801f000a01d4011801b81222b22002c01b014600142cc8b80804329942818a2c800b037c00d80230332001200fc02301c6011c051819913b9006e0118046802f0a04998400fa71a158c0d4800f049e0054048400f8ac6) (q (ReplayFast.packedGroup 4 0x91c122818a8007000c0008005023e014c0008005004a029c04780f300ea0022003c029006500160088005034600340058005001e0b640c891770682007404a8057049e01941b28077125a001c0da8068801b002c002800f105d002e00281a3001a0b6413980050016093c00080fd05aa003c110833f00260174227800700c5004e02280132b0e1c22006c00503460004002800b04fe0cd413c800f009206a4127852f001a147c03340138082011401b8035004e042400d400d85aa00040028197032a01cc04582e700f5002e02b800584b2002c9b8802b1f6609440059371000a0254000827f298a09e406d8335031e242c3509587002e01c4037803b0cd2177c0308ffd028d002e0498fb305b20d04128805900024dbc005818f105d002e13c8251000a000406d856705b20cd416a80190c620082002c259006e014c02082210002024c7d9804506c600146d382db04fe03d401a8411059200e40208001097a11dc04080ee800b09647d9802d012601141288053010a0eb42c2805f080e0f8400f40018002068c0028100800354a4002801500160004021400b800a00540148009810e006a002c005012a54a4021800903460006000800a800b00140098008800b0024007802f0062003401e800500c900f625b805480630cfc00781df0062) (ReplayFast.packedGroup 0 0x240028003012a000408f8023000d00260028003004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32474 : (runProg 6 (evenMask 217) (s32474,get4 s32474 0) p32474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h72 h76 h82 h86 h88 h90 h92 h100 h102 h108 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32474 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3701,(R (R Z7318 u88 88) u118 118),(R u1 Z4 1)⟩,⟨Z939,(R (R Z4867 u72 72) u100 100),Z939,Z939⟩,⟨Z1996,Z5823,Z1996,Z1996⟩,⟨Z2883,Z6737,Z2883,Z2883⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z3974 u72 72) u76 76),(R Z7633 u92 92),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1129,(R (R Z5018 u76 76) u100 100),Z1129,Z1129⟩,⟨Z2145,Z6066,Z2145,Z2145⟩,⟨(R u127 Z3051 127),Z6855,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4352,(R Z7794 u118 118),(R u65 Z447 65)⟩,⟨(R u32 Z1411 32),Z5221,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u46 Z2367 46),Z6254,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u127 Z3251 127),Z7010,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u46 Z689 46),(R (R Z4733 u72 72) u76 76),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1773,(R Z5472 u100 100),Z1773,Z1773⟩,⟨(R u113 Z2634 113),Z6542,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,Z7155,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R (R Z7503 u88 88) u92 92),(R u65 Z29 65)⟩,⟨Z970,(R Z4898 u72 72),Z970,Z970⟩,⟨Z2030,Z5865,Z2030,Z2030⟩,⟨(R u49 Z2927 49),(R Z6761 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4042 u72 72),(R (R Z7658 u92 92) u118 118),(R u65 Z233 65)⟩,⟨(R u32 Z1190 32),Z5058,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2189,(R Z6103 u82 82),Z2189,Z2189⟩,⟨(R Z3097 u44 44),Z6888,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u90 Z495 90),Z4488,(R Z7842 u118 118),(R u90 Z495 90)⟩,⟨Z1493,(R Z5270 u100 100),Z1493,Z1493⟩,⟨(R Z2504 u110 110),(R Z6350 u88 88),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7043 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4758 u72 72) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1819,Z5591,Z1819,Z1819⟩,⟨Z2684,Z6591,Z2684,Z2684⟩,⟨Z3536,(R (R Z7205 u82 82) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R Z7530 u88 88),(R u65 Z65 65)⟩,⟨Z986,(R Z4924 u76 76),Z986,Z986⟩,⟨Z2047,Z5970,Z2047,Z2047⟩,⟨Z2979,(R Z6800 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z340 79),(R Z4116 u76 76),Z7694,(R u79 Z340 79)⟩,⟨(R u90 Z1268 90),Z5099,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6147,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3152 127),(R Z6910 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4584 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5296,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2534 113),Z6410,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R Z7094 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z751 79),(R Z4780 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1880 38),(R Z5669 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2739 113),(R Z6647 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3595,(R (R (R Z7236 u82 82) u92 92) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R (R Z7566 u88 88) u118 118),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R Z4963 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2107,(R Z6022 u118 118),Z2107,Z2107⟩,⟨(R u90 Z3007 90),Z6829,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z376,Z4208,Z7748,Z376⟩,⟨Z1356,(R Z5156 u100 100),Z1356,Z1356⟩,⟨(R u46 Z2351 46),(R Z6198 u82 82),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3225 u118 118),(R Z6973 u92 92),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4672,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5433 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6482 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3415,(R Z7126 u118 118),Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4831 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1931 38),(R Z5771 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2840 127),Z6715,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3645,(R Z7265 u82 82),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R Z7386 u118 118),(R u1 Z12 1)⟩,⟨Z949,(R Z4880 u72 72),Z949,Z949⟩,⟨Z2006,Z5837,Z2006,Z2006⟩,⟨Z2902,Z6741,Z2902,Z2902⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z3992 u72 72),(R Z7642 u92 92),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R Z1150 u31 31),(R Z5035 u76 76),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u46 Z2155 46),Z6074,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u127 Z3062 127),Z6862,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,Z4368,Z7805,Z455⟩,⟨(R Z1418 u26 26),Z5241,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6282,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z7016,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z703,(R (R (R Z4741 u72 72) u76 76) u100 100),Z703,Z703⟩,⟨Z1787,Z5491,Z1787,Z1787⟩,⟨Z2652,Z6558,Z2652,Z2652⟩,⟨Z3491,Z7162,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R (R (R Z7510 u88 88) u92 92) u118 118),(R u1 Z36 1)⟩,⟨Z974,(R Z4903 u72 72),Z974,Z974⟩,⟨(R u38 Z2034 38),Z5872,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2943 113),(R Z6767 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,(R Z4056 u76 76),(R Z7666 u92 92),Z247⟩,⟨(R u32 Z1200 32),Z5065,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2218 108),(R Z6114 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3109 108),Z6892,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u90 Z505 90),Z4504,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1497,(R Z5274 u100 100),Z1497,Z1497⟩,⟨(R u49 Z2515 49),(R Z6363 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R Z7050 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4764 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1825,(R Z5615 u100 100),Z1825,Z1825⟩,⟨(R Z2694 u100 100),Z6599,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3553,(R (R Z7209 u82 82) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3831,(R Z7536 u88 88),(R Z87 u82 82)⟩,⟨Z990,(R Z4930 u76 76),Z990,Z990⟩,⟨Z2055,(R Z5982 u92 92),Z2055,Z2055⟩,⟨(R Z2989 u26 26),Z6808,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4144,(R Z7721 u118 118),(R u79 Z346 79)⟩,⟨(R u90 Z1321 90),Z5120,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2314,(R Z6163 u118 118),Z2314,Z2314⟩,⟨(R u127 Z3163 127),(R Z6916 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,Z4628,Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5300,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),Z6423,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3355,(R Z7109 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z759 15),(R Z4800 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,Z5698,Z1912,Z1912⟩,⟨(R Z2750 u118 118),Z6663,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3616,(R Z7241 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z7596,Z141⟩,⟨(R u86 Z1057 86),(R (R Z4981 u76 76) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2112,Z6030,Z2112,Z2112⟩,⟨(R u90 Z3011 90),Z6839,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z406,Z4232,(R Z7757 u118 118),Z406⟩,⟨Z1382,Z5186,Z1382,Z1382⟩,⟨(R u46 Z2355 46),(R Z6207 u82 82),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z6980 u92 92) u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4688,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5442,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R Z6490 u92 92),Z2594,Z2594⟩,⟨Z3432,Z7131,Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4837 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u46 (R u38 Z1935 38) 46),(R Z5778 u100 100),(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨(R u127 Z2849 127),Z6722,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3652,(R Z7271 u82 82),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,Z7422,(R u65 Z21 65)⟩,⟨Z960,(R Z4884 u72 72),Z960,Z960⟩,⟨Z2015,Z5847,Z2015,Z2015⟩,⟨(R (R Z2909 u88 88) u118 118),Z6747,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4012 u72 72) u100 100),(R Z7646 u92 92),(R u1 Z211 1)⟩,⟨Z1168,(R Z5042 u76 76),Z1168,Z1168⟩,⟨(R u108 Z2166 108),Z6090,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3073,Z6868,Z3073,Z3073⟩⟩,⟨⟨Z472,Z4444,(R Z7817 u118 118),Z472⟩,⟨(R Z1469 u31 31),Z5251,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6290,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),Z7024,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z711,(R (R Z4747 u72 72) u76 76),Z711,Z711⟩,⟨Z1808,Z5500,Z1808,Z1808⟩,⟨Z2666,(R Z6564 u118 118),Z2666,Z2666⟩,⟨Z3498,(R (R Z7174 u82 82) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R Z7515 u88 88),(R u1 Z40 1)⟩,⟨Z978,(R Z4909 u76 76),Z978,Z978⟩,⟨Z2039,Z5954,Z2039,Z2039⟩,⟨(R u113 Z2953 113),Z6776,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4084 u76 76) u100 100),(R Z7672 u92 92),(R u86 Z281 86)⟩,⟨Z1235,Z5069,Z1235,Z1235⟩,⟨Z2241,Z6130,Z2241,Z2241⟩,⟨Z3124,Z6898,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),(R Z4564 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,Z5286,Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R Z6390 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),Z7067,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4769 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1834,Z5637,Z1834,Z1834⟩,⟨(R Z2699 u100 100),Z6619,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3572,(R Z7217 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3845,(R (R Z7544 u88 88) u118 118),(R u1 Z102 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4935 u76 76),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5991,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u90 Z2995 90),(R Z6819 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z360,Z4168,Z7734,Z360⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5135,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2340,(R (R Z6178 u82 82) u88 88),Z2340,Z2340⟩,⟨Z3175,(R Z6951 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z589 u44 44),Z4644,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5305,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2544 49),(R Z6442 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,(R Z7115 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z763 15),(R Z4806 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1922 u102 102),(R Z5763 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,(R Z6702 u118 118),Z2806,Z2806⟩,⟨Z3620,(R Z7250 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z158,Z3875,Z7611,Z158⟩,⟨Z1075,(R Z4989 u76 76),Z1075,Z1075⟩,⟨Z2133,Z6042,Z2133,Z2133⟩,⟨(R u63 Z3024 63),Z6845,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4246,(R Z7768 u118 118),(R u1 Z415 1)⟩,⟨(R Z1390 u92 92),Z5191,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u46 (R u38 Z2359 38) 46),(R Z6223 u82 82),(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨(R u63 Z3237 63),Z6993,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4704,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1758,Z5451,Z1758,Z1758⟩,⟨(R u49 Z2598 49),(R Z6526 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,Z7138,Z3451,Z3451⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z4848 u72 72),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u46 (R u38 Z1939 38) 46),(R Z5782 u100 100),(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨Z2859,Z6728,Z2859,Z2859⟩,⟨Z3671,(R Z7277 u82 82),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R Z7494 u88 88),(R u65 Z25 65)⟩,⟨Z965,(R Z4888 u72 72),Z965,Z965⟩,⟨Z2025,Z5854,Z2025,Z2025⟩,⟨(R u49 Z2914 49),(R Z6754 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4032 u72 72),(R Z7652 u92 92),(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),(R Z5052 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2177 108),(R Z6096 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3093,(R Z6881 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z484 u26 26),Z4460,(R Z7830 u118 118),(R Z484 u26 26)⟩,⟨Z1479,Z5255,Z1479,Z1479⟩,⟨Z2454,Z6318,Z2454,Z2454⟩,⟨(R u63 Z3266 63),Z7035,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4751 u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1813 u100 100),Z5505,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2671,Z6571,Z2671,Z2671⟩,⟨Z3510,(R (R Z7200 u82 82) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R Z7524 u88 88),(R u1 Z44 1)⟩,⟨Z982,(R Z4918 u76 76),Z982,Z982⟩,⟨(R u38 Z2043 38),(R Z5962 u82 82),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2961,(R Z6796 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z302 15),(R Z4100 u76 76),(R (R Z7687 u92 92) u118 118),(R u15 Z302 15)⟩,⟨(R u90 Z1262 90),(R Z5092 u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2280 108),Z6138,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3128 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4576 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1533 90),Z5292,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2530 113),(R Z6398 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R (R Z7083 u88 88) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),(R Z4776 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,Z5650,Z1871,Z1871⟩,⟨(R u49 Z2717 49),Z6626,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3585,(R (R Z7229 u82 82) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R Z7551 u88 88),(R u65 Z117 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z4956 u76 76) u100 100),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2084,Z6006,Z2084,Z2084⟩,⟨Z3002,(R Z6823 u92 92),Z3002,Z3002⟩⟩,⟨⟨Z370,Z4184,Z7740,Z370⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5152 u100 100),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R Z2344 u110 110),(R (R Z6187 u82 82) u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u46 Z3196 46),Z6964,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u15 Z621 15),Z4658,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,Z5309,Z1659,Z1659⟩,⟨(R u49 Z2548 49),(R Z6455 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,Z7119,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z767 15),(R Z4810 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1927 38),(R Z5767 u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2824 63),(R Z6710 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3639,(R Z7256 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z162,Z3883,(R Z7621 u118 118),Z162⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z5013 u76 76) u100 100),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u46 Z2141 46),Z6058,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u63 Z3037 63),Z6849,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4332 u100 100),(R Z7780 u118 118),(R u65 Z437 65)⟩,⟨(R u32 Z1401 32),Z5216,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u46 (R u38 Z2363 38) 46),(R Z6231 u82 82),(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7000,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u46 Z678 46),Z4720,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R Z1762 u100 100),(R Z5468 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2623 113),Z6535,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,Z7149,Z3460,Z3460⟩⟩,⟨⟨Z917,(R (R Z4863 u72 72) u100 100),Z917,Z917⟩,⟨(R u38 Z1943 38),(R Z5786 u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2875,Z6733,Z2875,Z2875⟩,⟨Z3686,(R (R Z7292 u82 82) u118 118),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,Z7331,(R u1 Z5 1)⟩,⟨Z940,(R Z4876 u72 72),Z940,Z940⟩,⟨Z2001,Z5824,Z2001,Z2001⟩,⟨Z2884,Z6738,Z2884,Z2884⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z3976 u72 72) u76 76),(R Z7635 u92 92),(R (R Z190 u72 72) u100 100)⟩,⟨Z1130,(R (R Z5019 u76 76) u100 100),Z1130,Z1130⟩,⟨Z2146,Z6067,Z2146,Z2146⟩,⟨(R u127 Z3056 127),Z6856,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4356,Z7795,(R u65 Z449 65)⟩,⟨(R u32 Z1412 32),(R Z5237 u100 100),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u46 (R u38 Z2368 38) 46),Z6255,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u127 Z3252 127),Z7013,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u46 Z690 46),(R (R Z4734 u72 72) u76 76),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1774,Z5481,Z1774,Z1774⟩,⟨(R u113 Z2635 113),Z6543,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R Z7156 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R (R Z7504 u88 88) u92 92),(R u65 Z30 65)⟩,⟨Z971,(R Z4900 u72 72),Z971,Z971⟩,⟨(R u38 Z2031 38),Z5866,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u49 Z2930 49),(R (R Z6762 u82 82) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4044 u72 72),(R Z7659 u92 92),(R u65 Z237 65)⟩,⟨(R u32 Z1191 32),Z5060,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2212 u44 44),Z6106,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3100 108),(R Z6889 u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u90 Z502 90),Z4492,(R Z7852 u118 118),(R u90 Z502 90)⟩,⟨Z1494,(R Z5271 u100 100),Z1494,Z1494⟩,⟨(R u49 Z2509 49),(R (R Z6354 u88 88) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R Z7045 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4760 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1821,Z5596,Z1821,Z1821⟩,⟨Z2686,(R Z6594 u118 118),Z2686,Z2686⟩,⟨Z3539,(R (R Z7206 u82 82) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R Z7531 u88 88),(R u65 Z66 65)⟩,⟨Z987,(R Z4925 u76 76),Z987,Z987⟩,⟨Z2048,(R Z5974 u88 88),Z2048,Z2048⟩,⟨Z2986,(R Z6803 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z341 79),(R Z4120 u76 76),(R Z7695 u118 118),(R u79 Z341 79)⟩,⟨Z1280,Z5100,Z1280,Z1280⟩,⟨Z2295,Z6158,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z6911 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z567,(R Z4587 u100 100),Z567,Z567⟩,⟨(R u86 Z1546 86),Z5297,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2535 113),Z6411,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,Z7097,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z752 79),(R Z4781 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1891,(R Z5671 u100 100),Z1891,Z1891⟩,⟨(R u113 Z2743 113),(R Z6648 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R (R Z7237 u82 82) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,Z7590,(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),(R Z4964 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2108,(R Z6023 u118 118),Z2108,Z2108⟩,⟨Z3008,Z6830,Z3008,Z3008⟩⟩,⟨⟨Z377,(R Z4216 u100 100),Z7751,Z377⟩,⟨(R Z1364 u31 31),Z5175,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u46 Z2352 46),(R Z6199 u82 82),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R Z3226 u110 110),(R Z6974 u92 92),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z645 79),Z4676,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5436,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),(R Z6483 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,Z7128,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4832 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u46 (R u38 Z1932 38) 46),(R Z5773 u100 100),(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R u127 Z2841 127),(R Z6717 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3647,(R Z7266 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z7395 u118 118),(R u1 Z18 1)⟩,⟨Z950,(R Z4881 u72 72),Z950,Z950⟩,⟨Z2007,Z5840,Z2007,Z2007⟩,⟨(R Z2906 u118 118),Z6742,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4000 u72 72),(R Z7643 u92 92),(R u1 Z200 1)⟩,⟨(R Z1153 u31 31),(R Z5039 u76 76),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2156,Z6075,Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z6863,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,Z4424,(R Z7806 u118 118),Z459⟩,⟨Z1447,Z5243,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6283,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z7019,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z705,(R (R Z4743 u72 72) u76 76),Z705,Z705⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨Z2658,Z6559,Z2658,Z2658⟩,⟨Z3493,(R Z7170 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R (R Z7511 u88 88) u92 92),(R u1 Z37 1)⟩,⟨Z975,(R Z4904 u76 76),Z975,Z975⟩,⟨Z2035,Z5879,Z2035,Z2035⟩,⟨(R u113 Z2946 113),Z6769,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4064 u76 76),(R Z7667 u92 92),(R u38 Z256 38)⟩,⟨Z1201,Z5066,Z1201,Z1201⟩,⟨(R u108 Z2219 108),Z6118,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3111 108),Z6893,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z507 u76 76),Z4508,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1500,(R Z5275 u100 100),Z1500,Z1500⟩,⟨(R u49 Z2518 49),(R Z6366 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4765 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,(R Z5616 u100 100),Z1828,Z1828⟩,⟨(R Z2696 u100 100),Z6604,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3555,(R (R Z7212 u82 82) u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3832,(R (R Z7537 u88 88) u118 118),Z88⟩,⟨Z995,(R Z4932 u76 76),Z995,Z995⟩,⟨Z2064,(R Z5983 u92 92),Z2064,Z2064⟩,⟨(R Z2990 u26 26),(R Z6816 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4152 u100 100),(R Z7730 u118 118),(R Z349 u72 72)⟩,⟨(R u90 Z1324 90),Z5124,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2315,Z6166,Z2315,Z2315⟩,⟨(R u127 Z3164 127),Z6929,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z582,Z4632,Z582,Z582⟩,⟨(R u32 Z1617 32),Z5301,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2541,Z6426,Z2541,Z2541⟩,⟨Z3357,(R Z7110 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z760 15),(R Z4801 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),Z5706,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2767 38),(R Z6666 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3617,(R (R Z7246 u82 82) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z146,Z3868,(R Z7603 u118 118),Z146⟩,⟨(R u86 Z1058 86),(R Z4984 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2115,Z6031,Z2115,Z2115⟩,⟨Z3012,Z6840,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z408 1),Z4236,Z7758,(R u1 Z408 1)⟩,⟨Z1387,Z5188,Z1387,Z1387⟩,⟨(R u46 (R u38 Z2356 38) 46),(R Z6210 u82 82),(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u63 Z3233 63),(R Z6981 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4692,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R Z5444 u100 100),Z1712,Z1712⟩,⟨(R u49 Z2595 49),Z6494,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3434,Z7134,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4839 u72 72) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1936 38),(R Z5779 u100 100),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2850 127),Z6723,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3654,(R Z7272 u82 82),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,Z7446,(R u65 Z22 65)⟩,⟨Z961,(R Z4885 u72 72),Z961,Z961⟩,⟨Z2016,Z5850,Z2016,Z2016⟩,⟨(R Z2910 u88 88),(R Z6748 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4020 u72 72),(R Z7649 u92 92),(R u1 Z212 1)⟩,⟨(R Z1176 u88 88),(R Z5047 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2171,Z6091,Z2171,Z2171⟩,⟨Z3082,Z6871,Z3082,Z3082⟩⟩,⟨⟨(R Z480 u26 26),Z4448,Z7820,(R Z480 u26 26)⟩,⟨(R Z1470 u31 31),Z5252,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6306,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7025 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z714,(R (R Z4748 u72 72) u76 76),Z714,Z714⟩,⟨Z1809,Z5501,Z1809,Z1809⟩,⟨Z2667,Z6566,Z2667,Z2667⟩,⟨Z3500,(R (R Z7176 u82 82) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R (R Z7520 u88 88) u118 118),(R u1 Z41 1)⟩,⟨Z979,(R (R Z4911 u76 76) u100 100),Z979,Z979⟩,⟨Z2040,Z5955,Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R Z6777 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4092 u76 76),(R (R Z7676 u92 92) u118 118),(R u86 Z290 86)⟩,⟨Z1254,Z5070,Z1254,Z1254⟩,⟨(R u108 Z2269 108),Z6131,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3125 63),(R Z6899 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4568 u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u32 Z1516 32),Z5288,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2527 113),(R Z6391 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),(R Z7070 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4771 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1837,Z5643,Z1837,Z1837⟩,⟨Z2700,(R Z6622 u118 118),Z2700,Z2700⟩,⟨Z3575,(R Z7226 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R Z7546 u88 88),(R u1 Z104 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4936 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2081 u72 72) u100 100),Z5994,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2997,(R Z6820 u92 92),Z2997,Z2997⟩⟩,⟨⟨Z365,Z4172,Z7735,Z365⟩,⟨(R (R u90 Z1337 90) u92 92),Z5136,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2341,(R Z6182 u82 82),Z2341,Z2341⟩,⟨Z3177,(R Z6952 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z590 u44 44),Z4648,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5306,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2545 49),Z6446,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,(R (R Z7116 u92 92) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4807 u72 72),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1923,(R Z5764 u100 100),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6703 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,(R Z7251 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z159,Z3880,Z7612,Z159⟩,⟨(R u86 Z1110 86),(R Z4990 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2134,(R Z6046 u88 88),Z2134,Z2134⟩,⟨(R u63 Z3025 63),(R Z6846 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4248,Z7773,(R u1 Z424 1)⟩,⟨(R Z1392 u92 92),Z5192,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u46 Z2360 46),(R (R Z6226 u82 82) u118 118),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u63 Z3239 63),Z6994,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4708,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5452,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R Z6527 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,Z7142,Z3452,Z3452⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4860 u72 72) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1940 38),(R Z5783 u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2860,(R Z6729 u118 118),Z2860,Z2860⟩,⟨Z3680,(R (R Z7281 u82 82) u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R Z7500 u88 88),(R u65 Z26 65)⟩,⟨Z966,(R Z4891 u72 72),Z966,Z966⟩,⟨Z2027,Z5862,Z2027,Z2027⟩,⟨(R u49 Z2917 49),(R Z6755 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4034 u72 72),(R Z7653 u92 92),(R u65 Z226 65)⟩,⟨Z1181,(R Z5054 u76 76),Z1181,Z1181⟩,⟨(R u108 Z2178 108),Z6098,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3094 u44 44),Z6882,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z485 u26 26),Z4464,Z7831,(R Z485 u26 26)⟩,⟨Z1482,Z5256,Z1482,Z1482⟩,⟨(R Z2479 u44 44),Z6326,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7036 u118 118),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4753 u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1814 u100 100),Z5506,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,Z6575,Z2678,Z2678⟩,⟨Z3517,(R (R Z7202 u82 82) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R Z7525 u88 88),(R u1 Z45 1)⟩,⟨Z983,(R Z4919 u76 76),Z983,Z983⟩,⟨(R u38 Z2044 38),(R Z5963 u82 82),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2965,(R Z6797 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),(R Z4104 u76 76),Z7688,(R u15 Z308 15)⟩,⟨(R u90 Z1264 90),Z5095,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6139,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u63 Z3137 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4577 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1534 86),Z5293,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2531 113),(R Z6399 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z7085 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z748 79),(R Z4777 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1873 38),Z5651,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2718 49),Z6627,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3589,(R (R Z7230 u82 82) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R (R Z7555 u88 88) u118 118),(R u65 Z118 65)⟩,⟨Z1023,(R Z4959 u76 76),Z1023,Z1023⟩,⟨Z2095,Z6007,Z2095,Z2095⟩,⟨Z3003,(R Z6826 u92 92),Z3003,Z3003⟩⟩,⟨⟨Z372,Z4188,Z7741,Z372⟩,⟨Z1341,(R Z5153 u100 100),Z1341,Z1341⟩,⟨(R Z2345 u110 110),(R Z6190 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u46 Z3197 46),Z6970,(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u15 Z622 15),Z4660,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5310,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6459 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,Z7120,Z3399,Z3399⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4811 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1928 38),(R Z5768 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2826 63),(R Z6711 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,(R Z7258 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z164,Z3885,Z7622,Z164⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5014 u76 76) u100 100),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u46 Z2142 46),Z6062,(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R u127 Z3045 127),Z6850,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4340,Z7781,(R u65 Z440 65)⟩,⟨Z1402,Z5218,Z1402,Z1402⟩,⟨(R u46 Z2364 46),(R Z6238 u88 88),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u127 Z3248 127),Z7002,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u46 Z681 46),Z4724,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R Z1763 u102 102),(R Z5469 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2624 113),Z6538,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3462,(R Z7150 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z922,(R (R Z4864 u72 72) u100 100),Z922,Z922⟩,⟨(R u46 (R u38 Z1944 38) 46),(R Z5787 u100 100),(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨Z2878,(R Z6734 u88 88),Z2878,Z2878⟩,⟨Z3691,(R (R Z7308 u88 88) u92 92),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3704,(R Z7340 u92 92),(R u1 Z8 1)⟩,⟨Z941,(R Z4877 u72 72),Z941,Z941⟩,⟨Z2002,Z5825,Z2002,Z2002⟩,⟨Z2885,Z6739,Z2885,Z2885⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z3980 u72 72),(R Z7636 u92 92),(R (R Z191 u76 76) u100 100)⟩,⟨Z1132,(R (R Z5020 u76 76) u100 100),Z1132,Z1132⟩,⟨(R u46 Z2153 46),Z6070,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u127 Z3057 127),Z6860,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4360,(R Z7796 u118 118),(R u65 Z450 65)⟩,⟨(R u32 Z1413 32),Z5239,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u46 Z2371 46),Z6258,(R u46 Z2371 46),(R u46 Z2371 46)⟩,⟨(R u127 Z3253 127),(R Z7014 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,(R (R Z4736 u72 72) u76 76),Z692,Z692⟩,⟨Z1785,Z5488,Z1785,Z1785⟩,⟨(R u113 Z2636 113),Z6546,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,Z7157,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R (R Z7505 u88 88) u92 92),(R u65 Z34 65)⟩,⟨Z972,(R Z4901 u72 72),Z972,Z972⟩,⟨(R u38 Z2032 38),Z5868,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2932 49),(R Z6763 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4048 u72 72),(R Z7660 u92 92),(R u65 Z238 65)⟩,⟨Z1192,Z5061,Z1192,Z1192⟩,⟨(R Z2214 u44 44),Z6107,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),Z6890,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z503,Z4496,Z503,Z503⟩,⟨Z1495,(R Z5272 u100 100),Z1495,Z1495⟩,⟨(R u49 Z2511 49),(R Z6358 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7046 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4761 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1822,(R Z5613 u100 100),Z1822,Z1822⟩,⟨Z2688,(R Z6595 u118 118),Z2688,Z2688⟩,⟨Z3542,(R (R Z7207 u82 82) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R Z7532 u88 88),(R u65 Z68 65)⟩,⟨Z988,(R (R Z4927 u76 76) u100 100),Z988,Z988⟩,⟨Z2049,Z5978,Z2049,Z2049⟩,⟨(R Z2987 u26 26),(R (R Z6804 u88 88) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4124,Z7698,(R u79 Z343 79)⟩,⟨Z1287,Z5101,Z1287,Z1287⟩,⟨(R u46 Z2300 46),Z6159,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u127 Z3154 127),(R Z6914 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z573,(R Z4588 u100 100),Z573,Z573⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5298,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),Z6414,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,Z7106,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z754 79),(R Z4782 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,Z5690,Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z6651,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R Z7238 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,Z7591,(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),(R Z4965 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2109,Z6026,Z2109,Z2109⟩,⟨(R u90 Z3009 90),Z6832,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z378,Z4224,(R Z7752 u118 118),Z378⟩,⟨(R Z1366 u31 31),Z5183,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u46 (R u38 Z2353 38) 46),(R Z6202 u82 82),(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z6975 u92 92),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4680,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5440,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z6486 u92 92) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,Z7129,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4835 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z5774 u100 100),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u127 Z2846 127),(R Z6719 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3649,(R Z7269 u82 82),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R Z7397 u118 118),(R u65 Z19 65)⟩,⟨Z951,(R Z4882 u72 72),Z951,Z951⟩,⟨Z2009,Z5844,Z2009,Z2009⟩,⟨(R (R Z2907 u88 88) u118 118),Z6745,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4004 u72 72),(R Z7644 u92 92),(R u1 Z201 1)⟩,⟨(R Z1154 u31 31),(R Z5040 u76 76),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2164 108),Z6078,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3068,Z6866,Z3068,Z3068⟩⟩,⟨⟨Z463,(R Z4432 u100 100),(R Z7815 u118 118),Z463⟩,⟨Z1464,Z5245,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6286 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7020 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z708,(R (R Z4744 u72 72) u76 76),Z708,Z708⟩,⟨Z1789,Z5493,Z1789,Z1789⟩,⟨Z2664,(R Z6562 u118 118),Z2664,Z2664⟩,⟨Z3495,Z7171,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R Z7512 u88 88),(R u1 Z38 1)⟩,⟨Z976,(R Z4906 u76 76),Z976,Z976⟩,⟨Z2036,Z5915,Z2036,Z2036⟩,⟨(R u113 Z2947 113),Z6770,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4072 u76 76),(R Z7670 u92 92),(R u38 Z262 38)⟩,⟨(R u32 Z1202 32),Z5067,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u108 Z2223 108),(R Z6122 u92 92),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3114 108),Z6894,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z512,(R Z4560 u100 100),Z512,Z512⟩,⟨(R u32 Z1503 32),(R Z5276 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2524 49),(R Z6370 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),(R Z7052 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4766 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1830,Z5635,Z1830,Z1830⟩,⟨(R Z2697 u100 100),Z6606,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3560,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R Z7538 u88 88),(R u1 Z91 1)⟩,⟨Z1006,(R Z4933 u76 76),Z1006,Z1006⟩,⟨(R (R Z2077 u100 100) u102 102),Z5986,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2991 u26 26),Z6817,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z354,Z4160,(R Z7732 u118 118),Z354⟩,⟨(R u90 Z1333 90),Z5125,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2338,(R Z6170 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R (R Z6947 u88 88) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4636,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1621 32),Z5302,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u49 Z2542 49),Z6438,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,(R Z7111 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z4803 u72 72) u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1919 u102 102),Z5707,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2770 38),(R Z6667 u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3618,(R Z7248 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z149,Z3873,Z7604,Z149⟩,⟨(R u86 Z1059 86),(R Z4987 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2122,(R Z6034 u82 82),Z2122,Z2122⟩,⟨Z3018,Z6841,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z411 1),Z4240,(R Z7766 u118 118),(R u1 Z411 1)⟩,⟨(R Z1388 u92 92),Z5189,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u46 (R u38 Z2357 38) 46),(R Z6211 u82 82),(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u63 Z3234 63),Z6989,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4696,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1723 38),Z5447,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2596 49),Z6498,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,(R Z7135 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4842 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1937 38),(R Z5780 u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2852 127),Z6724,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3661,(R Z7275 u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,(R Z7451 u118 118),(R u65 Z23 65)⟩,⟨Z963,(R Z4886 u72 72),Z963,Z963⟩,⟨Z2019,Z5851,Z2019,Z2019⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z6750 u82 82) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4024 u72 72),(R (R Z7650 u92 92) u118 118),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R Z5048 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2172,(R Z6094 u118 118),Z2172,Z2172⟩,⟨Z3086,(R Z6872 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z482 u26 26),Z4452,(R Z7821 u118 118),(R Z482 u26 26)⟩,⟨(R Z1471 u31 31),Z5253,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6310,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z7026,Z3264,Z3264⟩⟩,⟨⟨Z718,(R (R Z4749 u72 72) u76 76),Z718,Z718⟩,⟨Z1810,Z5503,Z1810,Z1810⟩,⟨Z2669,Z6567,Z2669,Z2669⟩,⟨Z3501,(R Z7185 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R Z7522 u88 88),(R u1 Z42 1)⟩,⟨Z980,(R Z4916 u76 76),Z980,Z980⟩,⟨(R u38 Z2041 38),Z5958,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2956 113),(R Z6791 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4096 u76 76),(R Z7677 u92 92),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1259 u26 26),Z5071,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2271 108),Z6134,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3126 63),Z6900,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4572 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5290,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2528 113),(R (R Z6394 u88 88) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3316 u96 96),Z7072,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4772 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1839 u44 44),Z5646,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2706 49),(R Z6623 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,(R (R Z7227 u82 82) u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R Z7549 u88 88),(R u65 Z115 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4953 u76 76),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5996,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u90 Z2998 90),(R Z6821 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z366,Z4176,Z7738,Z366⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5149 u100 100),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R Z2342 u110 110),(R Z6183 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u46 Z3194 46),(R Z6956 u88 88),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R Z591 u44 44),Z4652,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5307,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2546 49),(R Z6450 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3394,(R Z7117 u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z765 15),(R Z4808 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1925 38),(R Z5765 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2815 63),Z6706,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,(R Z7254 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z160,Z3881,(R Z7616 u118 118),Z160⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5000 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2135,Z6050,Z2135,Z2135⟩,⟨(R u63 Z3030 63),Z6847,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4252,Z7776,(R u1 Z426 1)⟩,⟨(R u32 Z1399 32),(R Z5212 u100 100),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u46 Z2361 46),(R (R Z6227 u82 82) u118 118),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u63 Z3241 63),Z6998,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,Z4712,Z669,Z669⟩,⟨(R (R Z1760 u100 100) u102 102),Z5453,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2621 113),Z6530,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3454,(R Z7143 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4861 u72 72) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u46 (R u38 Z1941 38) 46),(R Z5784 u100 100),(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨Z2871,Z6730,Z2871,Z2871⟩,⟨Z3683,(R (R Z7290 u82 82) u118 118),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R (R Z7501 u88 88) u92 92),(R u65 Z27 65)⟩,⟨Z967,(R Z4894 u72 72),Z967,Z967⟩,⟨Z2028,Z5863,Z2028,Z2028⟩,⟨(R u49 Z2920 49),(R Z6756 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4036 u72 72),(R Z7654 u92 92),(R u65 Z227 65)⟩,⟨(R u32 Z1187 32),(R Z5055 u76 76),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2182,Z6099,Z2182,Z2182⟩,⟨(R Z3095 u44 44),(R Z6883 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4476 u100 100),(R Z7832 u118 118),(R u90 Z491 90)⟩,⟨Z1490,Z5257,Z1490,Z1490⟩,⟨(R u108 Z2497 108),(R Z6342 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3269 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4755 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1815 u100 100),Z5507,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,Z6578,Z2680,Z2680⟩,⟨Z3521,(R (R (R Z7203 u82 82) u88 88) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R Z7528 u88 88),(R u65 Z62 65)⟩,⟨Z984,(R Z4920 u76 76),Z984,Z984⟩,⟨(R u38 Z2045 38),Z5966,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2966,(R Z6798 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z309 15),(R Z4108 u76 76),Z7689,(R u15 Z309 15)⟩,⟨(R u90 Z1265 90),Z5096,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6143,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 Z3140 63),(R Z6907 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4579 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1535 86),Z5294,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2532 113),(R Z6402 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3323,(R Z7088 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z749 79),(R Z4778 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1874 38),Z5652,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2719 49),Z6631,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R (R Z7231 u82 82) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R Z7556 u88 88),(R u65 Z126 65)⟩,⟨Z1037,(R Z4961 u76 76),Z1037,Z1037⟩,⟨Z2104,Z6018,Z2104,Z2104⟩,⟨(R u90 Z3004 90),(R (R Z6827 u92 92) u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z374,Z4196,Z7745,Z374⟩,⟨Z1343,(R Z5154 u100 100),Z1343,Z1343⟩,⟨Z2347,(R Z6194 u82 82),Z2347,Z2347⟩,⟨Z3199,(R Z6971 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z630 15),Z4664,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5311,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6467 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,Z7121,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z788 79),(R Z4812 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z5769 u100 100),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u127 Z2834 127),Z6713,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3642,(R Z7262 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z165,Z3886,Z7631,Z165⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z5016 u76 76) u100 100),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u46 Z2143 46),Z6063,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u127 Z3049 127),Z6853,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4344,Z7784,(R u65 Z441 65)⟩,⟨Z1403,Z5219,Z1403,Z1403⟩,⟨(R u46 (R u38 Z2365 38) 46),Z6242,(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨(R u127 Z3249 127),Z7006,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u46 Z684 46),Z4728,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1765,(R Z5470 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6539,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3463,Z7151,Z3463,Z3463⟩⟩,⟨⟨Z935,(R (R Z4865 u72 72) u100 100),Z935,Z935⟩,⟨(R u38 Z1947 38),(R Z5788 u100 100),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2880,Z6735,Z2880,Z2880⟩,⟨Z3697,(R Z7310 u88 88),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3706,Z7355,(R u1 Z9 1)⟩,⟨Z948,(R Z4879 u72 72),Z948,Z948⟩,⟨Z2004,Z5835,Z2004,Z2004⟩,⟨Z2891,Z6740,Z2891,Z2891⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z3984 u72 72),(R (R Z7641 u92 92) u118 118),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1141,(R Z5033 u76 76),Z1141,Z1141⟩,⟨(R u46 Z2154 46),Z6072,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u127 Z3061 127),(R Z6861 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4364,(R Z7801 u118 118),(R u65 Z452 65)⟩,⟨Z1414,Z5240,Z1414,Z1414⟩,⟨Z2401,Z6270,Z2401,Z2401⟩,⟨(R u127 Z3254 127),Z7015,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z702,(R (R Z4738 u72 72) u76 76),Z702,Z702⟩,⟨Z1786,Z5490,Z1786,Z1786⟩,⟨Z2647,Z6547,Z2647,Z2647⟩,⟨Z3489,(R Z7161 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R (R Z7509 u88 88) u92 92),Z35⟩,⟨Z973,(R Z4902 u72 72),Z973,Z973⟩,⟨(R u38 Z2033 38),Z5871,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2940 113),(R Z6765 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4052 u76 76),(R (R Z7665 u92 92) u118 118),(R u65 Z239 65)⟩,⟨(R u32 Z1199 32),(R Z5063 u100 100),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2217 108),Z6110,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3108,Z6891,Z3108,Z3108⟩⟩,⟨⟨(R u90 Z504 90),Z4500,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1496,(R Z5273 u100 100),Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R Z6362 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7047 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4763 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1824,(R Z5614 u100 100),Z1824,Z1824⟩,⟨Z2691,Z6598,Z2691,Z2691⟩,⟨Z3547,(R (R Z7208 u82 82) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7533 u88 88),(R u65 Z70 65)⟩,⟨Z989,(R Z4929 u76 76),Z989,Z989⟩,⟨Z2050,Z5979,Z2050,Z2050⟩,⟨(R Z2988 u26 26),(R Z6805 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4140,(R Z7710 u118 118),(R u79 Z344 79)⟩,⟨(R u90 Z1320 90),(R Z5117 u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2313,(R Z6162 u118 118),Z2313,Z2313⟩,⟨(R u127 Z3162 127),(R (R Z6915 u82 82) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z576,Z4624,Z576,Z576⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5299,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z6418,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z7108 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z757 79),(R Z4783 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,Z5692,Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6662,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R Z7240 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z139,Z3864,(R Z7595 u118 118),Z139⟩,⟨(R u86 Z1053 86),(R Z4979 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2110,Z6027,Z2110,Z2110⟩,⟨(R u90 Z3010 90),(R Z6837 u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z379,Z4228,Z7753,Z379⟩,⟨Z1381,Z5185,Z1381,Z1381⟩,⟨(R u46 Z2354 46),(R Z6203 u82 82),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z6976 u92 92),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4684,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6487 u92 92) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3420,Z7130,Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4836 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1934 38),(R Z5776 u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2847 127),Z6721,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3651,(R (R Z7270 u82 82) u118 118),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z7401 u88 88),(R u65 Z20 65)⟩,⟨Z952,(R Z4883 u72 72),Z952,Z952⟩,⟨Z2010,Z5846,Z2010,Z2010⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6746 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4009 u72 72) u100 100),(R Z7645 u92 92),(R u1 Z206 1)⟩,⟨Z1167,(R Z5041 u76 76),Z1167,Z1167⟩,⟨(R u108 Z2165 108),Z6079,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3071,(R Z6867 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z470,Z4440,Z7816,Z470⟩,⟨Z1465,Z5246,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6287 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),Z7021,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z709,(R (R Z4746 u72 72) u76 76),Z709,Z709⟩,⟨Z1791,Z5496,Z1791,Z1791⟩,⟨Z2665,(R Z6563 u118 118),Z2665,Z2665⟩,⟨Z3496,(R Z7172 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R Z7514 u88 88),(R u1 Z39 1)⟩,⟨Z977,(R Z4908 u76 76),Z977,Z977⟩,⟨Z2037,Z5951,Z2037,Z2037⟩,⟨(R u113 Z2952 113),Z6772,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4076 u76 76),(R (R Z7671 u92 92) u118 118),(R Z268 u22 22)⟩,⟨(R Z1205 u22 22),Z5068,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2224 108),Z6126,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3119 u92 92),Z6895,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4562 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1504 32),Z5285,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2525 113),(R Z6378 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),Z7058,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4767 u72 72),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1831,Z5636,Z1831,Z1831⟩,⟨(R Z2698 u100 100),Z6607,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3561,(R (R Z7214 u82 82) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R Z7539 u88 88),(R u1 Z92 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4934 u76 76),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5990,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨Z2992,(R Z6818 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z359,Z4164,Z7733,Z359⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5128 u100 100),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2339,(R Z6174 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z6949 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4640,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5303,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u49 Z2543 49),Z6439,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,(R Z7112 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z762 15),(R Z4805 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),(R Z5761 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2775 u22 22),Z6670,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3619,(R Z7249 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z152,Z3874,(R Z7610 u118 118),Z152⟩,⟨Z1063,(R Z4988 u76 76),Z1063,Z1063⟩,⟨Z2130,(R Z6035 u82 82),Z2130,Z2130⟩,⟨(R u63 Z3023 63),Z6842,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4244,Z7767,(R u1 Z414 1)⟩,⟨(R Z1389 u92 92),Z5190,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u46 Z2358 46),(R Z6222 u82 82),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3235 63),Z6992,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4700,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1736,Z5450,Z1736,Z1736⟩,⟨(R u49 Z2597 49),Z6510,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3439,Z7136,Z3439,Z3439⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4846 u72 72),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u46 (R u38 Z1938 38) 46),(R Z5781 u100 100),(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨Z2855,Z6725,Z2855,Z2855⟩,⟨Z3665,(R (R Z7276 u82 82) u118 118),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3749,(R Z7488 u118 118),(R u65 Z24 65)⟩,⟨Z964,(R Z4887 u72 72),Z964,Z964⟩,⟨Z2024,Z5853,Z2024,Z2024⟩,⟨Z2912,(R (R Z6752 u82 82) u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z221 65),(R Z4028 u72 72),(R Z7651 u92 92),(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),(R Z5050 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2176 108),(R Z6095 u118 118),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3092 u44 44),Z6873,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z483 u26 26),Z4456,Z7822,(R Z483 u26 26)⟩,⟨Z1478,Z5254,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6311,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7034 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4750 u72 72) u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1812 u100 100),Z5504,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2670,Z6570,Z2670,Z2670⟩,⟨Z3506,(R (R Z7186 u82 82) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R Z7523 u88 88),(R u1 Z43 1)⟩,⟨Z981,(R Z4917 u76 76),Z981,Z981⟩,⟨(R u38 Z2042 38),Z5959,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2958 113),(R (R Z6794 u88 88) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,(R Z4098 u76 76),(R Z7686 u92 92),Z300⟩,⟨(R Z1260 u26 26),Z5072,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2274 108),Z6135,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3127 63),(R Z6901 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4574 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1532 90),Z5291,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2529 113),(R (R Z6395 u88 88) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z7081,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4774 u72 72) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1843 u44 44),Z5648,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2707 49),(R Z6624 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,(R (R Z7228 u82 82) u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R (R Z7550 u88 88) u118 118),(R u65 Z116 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4954 u76 76),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨(R u90 Z3001 90),(R Z6822 u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z369,Z4180,(R Z7739 u118 118),Z369⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5150 u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2343 u110 110),(R (R Z6186 u82 82) u92 92),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3195,(R (R Z6957 u88 88) u118 118),Z3195,Z3195⟩⟩,⟨⟨Z618,Z4656,Z618,Z618⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5308,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2547 49),(R Z6454 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,Z7118,Z3395,Z3395⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4809 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u46 (R u38 Z1926 38) 46),(R Z5766 u100 100),(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R u63 Z2820 63),Z6707,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3637,(R (R Z7255 u82 82) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z161,Z3882,Z7617,Z161⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5001 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2136,(R Z6054 u92 92),Z2136,Z2136⟩,⟨(R u63 Z3031 63),Z6848,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4320,Z7779,(R u65 Z434 65)⟩,⟨(R u32 Z1400 32),Z5215,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u46 (R u38 Z2362 38) 46),(R Z6230 u82 82),(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨(R u63 Z3242 63),(R Z6999 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z671,Z4716,Z671,Z671⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5466 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),Z6534,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,Z7144,Z3456,Z3456⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4862 u72 72) u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u46 (R u38 Z1942 38) 46),(R Z5785 u100 100),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z2872,(R Z6731 u82 82),Z2872,Z2872⟩,⟨Z3684,(R Z7291 u82 82),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R (R Z7502 u88 88) u92 92),(R u65 Z28 65)⟩,⟨Z969,(R Z4897 u72 72),Z969,Z969⟩,⟨Z2029,Z5864,Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R Z6757 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4040 u72 72),(R Z7657 u92 92),(R u65 Z232 65)⟩,⟨Z1189,(R Z5056 u76 76),Z1189,Z1189⟩,⟨(R Z2187 u110 110),(R Z6102 u82 82),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3096 u44 44),(R Z6884 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z492,Z4484,(R Z7840 u118 118),Z492⟩,⟨Z1491,(R Z5269 u100 100),Z1491,Z1491⟩,⟨(R u108 Z2498 108),Z6346,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3270 63),(R Z7042 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4756 u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1817,Z5508,Z1817,Z1817⟩,⟨Z2682,Z6579,Z2682,Z2682⟩,⟨Z3524,(R (R Z7204 u82 82) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R (R Z7529 u88 88) u118 118),(R u65 Z63 65)⟩,⟨Z985,(R Z4922 u76 76),Z985,Z985⟩,⟨(R u38 Z2046 38),Z5967,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2977,(R Z6799 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z320 15),(R Z4112 u76 76),Z7690,(R u15 Z320 15)⟩,⟨(R u90 Z1267 90),Z5098,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6146,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3151 127),(R Z6909 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4580 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5295,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2533 113),Z6406,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,(R (R Z7093 u88 88) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z750 79),(R Z4779 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1879 38),(R Z5668 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2738 113),Z6643,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3593,(R (R Z7235 u82 82) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R (R Z7564 u88 88) u118 118),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R Z4962 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2105,Z6019,Z2105,Z2105⟩,⟨(R u90 Z3006 90),(R Z6828 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z375,Z4204,(R Z7746 u118 118),Z375⟩,⟨Z1355,(R Z5155 u100 100),Z1355,Z1355⟩,⟨(R u46 (R u38 Z2350 38) 46),(R Z6195 u82 82),(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6972 u92 92),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z632 15),Z4668,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5312,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6470 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3413,Z7125,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R Z4828 u72 72) u100 100),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R u38 Z1930 38),(R Z5770 u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2837 127),(R Z6714 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3644,(R (R Z7263 u82 82) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3966,(R Z7632 u118 118),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R Z5017 u76 76) u100 100),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2144,Z6064,Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R Z6854 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4348,(R Z7785 u118 118),(R u65 Z446 65)⟩,⟨Z1404,Z5220,Z1404,Z1404⟩,⟨(R u46 (R u38 Z2366 38) 46),(R Z6246 u92 92),(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨(R u127 Z3250 127),Z7009,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,Z4732,Z688,Z688⟩,⟨Z1770,(R Z5471 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2633 113),Z6540,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,Z7152,Z3464,Z3464⟩⟩,⟨⟨Z938,(R (R Z4866 u72 72) u100 100),Z938,Z938⟩,⟨Z1977,Z5820,Z1977,Z1977⟩,⟨Z2882,(R Z6736 u92 92),Z2882,Z2882⟩,⟨Z3699,(R Z7317 u88 88),Z3699,Z3699⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32474 ok32474)
